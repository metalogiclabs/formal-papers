module

public import PaperLib.Order.Extension.SelectionComplexity

/-!
# Selection lower-bound certificates

A semantic soundness core for adversarial comparison-tree certificates.
The certificate may retain only one adversarial outcome for each query.
-/

public section

namespace Order

universe u

variable {α : Type u} [Fintype α]

/-- A set of still-possible input orders. -/
abbrev SelectionWorlds (α : Type u) [Fintype α] :=
  Set (Fin (Fintype.card α) ≃ α)

/-- No comparison tree of depth at most d correctly selects the given index
on every remaining input order. -/
def SelectionHard (S : SelectionWorlds α) (k : Fin (Fintype.card α)) (d : ℕ) : Prop :=
  ∀ T : ComparisonTree α, T.depth ≤ d →
    ∃ e ∈ S, T.eval (fun x y ↦ decide (e.symm x < e.symm y)) ≠ e k

/-- Two distinct possible answers exclude a zero-comparison strategy. -/
theorem selectionHard_zero {S : SelectionWorlds α} {k : Fin (Fintype.card α)}
    {e f : Fin (Fintype.card α) ≃ α}
    (he : e ∈ S) (hf : f ∈ S) (hne : e k ≠ f k) :
    SelectionHard S k 0 := by
  intro T hd
  cases T with
  | leaf v =>
    by_cases hv : v = e k
    · exact ⟨f, hf, by simpa [hv] using hne⟩
    · exact ⟨e, he, hv⟩
  | node x y l r =>
    simp only [ComparisonTree.depth_node] at hd
    omega

/-- Hardness transfers from a subset of possible inputs. -/
theorem selectionHard_mono {S R : SelectionWorlds α} {k : Fin (Fintype.card α)}
    {d : ℕ} (h : SelectionHard S k d) (hsub : S ⊆ R) :
    SelectionHard R k d := by
  intro T hd
  obtain ⟨e, he, hbad⟩ := h T hd
  exact ⟨e, hsub he, hbad⟩

/-- A stronger budget certificate discharges every weaker budget. -/
theorem selectionHard_budget {S : SelectionWorlds α} {k : Fin (Fintype.card α)}
    {d b : ℕ} (h : SelectionHard S k d) (hb : b ≤ d) :
    SelectionHard S k b :=
  fun T ht ↦ h T (ht.trans hb)

/-- Adversarial step: each possible first comparison has at least one hard
outcome. The leaf case must also remain impossible. -/
theorem selectionHard_step {S : SelectionWorlds α} {k : Fin (Fintype.card α)}
    {d : ℕ} (hzero : SelectionHard S k 0)
    (hstep : ∀ x y : α,
      SelectionHard {e ∈ S | e.symm x < e.symm y} k d ∨
      SelectionHard {e ∈ S | ¬ e.symm x < e.symm y} k d) :
    SelectionHard S k (d + 1) := by
  intro T hd
  cases T with
  | leaf v => exact hzero (.leaf v) rfl
  | node x y l r =>
    simp only [ComparisonTree.depth_node] at hd
    have hl : l.depth ≤ d := by have := le_max_left l.depth r.depth; omega
    have hr : r.depth ≤ d := by have := le_max_right l.depth r.depth; omega
    rcases hstep x y with h | h
    · obtain ⟨e, he, hb⟩ := h l hl
      exact ⟨e, he.1, by simpa [ComparisonTree.eval_node, he.2] using hb⟩
    · obtain ⟨e, he, hb⟩ := h r hr
      exact ⟨e, he.1, by simpa [ComparisonTree.eval_node, he.2] using hb⟩

/-- Connect semantic hardness to PaperLib's actual selection complexity. -/
theorem selectionHard_poset_lower_bound (P : PartialOrder α) (i d : ℕ)
    (hi : 1 ≤ i) (hic : i ≤ Fintype.card α)
    (h : SelectionHard
      {e | @Equiv.IsLinearExtension _ _ _ P.toLE e}
      ⟨i - 1, by omega⟩ d) :
    d + 1 ≤ posetSelectionComplexity P i := by
  apply (le_posetSelectionComplexity_iff hi hic).mpr
  intro T hs
  by_contra hn
  have hd : T.depth ≤ d := by omega
  obtain ⟨e, he, hb⟩ := h T hd
  exact hb (hs.eval_eq e he)

end Order
