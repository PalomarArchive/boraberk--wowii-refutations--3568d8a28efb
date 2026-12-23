/-
Copyright 2026 Bora Berk Akdeniz.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import WowiiRefutations.Helpers

/-! Refutation of WOWII 73. -/

@[expose] public section

namespace WowiiRefutations.C73

open SimpleGraph WOWIIRefute

/-- The `11`-vertex counterexample to WOWII 73. -/
abbrev g73 : SimpleGraph (Fin 11) := edgeGraph 11
    [(0, 8), (1, 8), (2, 8), (3, 8), (4, 9), (5, 9), (6, 9), (7, 9), (0, 10), (1, 10), (2, 10),
    (4, 10), (5, 10), (6, 10)]

lemma g73_connected : g73.Connected :=
  connected_of_parent 0 ![0, 8, 8, 8, 10, 10, 10, 9, 0, 4, 0]
    ![0, 2, 2, 2, 2, 2, 2, 4, 1, 3, 1] (by decide)

lemma g73_tree : g73.largestInducedTreeSize ≤ 7 :=
  largestInducedTreeSize_le 7
    [[0, 8, 1, 10], [4, 9, 5, 10], [4, 9, 6, 10], [5, 9, 6, 10], [0, 8, 2, 10], [1, 8, 2, 10]]
    (by decide) (by decide +kernel)

lemma g73_lam : 6 ≤ indepNeighborsCard g73 10 :=
  le_indepNeighborsCard (G := g73) 10 ({0, 1, 2, 4, 5, 6} : Finset (Fin 11)) (by decide) (by decide)

open scoped Classical in
/-- WOWII 73 fails: the average eccentricity is `49/11`, `λ(10) ≥ 6` and the largest induced tree
has `7` vertices; the bound is `8`. -/
theorem conjecture73 :
    ¬ ∀ (α : Type) [Fintype α] [DecidableEq α] (G : SimpleGraph α) [DecidableRel G.Adj],
      G.Connected →
      let avgecc := (∑ v, ((G.eccent v).toNat : ℝ)) / Fintype.card α
      ∀ v, ⌊avgecc / 2⌋ + indepNeighborsCard G v ≤ (G.largestInducedTreeSize : ℤ) := by
  intro h
  have key : ∀ l S : ℕ, 6 ≤ l → S = 49 →
      ¬ (⌊(S : ℝ) / (11 : ℕ) / 2⌋ + (l : ℤ) ≤ (g73.largestInducedTreeSize : ℤ)) := by
    rintro l S hl rfl hle
    have h2 : (2 : ℤ) ≤ ⌊((49 : ℕ) : ℝ) / (11 : ℕ) / 2⌋ := Int.le_floor.mpr (by norm_num)
    have := g73_tree
    omega
  have h1 := h (Fin 11) g73 g73_connected 10
  simp only [eccent_eq_computable _ g73_connected, ENat.toNat_natCast, Fintype.card_fin] at h1
  rw [← Nat.cast_sum] at h1
  exact key _ _ g73_lam (by decide +kernel) h1

end WowiiRefutations.C73
