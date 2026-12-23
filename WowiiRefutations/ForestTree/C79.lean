/-
Copyright 2026 Bora Berk Akdeniz.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import WowiiRefutations.Helpers

/-! Refutation of WOWII 79. -/

@[expose] public section

namespace WowiiRefutations.C79

open SimpleGraph WOWIIRefute

/-- The `11`-vertex counterexample to WOWII 79. -/
abbrev g79 : SimpleGraph (Fin 11) := edgeGraph 11
    [(0, 4), (0, 8), (1, 5), (1, 8), (1, 9), (1, 10), (2, 6), (2, 9), (3, 7), (3, 10), (4, 8), (6,
    9), (7, 10), (8, 9), (8, 10), (9, 10)]

lemma g79_connected : g79.Connected :=
  connected_of_parent 0 ![0, 8, 9, 10, 0, 1, 9, 10, 0, 8, 8]
    ![0, 2, 3, 3, 1, 3, 3, 3, 1, 2, 2] (by decide)

lemma g79_tree : g79.largestInducedTreeSize ≤ 4 :=
  largestInducedTreeSize_le 4
    [[1, 8, 9], [1, 8, 10], [0, 4, 8], [2, 6, 9], [8, 9, 10], [3, 7, 10], [1, 9, 10]]
    (by decide) (by decide +kernel)

open scoped Classical in
/-- WOWII 79 fails: the average distance is `112/55` and the largest induced tree has `4`
vertices; the bound is `5`. -/
theorem conjecture79 :
    ¬ ∀ (α : Type) [Fintype α] [DecidableEq α] (G : SimpleGraph α) [DecidableRel G.Adj],
      G.Connected →
      ((Fintype.card α % 2 : ℕ) : ℤ) * ⌈2 * G.averageDistance⌉ ≤ G.largestInducedTreeSize := by
  intro h
  have key : ∀ S : ℕ, S = 224 →
      ¬ (((11 % 2 : ℕ) : ℤ) * ⌈2 * ((S : ℝ) / (((11 : ℕ) : ℝ) * (((11 : ℕ) : ℝ) - 1)))⌉ ≤
        g79.largestInducedTreeSize) := by
    rintro S rfl hle
    have hc : ((4 : ℤ) : ℝ) <
        2 * (((224 : ℕ) : ℝ) / (((11 : ℕ) : ℝ) * (((11 : ℕ) : ℝ) - 1))) := by norm_num
    have := Int.lt_ceil.mpr hc
    have := g79_tree
    rw [show ((11 % 2 : ℕ) : ℤ) = 1 by norm_num, one_mul] at hle
    omega
  have h1 := h (Fin 11) g79 g79_connected
  simp only [averageDistance, Fintype.card_fin] at h1
  rw [if_pos (by norm_num)] at h1
  simp only [dist_eq_computable, ← Nat.cast_sum] at h1
  exact key _ (by decide +kernel) h1

end WowiiRefutations.C79
