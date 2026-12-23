/-
Copyright 2026 Bora Berk Akdeniz.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import WowiiRefutations.Helpers

/-! Refutation of WOWII 78. -/

@[expose] public section

namespace WowiiRefutations.C78

open SimpleGraph WOWIIRefute

/-- The `10`-vertex counterexample to WOWII 78. -/
abbrev g78 : SimpleGraph (Fin 10) := edgeGraph 10
    [(0, 6), (0, 7), (0, 9), (1, 6), (1, 8), (1, 9), (2, 7), (2, 9), (3, 8), (3, 9), (4, 9), (5,
    9), (6, 9), (7, 9)]

lemma g78_connected : g78.Connected :=
  connected_of_parent 0 ![0, 6, 7, 9, 9, 9, 0, 0, 1, 0]
    ![0, 2, 2, 2, 2, 2, 1, 1, 3, 1] (by decide)

lemma g78_tree : g78.largestInducedTreeSize ≤ 7 :=
  largestInducedTreeSize_le 7
    [[0, 6, 9], [0, 7, 9], [1, 8, 3, 9], [1, 6, 9], [2, 7, 9]]
    (by decide) (by decide +kernel)

lemma g78_lam : 6 ≤ indepNeighborsCard g78 9 :=
  le_indepNeighborsCard (G := g78) 9 ({0, 1, 2, 3, 4, 5} : Finset (Fin 10)) (by decide) (by decide)

lemma g78_path : 7 ≤ g78.path :=
  length_le_path_of_isInducedPath g78 [2, 7, 0, 6, 1, 8, 3] ⟨by decide, by decide⟩

open scoped Classical in
/-- WOWII 78 fails: there is an induced path on `7` vertices, `λ(9) ≥ 6` and the largest induced
tree has `7` vertices; the bound is `8`. -/
theorem conjecture78 :
    ¬ ∀ (α : Type) [Fintype α] [DecidableEq α] (G : SimpleGraph α) [DecidableRel G.Adj],
      G.Connected →
      ∀ v, (⌈(path G : ℝ) / 3 + indepNeighborsCard G v - 1⌉ : ℤ) ≤ G.largestInducedTreeSize := by
  intro h
  have key : ∀ p l : ℕ, 7 ≤ p → 6 ≤ l →
      ¬ ((⌈(p : ℝ) / 3 + l - 1⌉ : ℤ) ≤ g78.largestInducedTreeSize) := by
    intro p l hp hl hle
    have hp' : (7 : ℝ) ≤ p := by exact_mod_cast hp
    have hl' : (6 : ℝ) ≤ l := by exact_mod_cast hl
    have hc : ((7 : ℤ) : ℝ) < (p : ℝ) / 3 + l - 1 := by push_cast; linarith
    have := Int.lt_ceil.mpr hc
    have := g78_tree
    omega
  exact key _ _ g78_path g78_lam (h (Fin 10) g78 g78_connected 9)

end WowiiRefutations.C78
