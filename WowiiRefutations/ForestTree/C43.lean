/-
Copyright 2026 Bora Berk Akdeniz.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import WowiiRefutations.Helpers

/-! Refutation of WOWII 43. -/

@[expose] public section

namespace WowiiRefutations.C43

open SimpleGraph WOWIIRefute

/-- The `10`-vertex counterexample to WOWII 43. -/
abbrev g43 : SimpleGraph (Fin 10) := edgeGraph 10
    [(0, 5), (0, 6), (0, 7), (0, 8), (0, 9), (1, 5), (1, 6), (1, 7), (1, 9), (2, 5), (2, 7), (2,
    8), (2, 9), (3, 6), (3, 8), (3, 9), (4, 7), (4, 8), (4, 9)]

lemma g43_connected : g43.Connected :=
  connected_of_parent 0 ![0, 5, 5, 6, 7, 0, 0, 0, 0, 0]
    ![0, 2, 2, 2, 2, 1, 1, 1, 1, 1] (by decide)

lemma g43_forest : g43.largestInducedForestSize ≤ 6 :=
  largestInducedForestSize_le 6
    [[0, 5, 1, 6], [0, 5, 1, 7], [0, 5, 2, 8], [0, 5, 1, 9], [0, 6, 1, 7], [0, 6, 3, 8], [0, 6, 1,
    9], [0, 7, 2, 8], [0, 7, 1, 9], [0, 8, 2, 9], [0, 5, 2, 7], [0, 5, 2, 9], [0, 6, 3, 9], [0, 7,
    4, 8], [1, 5, 2, 7], [1, 5, 2, 8, 3, 6], [1, 5, 2, 9], [2, 7, 4, 8], [1, 6, 3, 9], [1, 6, 3,
    8, 4, 7], [1, 7, 4, 9], [2, 7, 4, 9], [2, 8, 3, 9], [3, 8, 4, 9]]
    (by decide) (by decide +kernel)

lemma g43_bip : 10 ≤ g43.largestInducedBipartiteSubgraphSize :=
  le_trans (by decide) (le_largestInducedBipartiteSubgraphSize (G := g43) Finset.univ
    ![0, 0, 0, 0, 0, 1, 1, 1, 1, 1] (by decide))

lemma g43_path : 6 ≤ g43.path :=
  length_le_path_of_isInducedPath g43 [3, 8, 4, 7, 1, 5] ⟨by decide, by decide⟩

open scoped Classical in
/-- WOWII 43 fails: `b = 10`, there is an induced path on `6` vertices and the largest induced
forest has `6`; the bound is `7`. -/
theorem conjecture43 :
    ¬ ∀ (α : Type) [Fintype α] [DecidableEq α] (G : SimpleGraph α) [DecidableRel G.Adj],
      G.Connected →
      Nat.sqrt (path G * (G.largestInducedBipartiteSubgraphSize - 1)) ≤
        G.largestInducedForestSize := by
  intro h
  have key : ∀ p b : ℕ, 6 ≤ p → 10 ≤ b →
      ¬ (Nat.sqrt (p * (b - 1)) ≤ g43.largestInducedForestSize) := by
    intro p b hp hb hle
    have h7 : 7 ≤ Nat.sqrt (p * (b - 1)) :=
      Nat.le_sqrt.mpr (le_trans (by norm_num : 7 * 7 ≤ 6 * 9) (Nat.mul_le_mul hp (by omega)))
    have := g43_forest
    omega
  exact key _ _ g43_path g43_bip (h (Fin 10) g43 g43_connected)

end WowiiRefutations.C43
