/-
Copyright 2026 Bora Berk Akdeniz.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import WowiiRefutations.Helpers

/-! Refutation of WOWII 38. -/

@[expose] public section

namespace WowiiRefutations.C38

open SimpleGraph WOWIIRefute

/-- The `10`-vertex counterexample to WOWII 38. -/
abbrev g38 : SimpleGraph (Fin 10) := edgeGraph 10
    [(0, 5), (0, 6), (0, 7), (0, 8), (0, 9), (1, 5), (1, 6), (1, 7), (1, 8), (1, 9), (2, 6), (2,
    7), (2, 8), (2, 9), (3, 7), (3, 8), (3, 9), (4, 8), (4, 9)]

lemma g38_connected : g38.Connected :=
  connected_of_parent 0 ![0, 5, 6, 7, 8, 0, 0, 0, 0, 0]
    ![0, 2, 2, 2, 2, 1, 1, 1, 1, 1] (by decide)

lemma g38_forest : g38.largestInducedForestSize ≤ 6 :=
  largestInducedForestSize_le 6
    [[0, 5, 1, 6], [0, 5, 1, 7], [0, 5, 1, 8], [0, 5, 1, 9], [0, 6, 1, 7], [0, 6, 1, 8], [0, 6, 1,
    9], [0, 7, 1, 8], [0, 7, 1, 9], [0, 8, 1, 9], [0, 6, 2, 7], [0, 6, 2, 8], [0, 6, 2, 9], [0, 7,
    2, 8], [0, 7, 2, 9], [0, 8, 2, 9], [0, 7, 3, 8], [0, 7, 3, 9], [0, 8, 3, 9], [0, 8, 4, 9], [1,
    6, 2, 7], [1, 6, 2, 8], [1, 6, 2, 9], [1, 7, 2, 8], [1, 7, 2, 9], [1, 8, 2, 9], [1, 7, 3, 8],
    [1, 7, 3, 9], [1, 8, 3, 9], [1, 8, 4, 9], [2, 7, 3, 8], [2, 7, 3, 9], [2, 8, 3, 9], [2, 8, 4,
    9], [3, 8, 4, 9]]
    (by decide) (by decide +kernel)

lemma g38_residue : g38.residue = 3 := by
  unfold residue
  rw [show (Finset.univ.val.map fun v => g38.degree v).sort (· ≥ ·) = [5, 5, 5, 5, 4, 4, 3, 3, 2, 2] from
    List.Perm.eq_of_sortedGE (Multiset.pairwise_sort _ _).sortedGE (by decide)
      (by rw [← Multiset.coe_eq_coe, Multiset.sort_eq]; decide +kernel)]
  rw [residueAux.eq_3 _ _ (by decide), havelHakimiStep_eq 5 _ [4, 4, 4, 3, 3, 3, 3, 2, 2] (by
  decide) (by decide), residueAux.eq_3 _ _ (by decide), havelHakimiStep_eq 4 _ [3, 3, 3, 3, 2, 2,
  2, 2] (by decide) (by decide), residueAux.eq_3 _ _ (by decide), havelHakimiStep_eq 3 _ [2, 2, 2,
  2, 2, 2, 2] (by decide) (by decide), residueAux.eq_3 _ _ (by decide), havelHakimiStep_eq 2 _ [2,
  2, 2, 2, 1, 1] (by decide) (by decide), residueAux.eq_3 _ _ (by decide), havelHakimiStep_eq 2 _
  [2, 1, 1, 1, 1] (by decide) (by decide), residueAux.eq_3 _ _ (by decide), havelHakimiStep_eq 2 _
  [1, 1, 0, 0] (by decide) (by decide), residueAux.eq_3 _ _ (by decide), havelHakimiStep_eq 1 _
  [0, 0, 0] (by decide) (by decide), residueAux.eq_2]
  rfl

lemma g38_bip : 10 ≤ g38.largestInducedBipartiteSubgraphSize :=
  le_trans (by decide) (le_largestInducedBipartiteSubgraphSize (G := g38) Finset.univ
    ![0, 0, 0, 0, 0, 1, 1, 1, 1, 1] (by decide))

open scoped Classical in
/-- WOWII 38 fails: `b = 10`, the residue is `3` and the largest induced forest has `6` vertices;
the bound is `7`. -/
theorem conjecture38 :
    ¬ ∀ (α : Type) [Fintype α] [DecidableEq α] (G : SimpleGraph α) [DecidableRel G.Adj],
      G.Connected →
      (⌈((G.residue + G.largestInducedBipartiteSubgraphSize : ℕ) : ℝ) / 2⌉ : ℤ) ≤
        G.largestInducedForestSize := by
  intro h
  have key : ∀ r b : ℕ, r = 3 → 10 ≤ b →
      ¬ ((⌈((r + b : ℕ) : ℝ) / 2⌉ : ℤ) ≤ g38.largestInducedForestSize) := by
    rintro r b rfl hb hle
    have hb' : (10 : ℝ) ≤ b := by exact_mod_cast hb
    have hc : ((6 : ℤ) : ℝ) < ((3 + b : ℕ) : ℝ) / 2 := by push_cast; linarith
    have := Int.lt_ceil.mpr hc
    have := g38_forest
    omega
  exact key _ _ g38_residue g38_bip (h (Fin 10) g38 g38_connected)

end WowiiRefutations.C38
