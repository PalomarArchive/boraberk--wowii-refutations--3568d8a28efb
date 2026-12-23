/-
Copyright 2026 Bora Berk Akdeniz.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import WowiiRefutations.Helpers

/-! Refutation of WOWII 293. -/

@[expose] public section

namespace WowiiRefutations.C293

open SimpleGraph WOWIIRefute

/-- The `36`-vertex counterexample to WOWII 293. -/
abbrev g293 : SimpleGraph (Fin 36) := edgeGraph 36
    [(0, 1), (0, 2), (0, 3), (0, 4), (0, 5), (0, 7), (0, 8), (0, 9), (0, 10), (0, 11), (1, 2), (1,
    3), (1, 4), (1, 5), (1, 6), (1, 8), (1, 9), (1, 10), (1, 11), (2, 3), (2, 4), (2, 5), (2, 6),
    (2, 7), (2, 9), (2, 10), (2, 11), (3, 4), (3, 5), (3, 6), (3, 7), (3, 8), (3, 10), (3, 11),
    (4, 5), (4, 6), (4, 7), (4, 8), (4, 9), (4, 11), (5, 6), (5, 7), (5, 8), (5, 9), (5, 10), (6,
    7), (6, 8), (6, 9), (6, 10), (6, 11), (7, 8), (7, 9), (7, 10), (7, 11), (8, 9), (8, 10), (8,
    11), (9, 10), (9, 11), (10, 11), (0, 12), (1, 13), (2, 14), (3, 15), (4, 16), (5, 17), (6,
    18), (7, 19), (8, 20), (9, 21), (10, 22), (11, 23), (12, 24), (13, 25), (14, 26), (15, 27),
    (16, 28), (17, 29), (18, 30), (19, 31), (20, 32), (21, 33), (22, 34), (23, 35)]

lemma g293_connected : g293.Connected :=
  connected_of_parent 0
    ![0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15,
    16, 17, 18, 19, 20, 21, 22, 23]
    ![0, 1, 1, 1, 1, 1, 2, 1, 1, 1, 1, 1, 1, 2, 2, 2, 2, 2, 3, 2, 2, 2, 2, 2, 2, 3, 3, 3, 3, 3, 4,
    3, 3, 3, 3, 3] (by decide +kernel)

lemma g293_gt : 24 ≤ g293.totalDominationNumber :=
  le_trans (by decide) (le_totalDominationNumber (G := g293)
    (Finset.univ.filter fun v => 12 ≤ v.val) (Finset.univ.filter fun v => v.val < 24)
    (by decide +kernel) (by decide +kernel))

lemma g293_deg : (Finset.univ.val.map fun v => g293.degree v).sort (· ≥ ·) =
    [11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 1, 1, 1,
    1, 1, 1, 1, 1, 1, 1, 1, 1] :=
  List.Perm.eq_of_sortedGE (Multiset.pairwise_sort _ _).sortedGE (by decide +kernel)
    (by rw [← Multiset.coe_eq_coe, Multiset.sort_eq]; decide +kernel)

lemma g293_residue : g293.residue = 11 := by
  unfold residue
  rw [g293_deg]
  rw [residueAux.eq_3 _ _ (by decide), havelHakimiStep_eq 11 _ [10, 10, 10, 10, 10, 10, 10, 10,
  10, 10, 10, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]
  (by decide +kernel) (by decide +kernel), residueAux.eq_3 _ _ (by decide), havelHakimiStep_eq 10
  _ [9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1,
  1, 1, 1] (by decide +kernel) (by decide +kernel), residueAux.eq_3 _ _ (by decide),
  havelHakimiStep_eq 9 _ [8, 8, 8, 8, 8, 8, 8, 8, 8, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 1, 1, 1,
  1, 1, 1, 1, 1, 1, 1, 1, 1] (by decide +kernel) (by decide +kernel), residueAux.eq_3 _ _
  (by decide), havelHakimiStep_eq 8 _ [7, 7, 7, 7, 7, 7, 7, 7, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2,
  1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1] (by decide +kernel) (by decide +kernel), residueAux.eq_3 _ _
  (by decide), havelHakimiStep_eq 7 _ [6, 6, 6, 6, 6, 6, 6, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 1,
  1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1] (by decide +kernel) (by decide +kernel), residueAux.eq_3 _ _
  (by decide), havelHakimiStep_eq 6 _ [5, 5, 5, 5, 5, 5, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 1, 1,
  1, 1, 1, 1, 1, 1, 1, 1, 1, 1] (by decide +kernel) (by decide +kernel), residueAux.eq_3 _ _
  (by decide), havelHakimiStep_eq 5 _ [4, 4, 4, 4, 4, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 1, 1, 1,
  1, 1, 1, 1, 1, 1, 1, 1, 1] (by decide +kernel) (by decide +kernel), residueAux.eq_3 _ _
  (by decide), havelHakimiStep_eq 4 _ [3, 3, 3, 3, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 1, 1, 1, 1,
  1, 1, 1, 1, 1, 1, 1, 1] (by decide +kernel) (by decide +kernel), residueAux.eq_3 _ _
  (by decide), havelHakimiStep_eq 3 _ [2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 1, 1, 1, 1, 1,
  1, 1, 1, 1, 1, 1, 1] (by decide +kernel) (by decide +kernel), residueAux.eq_3 _ _ (by decide),
  havelHakimiStep_eq 2 _ [2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1,
  1, 1] (by decide +kernel) (by decide +kernel), residueAux.eq_3 _ _ (by decide),
  havelHakimiStep_eq 2 _ [2, 2, 2, 2, 2, 2, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1,
  1] (by decide +kernel) (by decide +kernel), residueAux.eq_3 _ _ (by decide), havelHakimiStep_eq
  2 _ [2, 2, 2, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1] (by decide +kernel)
  (by decide +kernel), residueAux.eq_3 _ _ (by decide), havelHakimiStep_eq 2 _ [2, 2, 2, 1, 1, 1,
  1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1] (by decide +kernel) (by decide +kernel),
  residueAux.eq_3 _ _ (by decide), havelHakimiStep_eq 2 _ [1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1,
  1, 1, 1, 1, 1, 1, 1, 1, 1] (by decide +kernel) (by decide +kernel), residueAux.eq_3 _ _
  (by decide), havelHakimiStep_eq 1 _ [1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1,
  0] (by decide +kernel) (by decide +kernel), residueAux.eq_3 _ _ (by decide), havelHakimiStep_eq
  1 _ [1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 0, 0] (by decide +kernel)
  (by decide +kernel), residueAux.eq_3 _ _ (by decide), havelHakimiStep_eq 1 _ [1, 1, 1, 1, 1, 1,
  1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 0, 0, 0] (by decide +kernel) (by decide +kernel), residueAux.eq_3
  _ _ (by decide), havelHakimiStep_eq 1 _ [1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 0, 0, 0, 0]
  (by decide +kernel) (by decide +kernel), residueAux.eq_3 _ _ (by decide), havelHakimiStep_eq 1 _
  [1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 0, 0, 0, 0, 0] (by decide +kernel) (by decide +kernel),
  residueAux.eq_3 _ _ (by decide), havelHakimiStep_eq 1 _ [1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 0, 0, 0,
  0, 0, 0] (by decide +kernel) (by decide +kernel), residueAux.eq_3 _ _ (by decide),
  havelHakimiStep_eq 1 _ [1, 1, 1, 1, 1, 1, 1, 1, 0, 0, 0, 0, 0, 0, 0] (by decide +kernel)
  (by decide +kernel), residueAux.eq_3 _ _ (by decide), havelHakimiStep_eq 1 _ [1, 1, 1, 1, 1, 1,
  0, 0, 0, 0, 0, 0, 0, 0] (by decide +kernel) (by decide +kernel), residueAux.eq_3 _ _
  (by decide), havelHakimiStep_eq 1 _ [1, 1, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0] (by decide +kernel)
  (by decide +kernel), residueAux.eq_3 _ _ (by decide), havelHakimiStep_eq 1 _ [1, 1, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0] (by decide +kernel) (by decide +kernel), residueAux.eq_3 _ _ (by decide),
  havelHakimiStep_eq 1 _ [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] (by decide +kernel)
  (by decide +kernel), residueAux.eq_2]
  rfl

/-- WOWII 293 fails: the total domination number is at least `24` and the residue is `11`. -/
theorem conjecture293 :
    ¬ ∀ (α : Type) [Fintype α] [DecidableEq α] (G : SimpleGraph α) [DecidableRel G.Adj],
      G.Connected → 2 < Fintype.card α →
      G.totalDominationNumber ≤ 2 * G.residue := by
  intro h
  have h1 := h (Fin 36) g293 g293_connected (by decide)
  have := g293_gt
  have := g293_residue
  omega

end WowiiRefutations.C293
