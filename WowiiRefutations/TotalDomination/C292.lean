/-
Copyright 2026 Bora Berk Akdeniz.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import WowiiRefutations.Helpers

/-! Refutation of WOWII 292. -/

@[expose] public section

namespace WowiiRefutations.C292

open SimpleGraph WOWIIRefute

/-- The `18`-vertex counterexample to WOWII 292. -/
abbrev g292 : SimpleGraph (Fin 18) := edgeGraph 18
    [(0, 1), (0, 2), (0, 3), (0, 4), (0, 5), (0, 6), (1, 7), (2, 8), (3, 9), (4, 10), (5, 11), (6,
    12), (7, 13), (8, 14), (9, 15), (10, 16), (11, 17)]

lemma g292_connected : g292.Connected :=
  connected_of_parent 0
    ![0, 0, 0, 0, 0, 0, 0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]
    ![0, 1, 1, 1, 1, 1, 1, 2, 2, 2, 2, 2, 2, 3, 3, 3, 3, 3] (by decide +kernel)

lemma g292_gt : 12 ≤ g292.totalDominationNumber :=
  le_trans (by decide) (le_totalDominationNumber (G := g292)
    (Finset.univ.filter fun v => 6 ≤ v.val) (Finset.univ.filter fun v => v.val < 12)
    (by decide +kernel) (by decide +kernel))

lemma g292_deg : (Finset.univ.val.map fun v => g292.degree v).sort (· ≥ ·) =
    [6, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 1, 1, 1, 1, 1, 1] :=
  List.Perm.eq_of_sortedGE (Multiset.pairwise_sort _ _).sortedGE (by decide +kernel)
    (by rw [← Multiset.coe_eq_coe, Multiset.sort_eq]; decide +kernel)

lemma g292_residue : g292.residue = 8 := by
  unfold residue
  rw [g292_deg]
  rw [residueAux.eq_3 _ _ (by decide), havelHakimiStep_eq 6 _ [2, 2, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1,
  1, 1, 1, 1, 1] (by decide +kernel) (by decide +kernel), residueAux.eq_3 _ _ (by decide),
  havelHakimiStep_eq 2 _ [2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1] (by decide +kernel)
  (by decide +kernel), residueAux.eq_3 _ _ (by decide), havelHakimiStep_eq 2 _ [1, 1, 1, 1, 1, 1,
  1, 1, 1, 1, 1, 1, 1, 1, 0] (by decide +kernel) (by decide +kernel), residueAux.eq_3 _ _
  (by decide), havelHakimiStep_eq 1 _ [1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 0, 0]
  (by decide +kernel) (by decide +kernel), residueAux.eq_3 _ _ (by decide), havelHakimiStep_eq 1 _
  [1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 0, 0, 0] (by decide +kernel) (by decide +kernel), residueAux.eq_3
  _ _ (by decide), havelHakimiStep_eq 1 _ [1, 1, 1, 1, 1, 1, 1, 1, 0, 0, 0, 0] (by decide +kernel)
  (by decide +kernel), residueAux.eq_3 _ _ (by decide), havelHakimiStep_eq 1 _ [1, 1, 1, 1, 1, 1,
  0, 0, 0, 0, 0] (by decide +kernel) (by decide +kernel), residueAux.eq_3 _ _ (by decide),
  havelHakimiStep_eq 1 _ [1, 1, 1, 1, 0, 0, 0, 0, 0, 0] (by decide +kernel) (by decide +kernel),
  residueAux.eq_3 _ _ (by decide), havelHakimiStep_eq 1 _ [1, 1, 0, 0, 0, 0, 0, 0, 0]
  (by decide +kernel) (by decide +kernel), residueAux.eq_3 _ _ (by decide), havelHakimiStep_eq 1 _
  [0, 0, 0, 0, 0, 0, 0, 0] (by decide +kernel) (by decide +kernel), residueAux.eq_2]
  rfl

/-- WOWII 292 fails: the total domination number is at least `12`, a zero appears after `3` steps
and the residue is `8`. -/
theorem conjecture292 :
    ¬ ∀ (α : Type) [Fintype α] [DecidableEq α] (G : SimpleGraph α) [DecidableRel G.Adj],
      G.Connected → 2 < Fintype.card α →
      let d := (Finset.univ.val.map fun v => G.degree v).sort (· ≥ ·)
      let k := sInf {i | 0 ∈ havelHakimiStep^[i] d ∨ havelHakimiStep^[i] d = []}
      G.totalDominationNumber ≤ k + G.residue := by
  intro h
  have h1 := h (Fin 18) g292 g292_connected (by decide)
  have hk : sInf {i | 0 ∈ havelHakimiStep^[i]
      ((Finset.univ.val.map fun v => g292.degree v).sort (· ≥ ·)) ∨
      havelHakimiStep^[i] ((Finset.univ.val.map fun v => g292.degree v).sort (· ≥ ·)) = []} ≤ 3 := by
    apply Nat.sInf_le
    left
    rw [g292_deg]
    simp only [Function.iterate_succ, Function.iterate_zero, Function.comp, id]
    rw [havelHakimiStep_eq 6 _ [2, 2, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1] (by decide)
    (by decide +kernel), havelHakimiStep_eq 2 _ [2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]
    (by decide) (by decide +kernel), havelHakimiStep_eq 2 _ [1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1,
    1, 1, 0] (by decide) (by decide +kernel)]
    decide
  have key : ∀ k : ℕ, k ≤ 3 → ¬ (g292.totalDominationNumber ≤ k + g292.residue) := by
    intro k hk hle
    have := g292_gt
    have := g292_residue
    omega
  exact key _ hk h1

end WowiiRefutations.C292
