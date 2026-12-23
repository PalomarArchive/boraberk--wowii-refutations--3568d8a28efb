/-
Copyright 2026 Bora Berk Akdeniz.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import WowiiRefutations.Helpers

/-! Refutation of WOWII 368. -/

@[expose] public section

namespace WowiiRefutations.C368

open SimpleGraph WOWIIRefute

/-- The `29`-vertex tree that refutes WOWII 368: the path `0 1 2`, the paths `i, 3 + i, 6 + i`, and leaves. -/
abbrev t368 : SimpleGraph (Fin 29) := edgeGraph 29
    [(0, 1), (1, 2), (0, 3), (1, 4), (2, 5), (3, 6), (4, 7), (5, 8), (3, 9), (3, 10), (4, 11), (4,
    12), (4, 13), (5, 14), (5, 15), (5, 16), (6, 17), (6, 18), (6, 19), (6, 20), (7, 21), (7, 22),
    (7, 23), (7, 24), (8, 25), (8, 26), (8, 27), (8, 28)]

lemma t368_tree : t368.IsTree :=
  isTree_of_parent 0
    ![0, 0, 1, 0, 1, 2, 3, 4, 5, 3, 3, 4, 4, 4, 5, 5, 5, 6, 6, 6, 6, 7, 7, 7, 7, 8, 8, 8, 8]
    ![0, 1, 2, 1, 2, 3, 2, 3, 4, 2, 2, 3, 3, 3, 4, 4, 4, 3, 3, 3, 3, 4, 4, 4, 4, 5, 5, 5, 5]
    (by decide +kernel) (by decide +kernel)

lemma t368_gt : t368.totalDominationNumber ≤ 6 :=
  le_trans (totalDominationNumber_le (G := t368) {3, 4, 5, 6, 7, 8} (by decide +kernel)) (by decide)

lemma t368_deg : (Finset.univ.val.map fun v => t368.degree v).sort (· ≥ ·) =
    [5, 5, 5, 5, 5, 4, 3, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1] :=
  List.Perm.eq_of_sortedGE (Multiset.pairwise_sort _ _).sortedGE (by decide +kernel)
    (by rw [← Multiset.coe_eq_coe, Multiset.sort_eq]; decide +kernel)

lemma s368_0 : havelHakimiStep^[0]
    [5, 5, 5, 5, 5, 4, 3, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1] =
    [5, 5, 5, 5, 5, 4, 3, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1] := rfl

lemma s368_1 : havelHakimiStep^[1]
    [5, 5, 5, 5, 5, 4, 3, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1] =
    [4, 4, 4, 4, 3, 3, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1] := by
  rw [Function.iterate_succ_apply', s368_0]
  exact havelHakimiStep_eq 5 _ _ (by decide +kernel) (by decide +kernel)

lemma s368_2 : havelHakimiStep^[2]
    [5, 5, 5, 5, 5, 4, 3, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1] =
    [3, 3, 3, 3, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1] := by
  rw [Function.iterate_succ_apply', s368_1]
  exact havelHakimiStep_eq 4 _ _ (by decide +kernel) (by decide +kernel)

lemma s368_3 : havelHakimiStep^[3]
    [5, 5, 5, 5, 5, 4, 3, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1] =
    [2, 2, 2, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1] := by
  rw [Function.iterate_succ_apply', s368_2]
  exact havelHakimiStep_eq 3 _ _ (by decide +kernel) (by decide +kernel)

lemma s368_4 : havelHakimiStep^[4]
    [5, 5, 5, 5, 5, 4, 3, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1] =
    [2, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1] := by
  rw [Function.iterate_succ_apply', s368_3]
  exact havelHakimiStep_eq 2 _ _ (by decide +kernel) (by decide +kernel)

lemma s368_5 : havelHakimiStep^[5]
    [5, 5, 5, 5, 5, 4, 3, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1] =
    [1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1] := by
  rw [Function.iterate_succ_apply', s368_4]
  exact havelHakimiStep_eq 2 _ _ (by decide +kernel) (by decide +kernel)

lemma s368_6 : havelHakimiStep^[6]
    [5, 5, 5, 5, 5, 4, 3, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1] =
    [1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 0] := by
  rw [Function.iterate_succ_apply', s368_5]
  exact havelHakimiStep_eq 1 _ _ (by decide +kernel) (by decide +kernel)

open scoped Classical in
/-- WOWII 368 fails: the total domination number is at most `6` and the first zero of the
Havel–Hakimi process appears at step `6`, so the bound is `7`. -/
theorem conjecture368 :
    ¬ ∀ (α : Type) [Fintype α] [DecidableEq α] (G : SimpleGraph α) [DecidableRel G.Adj],
      G.IsTree → 2 < Fintype.card α →
      let s : List ℕ := (Finset.univ.val.map fun v => G.degree v).sort (· ≥ ·)
      let k := sInf {i | 0 ∈ havelHakimiStep^[i] s ∨ havelHakimiStep^[i] s = []}
      1 + k ≤ G.totalDominationNumber := by
  intro h
  have h1 := h (Fin 29) t368 t368_tree (by decide)
  have hk : 6 ≤ sInf {i | 0 ∈ havelHakimiStep^[i]
      ((Finset.univ.val.map fun v => t368.degree v).sort (· ≥ ·)) ∨
      havelHakimiStep^[i] ((Finset.univ.val.map fun v => t368.degree v).sort (· ≥ ·)) = []} := by
    rw [t368_deg]
    refine le_csInf ⟨6, Or.inl (by rw [s368_6]; decide)⟩ ?_
    intro i hi
    by_contra hlt
    push Not at hlt
    rw [Set.mem_ofPred_eq] at hi
    interval_cases i
    · rw [s368_0] at hi; revert hi; decide
    · rw [s368_1] at hi; revert hi; decide
    · rw [s368_2] at hi; revert hi; decide
    · rw [s368_3] at hi; revert hi; decide
    · rw [s368_4] at hi; revert hi; decide
    · rw [s368_5] at hi; revert hi; decide
  have key : ∀ k : ℕ, 6 ≤ k → ¬ (1 + k ≤ t368.totalDominationNumber) := by
    intro k hk hle
    have := t368_gt
    omega
  exact key _ hk h1

end WowiiRefutations.C368
