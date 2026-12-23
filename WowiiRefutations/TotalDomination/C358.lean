/-
Copyright 2026 Bora Berk Akdeniz.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import WowiiRefutations.Helpers

/-! Refutation of WOWII 358. -/

@[expose] public section

namespace WowiiRefutations.C358

open SimpleGraph WOWIIRefute

/-- The path `0 … 14` with the leaves `15, 16, 17, 18` at `3, 6, 8, 11`. -/
abbrev t358 : SimpleGraph (Fin 19) := edgeGraph 19
    [(0, 1), (1, 2), (2, 3), (3, 4), (4, 5), (5, 6), (6, 7), (7, 8), (8, 9), (9, 10), (10, 11),
     (11, 12), (12, 13), (13, 14), (3, 15), (6, 16), (8, 17), (11, 18)]

lemma t358_tree : t358.IsTree :=
  isTree_of_parent 0 ![0, 0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 3, 6, 8, 11]
    ![0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 4, 7, 9, 12] (by decide)
    (by decide +kernel)

/-- The distance table of the counterexample. -/
def d358 : Fin 19 → Fin 19 → ℕ :=
  ![![0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 4, 7, 9, 12], ![1, 0, 1, 2, 3, 4, 5, 6, 7,
  8, 9, 10, 11, 12, 13, 3, 6, 8, 11], ![2, 1, 0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 2, 5, 7,
  10], ![3, 2, 1, 0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 1, 4, 6, 9], ![4, 3, 2, 1, 0, 1, 2, 3, 4,
  5, 6, 7, 8, 9, 10, 2, 3, 5, 8], ![5, 4, 3, 2, 1, 0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 3, 2, 4, 7], ![6,
  5, 4, 3, 2, 1, 0, 1, 2, 3, 4, 5, 6, 7, 8, 4, 1, 3, 6], ![7, 6, 5, 4, 3, 2, 1, 0, 1, 2, 3, 4, 5,
  6, 7, 5, 2, 2, 5], ![8, 7, 6, 5, 4, 3, 2, 1, 0, 1, 2, 3, 4, 5, 6, 6, 3, 1, 4], ![9, 8, 7, 6, 5,
  4, 3, 2, 1, 0, 1, 2, 3, 4, 5, 7, 4, 2, 3], ![10, 9, 8, 7, 6, 5, 4, 3, 2, 1, 0, 1, 2, 3, 4, 8, 5,
  3, 2], ![11, 10, 9, 8, 7, 6, 5, 4, 3, 2, 1, 0, 1, 2, 3, 9, 6, 4, 1], ![12, 11, 10, 9, 8, 7, 6,
  5, 4, 3, 2, 1, 0, 1, 2, 10, 7, 5, 2], ![13, 12, 11, 10, 9, 8, 7, 6, 5, 4, 3, 2, 1, 0, 1, 11, 8,
  6, 3], ![14, 13, 12, 11, 10, 9, 8, 7, 6, 5, 4, 3, 2, 1, 0, 12, 9, 7, 4], ![4, 3, 2, 1, 2, 3, 4,
  5, 6, 7, 8, 9, 10, 11, 12, 0, 5, 7, 10], ![7, 6, 5, 4, 3, 2, 1, 2, 3, 4, 5, 6, 7, 8, 9, 5, 0, 4,
  7], ![9, 8, 7, 6, 5, 4, 3, 2, 1, 2, 3, 4, 5, 6, 7, 7, 4, 0, 5], ![12, 11, 10, 9, 8, 7, 6, 5, 4,
  3, 2, 1, 2, 3, 4, 10, 7, 5, 0]]

lemma t358_dist (u v : Fin 19) : t358.dist u v = d358 u v :=
  dist_eq_of_table d358 (by decide +kernel) (by decide +kernel) (by decide +kernel) u v

lemma t358_mem (v : Fin 19) : v ∈ t358.center ↔ v ∈ ({7} : Finset (Fin 19)) := by
  rw [mem_center_iff_table t358_tree.connected d358 t358_dist 7 (by decide +kernel)]
  revert v
  decide +kernel

open scoped Classical in
lemma t358_isolated : 6 ≤ ((Finset.univ.filter fun v => ∃ u, t358.Adj v u ∧ t358.degree u = 1).filter
    fun v => ∀ u ∈ Finset.univ.filter fun v => ∃ u, t358.Adj v u ∧ t358.degree u = 1,
      ¬ t358.Adj v u).card := by
  decide +kernel

open scoped Classical in
/-- WOWII 358 fails: the total domination number is at most `9`, while the center is `{7}`,
`ecc(C) = 7` and the six support vertices are pairwise non-adjacent, so the bound is `19/2`. -/
theorem conjecture358 :
    ¬ ∀ (α : Type) [Fintype α] [DecidableEq α] (G : SimpleGraph α) [DecidableRel G.Adj],
      G.IsTree → 2 < Fintype.card α →
      let C := Finset.univ.filter fun v => v ∈ G.center
      let eccC := (Finset.univ.filter fun v => v ∉ C).sup fun v =>
        sInf {d | ∃ x ∈ C, G.dist x v = d}
      let S := Finset.univ.filter fun v => ∃ u, G.Adj v u ∧ G.degree u = 1
      (eccC : ℝ) / 2 + (S.filter fun v => ∀ u ∈ S, ¬ G.Adj v u).card ≤ G.totalDominationNumber := by
  intro h
  have hgt : t358.totalDominationNumber ≤ 9 :=
    (totalDominationNumber_le ({1, 2, 3, 6, 7, 8, 11, 12, 13} : Finset (Fin 19))
      (by decide +kernel)).trans (by decide)
  have key2 : ∀ e I : ℕ, 7 ≤ e → 6 ≤ I → ¬ ((e : ℝ) / 2 + I ≤ t358.totalDominationNumber) := by
    intro e I he hI hle
    have he' : (7 : ℝ) ≤ e := by exact_mod_cast he
    have hI' : (6 : ℝ) ≤ I := by exact_mod_cast hI
    have hg' : (t358.totalDominationNumber : ℝ) ≤ 9 := by exact_mod_cast hgt
    linarith
  have h1 := h (Fin 19) t358 t358_tree (by decide)
  have hC : (Finset.univ.filter fun v => v ∈ t358.center) = {7} := by
    ext v
    rw [Finset.mem_filter, t358_mem]
    exact and_iff_right (Finset.mem_univ v)
  dsimp only at h1
  rw [hC] at h1
  refine key2 _ _ (le_sup_sInf_dist (G := t358) {7} 7 0 (by decide) ⟨7, by simp⟩
    (by simp only [t358_dist]; decide +kernel)) ?_ h1
  refine t358_isolated.trans (le_of_eq ?_)
  congr!

end WowiiRefutations.C358
