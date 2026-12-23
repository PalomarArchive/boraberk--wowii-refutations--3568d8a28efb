/-
Copyright 2026 Bora Berk Akdeniz.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import WowiiRefutations.Helpers

/-! Refutation of WOWII 339. -/

@[expose] public section

namespace WowiiRefutations.C339

open SimpleGraph WOWIIRefute

/-- The tree of WOWII 339: `r = 0` with the paths `0 1 2 3`, `0 4 5 6`, `0 7 8 9`, the path
`0 10 11` with leaves `12, 13` at `11`, and the path `0 14 15` with the leaf `16` at `14` and the
leaves `17, 18` at `15`. -/
abbrev t339 : SimpleGraph (Fin 19) := edgeGraph 19
    [(0, 1), (1, 2), (2, 3), (0, 4), (4, 5), (5, 6), (0, 7), (7, 8), (8, 9), (0, 10), (10, 11),
     (11, 12), (11, 13), (0, 14), (14, 15), (14, 16), (15, 17), (15, 18)]

lemma t339_tree : t339.IsTree :=
  isTree_of_parent 0 ![0, 0, 1, 2, 0, 4, 5, 0, 7, 8, 0, 10, 11, 11, 0, 14, 14, 15, 15]
    ![0, 1, 2, 3, 1, 2, 3, 1, 2, 3, 1, 2, 3, 3, 1, 2, 2, 3, 3] (by decide)
    (by decide +kernel)

/-- The distance table of the counterexample. -/
def d339 : Fin 19 → Fin 19 → ℕ :=
  ![![0, 1, 2, 3, 1, 2, 3, 1, 2, 3, 1, 2, 3, 3, 1, 2, 2, 3, 3], ![1, 0, 1, 2, 2, 3, 4, 2, 3, 4, 2,
  3, 4, 4, 2, 3, 3, 4, 4], ![2, 1, 0, 1, 3, 4, 5, 3, 4, 5, 3, 4, 5, 5, 3, 4, 4, 5, 5], ![3, 2, 1,
  0, 4, 5, 6, 4, 5, 6, 4, 5, 6, 6, 4, 5, 5, 6, 6], ![1, 2, 3, 4, 0, 1, 2, 2, 3, 4, 2, 3, 4, 4, 2,
  3, 3, 4, 4], ![2, 3, 4, 5, 1, 0, 1, 3, 4, 5, 3, 4, 5, 5, 3, 4, 4, 5, 5], ![3, 4, 5, 6, 2, 1, 0,
  4, 5, 6, 4, 5, 6, 6, 4, 5, 5, 6, 6], ![1, 2, 3, 4, 2, 3, 4, 0, 1, 2, 2, 3, 4, 4, 2, 3, 3, 4, 4],
  ![2, 3, 4, 5, 3, 4, 5, 1, 0, 1, 3, 4, 5, 5, 3, 4, 4, 5, 5], ![3, 4, 5, 6, 4, 5, 6, 2, 1, 0, 4,
  5, 6, 6, 4, 5, 5, 6, 6], ![1, 2, 3, 4, 2, 3, 4, 2, 3, 4, 0, 1, 2, 2, 2, 3, 3, 4, 4], ![2, 3, 4,
  5, 3, 4, 5, 3, 4, 5, 1, 0, 1, 1, 3, 4, 4, 5, 5], ![3, 4, 5, 6, 4, 5, 6, 4, 5, 6, 2, 1, 0, 2, 4,
  5, 5, 6, 6], ![3, 4, 5, 6, 4, 5, 6, 4, 5, 6, 2, 1, 2, 0, 4, 5, 5, 6, 6], ![1, 2, 3, 4, 2, 3, 4,
  2, 3, 4, 2, 3, 4, 4, 0, 1, 1, 2, 2], ![2, 3, 4, 5, 3, 4, 5, 3, 4, 5, 3, 4, 5, 5, 1, 0, 2, 1, 1],
  ![2, 3, 4, 5, 3, 4, 5, 3, 4, 5, 3, 4, 5, 5, 1, 2, 0, 3, 3], ![3, 4, 5, 6, 4, 5, 6, 4, 5, 6, 4,
  5, 6, 6, 2, 1, 3, 0, 2], ![3, 4, 5, 6, 4, 5, 6, 4, 5, 6, 4, 5, 6, 6, 2, 1, 3, 2, 0]]

lemma t339_dist (u v : Fin 19) : t339.dist u v = d339 u v :=
  dist_eq_of_table d339 (by decide +kernel) (by decide +kernel) (by decide +kernel) u v

lemma t339_mem (v : Fin 19) : v ∈ t339.maxEccentricityVertices ↔ v ∈ ({3, 6, 9, 12, 13, 17, 18} : Finset (Fin 19)) := by
  rw [mem_maxEccentricityVertices_iff_table t339_tree.connected d339 t339_dist 6 (by decide +kernel)]
  revert v
  decide +kernel

lemma t339_modemax : ∀ v : Fin 19,
    (Finset.univ.filter fun w => t339.degree w = t339.degree 3).card ≤
      (Finset.univ.filter fun w => t339.degree w = t339.degree v).card → t339.degree v ≤ 1 := by
  decide +kernel

open scoped Classical in
/-- WOWII 339 fails: the total domination number is `10` (an open packing of `10` vertices), while
`ecc(B) ≤ 3`, `modemax = 1` and `γ ≤ 6`. -/
theorem conjecture339 :
    ¬ ∀ (α : Type) [Fintype α] [DecidableEq α] (G : SimpleGraph α) [DecidableRel G.Adj],
      G.IsTree → 2 < Fintype.card α →
      let B := Finset.univ.filter fun v => v ∈ G.maxEccentricityVertices
      let eccB := (Finset.univ.filter fun v => v ∉ B).sup fun v =>
        sInf {d | ∃ x ∈ B, G.dist x v = d}
      let f : ℕ → ℕ := fun d => (Finset.univ.filter fun v => G.degree v = d).card
      let modemax :=
        (Finset.univ.filter fun v => ∀ u, f (G.degree u) ≤ f (G.degree v)).sup fun v => G.degree v
      G.totalDominationNumber ≤ eccB + modemax * G.dominationNumber := by
  intro h
  have hgt : 10 ≤ t339.totalDominationNumber :=
    (by decide : 10 ≤ ({1, 2, 5, 6, 8, 9, 11, 12, 15, 17} : Finset (Fin 19)).card).trans
      (le_totalDominationNumber _ {1, 2, 4, 5, 7, 8, 10, 11, 14, 15} (by decide +kernel)
        (by decide +kernel))
  have hg : t339.dominationNumber ≤ 6 :=
    (dominationNumber_le ({2, 5, 8, 11, 14, 15} : Finset (Fin 19)) (by decide +kernel)).trans
      (by decide)
  have key2 : ∀ e m g : ℕ, e ≤ 3 → m ≤ 1 → g ≤ 6 →
      ¬ (t339.totalDominationNumber ≤ e + m * g) := by
    intro e m g he hm hg' hle
    have := Nat.mul_le_mul hm hg'
    omega
  have h1 := h (Fin 19) t339 t339_tree (by decide)
  have hB : (Finset.univ.filter fun v => v ∈ t339.maxEccentricityVertices) =
      {3, 6, 9, 12, 13, 17, 18} := by
    ext v
    rw [Finset.mem_filter, t339_mem]
    exact and_iff_right (Finset.mem_univ v)
  dsimp only at h1
  rw [hB] at h1
  refine key2 _ _ _ (sup_sInf_dist_le (G := t339) {3, 6, 9, 12, 13, 17, 18} 3
    ![3, 3, 3, 3, 6, 6, 6, 9, 9, 9, 12, 12, 12, 13, 17, 17, 17, 17, 18]
    (by simp only [t339_dist]; decide +kernel)) ?_ hg h1
  refine Finset.sup_le fun v hv => t339_modemax v ?_
  exact ((@Finset.mem_filter _ _ (_) _ _).mp hv).2 3

end WowiiRefutations.C339
