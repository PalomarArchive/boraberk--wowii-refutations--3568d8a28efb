/-
Copyright 2026 Bora Berk Akdeniz.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import WowiiRefutations.Helpers

/-! Refutation of WOWII 374. -/

@[expose] public section

namespace WowiiRefutations.C374

open SimpleGraph WOWIIRefute

/-- The path `0 1 2 3`. -/
abbrev t374 : SimpleGraph (Fin 4) := edgeGraph 4
    [(0, 1), (1, 2), (2, 3)]

lemma t374_tree : t374.IsTree :=
  isTree_of_parent 0 ![0, 0, 1, 2]
    ![0, 1, 2, 3] (by decide)
    (by decide +kernel)

lemma t374_degreeSequence : degreeSequence t374 = [1, 1, 2, 2] :=
  degreeSequence_eq _ (by decide) (by decide +kernel)

open scoped Classical in
/-- WOWII 374 fails for the path `P₄`: the total domination number is `2`, while the periphery is
`{0, 3}`, the average distance to it is `1` and the median degree is `3/2`. -/
theorem conjecture374 :
    ¬ ∀ (α : Type) [Fintype α] [DecidableEq α] (G : SimpleGraph α) [DecidableRel G.Adj],
      G.IsTree → 2 < Fintype.card α →
      let B := Finset.univ.filter fun v => v ∈ G.maxEccentricityVertices
      let O := Finset.univ.filter fun v => v ∉ B
      let d := degreeSequence G
      let n := Fintype.card α
      let median : ℝ :=
        if Odd n then d.getD (n / 2) 0 else (d.getD (n / 2 - 1) 0 + d.getD (n / 2) 0) / 2
      (∑ v ∈ O, (sInf {d | ∃ x ∈ B, G.dist x v = d} : ℝ)) / O.card + median ≤
        G.totalDominationNumber := by
  intro h
  have hgt : t374.totalDominationNumber ≤ 2 :=
    (totalDominationNumber_le ({1, 2} : Finset (Fin 4)) (by decide)).trans (by decide)
  have key2 : ∀ (S N : ℕ) (a m : ℝ), S = 2 → N = 2 → (S : ℝ) / N ≤ a → m = 3 / 2 →
      ¬ (a + m ≤ t374.totalDominationNumber) := by
    intro S N a m hS hN ha hm hle
    subst hS hN hm
    have : (t374.totalDominationNumber : ℝ) ≤ 2 := by exact_mod_cast hgt
    norm_num at ha
    linarith
  have key : ∀ B : Finset (Fin 4), B = {0, 3} →
      ¬ (let O := Finset.univ.filter fun v => v ∉ B
        let d := degreeSequence t374
        let n := Fintype.card (Fin 4)
        let median : ℝ :=
          if Odd n then d.getD (n / 2) 0 else (d.getD (n / 2 - 1) 0 + d.getD (n / 2) 0) / 2
        (∑ v ∈ O, (sInf {d | ∃ x ∈ B, t374.dist x v = d} : ℝ)) / O.card + median ≤
          t374.totalDominationNumber) := by
    rintro B rfl hle
    have ha := avg_sInf_dist_ge (G := t374) {0, 3} ⟨0, by simp⟩ ![0, 1, 1, 0]
      (by simp only [dist_eq_computable]; decide +kernel)
    rw [← Nat.cast_sum] at ha
    exact key2 _ _ _ _ (by decide) (by decide) ha
      (by rw [t374_degreeSequence]; norm_num [Fintype.card_fin, Nat.even_iff]) hle
  refine key _ ?_ (h (Fin 4) t374 t374_tree (by decide))
  ext v
  rw [Finset.mem_filter, mem_maxEccentricityVertices_iff t374_tree.connected]
  revert v
  decide +kernel

end WowiiRefutations.C374
