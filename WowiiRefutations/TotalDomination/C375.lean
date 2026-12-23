/-
Copyright 2026 Bora Berk Akdeniz.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import WowiiRefutations.Helpers

/-! Refutation of WOWII 375. -/

@[expose] public section

namespace WowiiRefutations.C375

open SimpleGraph WOWIIRefute

/-- The path `0 1 2 3 4`. -/
abbrev t375 : SimpleGraph (Fin 5) := edgeGraph 5
    [(0, 1), (1, 2), (2, 3), (3, 4)]

lemma t375_tree : t375.IsTree :=
  isTree_of_parent 0 ![0, 0, 1, 2, 3]
    ![0, 1, 2, 3, 4] (by decide)
    (by decide +kernel)

lemma t375_degreeSequence : degreeSequence t375 = [1, 1, 2, 2, 2] :=
  degreeSequence_eq _ (by decide) (by decide +kernel)

open scoped Classical in
/-- WOWII 375 fails for the path `P₅`: the total domination number is `3`, while the periphery is
`{0, 4}`, `ecc(B) = 2` and the lower median degree is `2`. -/
theorem conjecture375 :
    ¬ ∀ (α : Type) [Fintype α] [DecidableEq α] (G : SimpleGraph α) [DecidableRel G.Adj],
      G.IsTree → 2 < Fintype.card α →
      let B := Finset.univ.filter fun v => v ∈ G.maxEccentricityVertices
      let eccB := (Finset.univ.filter fun v => v ∉ B).sup fun v =>
        sInf {d | ∃ x ∈ B, G.dist x v = d}
      eccB + (degreeSequence G).getD ((Fintype.card α - 1) / 2) 0 ≤ G.totalDominationNumber := by
  intro h
  have hgt : t375.totalDominationNumber ≤ 3 :=
    (totalDominationNumber_le ({1, 2, 3} : Finset (Fin 5)) (by decide)).trans (by decide)
  have key2 : ∀ e m : ℕ, 2 ≤ e → m = 2 → ¬ (e + m ≤ t375.totalDominationNumber) := by
    intro e m he hm hle
    omega
  have key : ∀ B : Finset (Fin 5), B = {0, 4} →
      ¬ (let eccB := (Finset.univ.filter fun v => v ∉ B).sup fun v =>
            sInf {d | ∃ x ∈ B, t375.dist x v = d}
        eccB + (degreeSequence t375).getD ((Fintype.card (Fin 5) - 1) / 2) 0 ≤
          t375.totalDominationNumber) := by
    rintro B rfl hle
    have hE := le_sup_sInf_dist (G := t375) {0, 4} 2 2 (by decide) ⟨0, by simp⟩
      (by simp only [dist_eq_computable]; decide +kernel)
    exact key2 _ _ hE (by rw [t375_degreeSequence]; rfl) hle
  refine key _ ?_ (h (Fin 5) t375 t375_tree (by decide))
  ext v
  rw [Finset.mem_filter, mem_maxEccentricityVertices_iff t375_tree.connected]
  revert v
  decide +kernel

end WowiiRefutations.C375
