/-
Copyright 2026 Bora Berk Akdeniz.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import WowiiRefutations.Helpers

/-! Refutation of WOWII 378. -/

@[expose] public section

namespace WowiiRefutations.C378

open SimpleGraph WOWIIRefute

/-- The vertex `0` with the leaves `1, 2` and the path `0 3 4`. -/
abbrev t378 : SimpleGraph (Fin 5) := edgeGraph 5
    [(0, 1), (0, 2), (0, 3), (3, 4)]

lemma t378_tree : t378.IsTree :=
  isTree_of_parent 0 ![0, 0, 0, 0, 3]
    ![0, 1, 1, 1, 2] (by decide)
    (by decide +kernel)

open scoped Classical in
/-- WOWII 378 fails: the total domination number is `2`, while the vertex of maximum degree forms
one component and the average distance to the degree-`2` vertex `3` is `6/4`. -/
theorem conjecture378 :
    ¬ ∀ (α : Type) [Fintype α] [DecidableEq α] (G : SimpleGraph α) [DecidableRel G.Adj],
      G.IsTree → 2 < Fintype.card α →
      let M := Finset.univ.filter fun v => G.degree v = G.maxDegree
      let D2 := Finset.univ.filter fun v => G.degree v = 2
      let O := Finset.univ.filter fun v => v ∉ D2
      Nat.card (G.induce (M : Set α)).ConnectedComponent +
          (∑ v ∈ O, (sInf {d | ∃ x ∈ D2, G.dist x v = d} : ℝ)) / O.card ≤
        G.totalDominationNumber := by
  intro h
  have hgt : t378.totalDominationNumber ≤ 2 :=
    (totalDominationNumber_le ({0, 3} : Finset (Fin 5)) (by decide)).trans (by decide)
  have key2 : ∀ (c S N : ℕ) (a : ℝ), 1 ≤ c → S = 6 → N = 4 → (S : ℝ) / N ≤ a →
      ¬ ((c : ℝ) + a ≤ t378.totalDominationNumber) := by
    intro c S N a hc hS hN ha hle
    subst hS hN
    have hc' : (1 : ℝ) ≤ c := by exact_mod_cast hc
    have : (t378.totalDominationNumber : ℝ) ≤ 2 := by exact_mod_cast hgt
    norm_num at ha
    linarith
  have hc := le_card_connectedComponent_induce (G := t378)
    (Finset.univ.filter fun v => t378.degree v = t378.maxDegree) 1 (fun _ => 0) ![0]
    (by decide +kernel) (by decide +kernel)
  have ha := avg_sInf_dist_ge (G := t378) (Finset.univ.filter fun v => t378.degree v = 2)
    ⟨3, by decide +kernel⟩ ![1, 2, 2, 0, 1] (by simp only [dist_eq_computable]; decide +kernel)
  rw [← Nat.cast_sum] at ha
  exact key2 _ _ _ _ hc (by decide +kernel) (by decide +kernel) ha
    (h (Fin 5) t378 t378_tree (by decide))

end WowiiRefutations.C378
