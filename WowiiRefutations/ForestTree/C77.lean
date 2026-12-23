/-
Copyright 2026 Bora Berk Akdeniz.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import WowiiRefutations.Helpers

/-! Refutation of WOWII 77. -/

@[expose] public section

namespace WowiiRefutations.C77

open SimpleGraph WOWIIRefute

/-- The bull: the triangle `0 1 2` with the leaves `3` at `0` and `4` at `1`. -/
abbrev bull : SimpleGraph (Fin 5) := edgeGraph 5 [(0, 1), (1, 2), (0, 2), (0, 3), (1, 4)]

lemma bull_connected : bull.Connected :=
  connected_of_parent 0 ![0, 0, 0, 0, 1] ![0, 1, 1, 1, 2] (by decide)

lemma bull_mem_center (v : Fin 5) :
    v ∈ bull.center ↔ computable_eccent bull v = computable_radius bull := by
  rw [mem_center_iff, eccent_eq_computable _ bull_connected,
    radius_eq_computable _ bull_connected, Nat.cast_inj]

lemma bull_mem_maxEccentricityVertices (v : Fin 5) :
    v ∈ bull.maxEccentricityVertices ↔ computable_eccent bull v = computable_ediam bull := by
  simp only [maxEccentricityVertices, Set.mem_ofPred_eq, eccent_eq_computable _ bull_connected,
    ediam_eq_computable _ bull_connected, Nat.cast_inj]

open scoped Classical in
/-- WOWII 77 fails for the bull: the largest induced tree has `4` vertices, while the center is
the triangle, the periphery is the two leaves, and the bound is `16/12 + 2 + 1 = 13/3`. -/
theorem conjecture77 :
    ¬ ∀ (α : Type) [Fintype α] [DecidableEq α] (G : SimpleGraph α) [DecidableRel G.Adj],
      G.Connected →
      let C := Finset.univ.filter fun v => v ∈ G.center
      let B := Finset.univ.filter fun v => v ∈ G.maxEccentricityVertices
      let PC := (C ×ˢ Finset.univ).filter fun p => 0 < G.dist p.1 p.2
      let avgC := (∑ p ∈ PC, (G.dist p.1 p.2 : ℝ)) / PC.card
      let eccB := (Finset.univ.filter fun v => v ∉ B).sup fun v =>
        sInf {d | ∃ x ∈ B, G.dist x v = d}
      avgC + eccB + 1 ≤ G.largestInducedTreeSize := by
  intro h
  have htree : bull.largestInducedTreeSize ≤ 4 :=
    largestInducedTreeSize_le 4 [[0, 1, 2]] (by decide) (by decide)
  have key2 : ∀ S N E : ℕ, S = 16 → N = 12 → 2 ≤ E →
      ¬ ((S : ℝ) / N + E + 1 ≤ bull.largestInducedTreeSize) := by
    rintro S N E rfl rfl hE hle
    have hE' : (2 : ℝ) ≤ E := by exact_mod_cast hE
    have ht' : (bull.largestInducedTreeSize : ℝ) ≤ 4 := by exact_mod_cast htree
    norm_num at hle
    linarith
  have key : ∀ C B : Finset (Fin 5), C = {0, 1, 2} → B = {3, 4} →
      ¬ (let PC := (C ×ˢ Finset.univ).filter fun p => 0 < bull.dist p.1 p.2
        let avgC := (∑ p ∈ PC, (bull.dist p.1 p.2 : ℝ)) / PC.card
        let eccB := (Finset.univ.filter fun v => v ∉ B).sup fun v =>
          sInf {d | ∃ x ∈ B, bull.dist x v = d}
        avgC + eccB + 1 ≤ bull.largestInducedTreeSize) := by
    rintro C B rfl rfl hle
    simp only [dist_eq_computable] at hle
    rw [← Nat.cast_sum] at hle
    refine key2 _ _ _ (by decide) (by decide) ?_ hle
    refine le_trans ?_ (Finset.le_sup (f := fun v => sInf {d | ∃ x ∈ ({3, 4} : Finset (Fin 5)),
      computable_dist bull x v = d}) (b := 2) (by decide))
    refine le_csInf ⟨_, 3, by simp, rfl⟩ ?_
    rintro d ⟨x, hx, rfl⟩
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl <;> decide
  refine key _ _ ?_ ?_ (h (Fin 5) bull bull_connected)
  · ext v
    rw [Finset.mem_filter, bull_mem_center]
    revert v
    decide
  · ext v
    rw [Finset.mem_filter, bull_mem_maxEccentricityVertices]
    revert v
    decide

end WowiiRefutations.C77
