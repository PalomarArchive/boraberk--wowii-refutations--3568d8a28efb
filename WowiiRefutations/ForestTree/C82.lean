/-
Copyright 2026 Bora Berk Akdeniz.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import WowiiRefutations.Helpers

/-! Refutation of WOWII 82. -/

@[expose] public section

namespace WowiiRefutations.C82

open SimpleGraph WOWIIRefute

/-- The `11`-vertex counterexample to WOWII 82. -/
abbrev g82 : SimpleGraph (Fin 11) := edgeGraph 11
    [(0, 6), (0, 7), (0, 10), (1, 6), (1, 8), (2, 7), (3, 8), (4, 9), (4, 10), (5, 9), (6, 10)]

lemma g82_connected : g82.Connected :=
  connected_of_parent 0 ![0, 6, 7, 8, 10, 9, 0, 0, 1, 4, 0]
    ![0, 2, 2, 4, 2, 4, 1, 1, 3, 3, 1] (by decide)

lemma g82_tree : g82.largestInducedTreeSize ≤ 8 :=
  largestInducedTreeSize_le 8
    [[0, 6, 10]]
    (by decide) (by decide +kernel)

open scoped Classical in
/-- WOWII 82 fails: the vertex `2` has distance `6` from the periphery `{3, 5}` and the largest
induced tree has `8` vertices; the bound is `10`. -/
theorem conjecture82 :
    ¬ ∀ (α : Type) [Fintype α] [DecidableEq α] [Nontrivial α] (G : SimpleGraph α) [DecidableRel G.Adj],
      G.Connected →
      let B := Finset.univ.filter fun v => v ∈ G.maxEccentricityVertices
      let eccB := (Finset.univ.filter fun v => v ∉ B).sup fun v =>
        sInf {d | ∃ x ∈ B, G.dist x v = d}
      2 * ⌈((2 * eccB + 1 : ℕ) : ℝ) / 3⌉ ≤ (G.largestInducedTreeSize : ℤ) := by
  intro h
  have key2 : ∀ e : ℕ, 6 ≤ e →
      ¬ (2 * ⌈((2 * e + 1 : ℕ) : ℝ) / 3⌉ ≤ (g82.largestInducedTreeSize : ℤ)) := by
    intro e he hle
    have he' : (6 : ℝ) ≤ e := by exact_mod_cast he
    have hc : ((4 : ℤ) : ℝ) < ((2 * e + 1 : ℕ) : ℝ) / 3 := by push_cast; linarith
    have := Int.lt_ceil.mpr hc
    have := g82_tree
    omega
  have key : ∀ B : Finset (Fin 11), B = {3, 5} →
      ¬ (let eccB := (Finset.univ.filter fun v => v ∉ B).sup fun v =>
          sInf {d | ∃ x ∈ B, g82.dist x v = d}
        2 * ⌈((2 * eccB + 1 : ℕ) : ℝ) / 3⌉ ≤ (g82.largestInducedTreeSize : ℤ)) := by
    rintro B rfl hle
    refine key2 _ (le_sup_sInf_dist (G := g82) _ 6 2 (by decide) (by simp) ?_) hle
    simp only [dist_eq_computable]
    decide +kernel
  refine key _ ?_ (h (Fin 11) g82 g82_connected)
  ext v
  rw [Finset.mem_filter, mem_maxEccentricityVertices_iff g82_connected]
  revert v
  decide +kernel

end WowiiRefutations.C82
