/-
Copyright 2026 Bora Berk Akdeniz.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import WowiiRefutations.Helpers

/-! Refutation of WOWII 56. -/

@[expose] public section

namespace WowiiRefutations.C56

open SimpleGraph WOWIIRefute

/-- The `10`-vertex counterexample to WOWII 56. -/
abbrev g56 : SimpleGraph (Fin 10) := edgeGraph 10
    [(0, 2), (0, 4), (0, 6), (0, 8), (0, 9), (1, 3), (1, 5), (1, 7), (1, 9), (2, 4), (2, 6), (2,
    8), (3, 5), (3, 7), (3, 9), (4, 6), (4, 8), (5, 7), (5, 9), (6, 8), (7, 9)]

lemma g56_connected : g56.Connected :=
  connected_of_parent 0 ![0, 9, 0, 9, 0, 9, 0, 9, 0, 0]
    ![0, 2, 1, 2, 1, 2, 1, 2, 1, 1] (by decide)

lemma g56_forest : g56.largestInducedForestSize ≤ 4 :=
  largestInducedForestSize_le_of_deleted 4 5 (by decide)
    [[0, 2, 4], [1, 3, 5], [0, 2, 6], [1, 3, 7], [0, 2, 8], [1, 3, 9], [1, 5, 7], [1, 5, 9], [1,
    7, 9], [0, 4, 6], [0, 4, 8], [0, 6, 8], [3, 5, 7], [3, 5, 9], [3, 7, 9], [5, 7, 9], [2, 4, 6],
    [2, 4, 8], [2, 6, 8], [4, 6, 8]]
    (by decide) (by decide +kernel)

lemma g56_dist : 3 ≤ distMaxSet g56 {v | g56.degree v = g56.minDegree} := by
  unfold distMaxSet
  refine le_trans ?_ (Finset.le_sup (f := fun p : Fin 10 × Fin 10 => g56.dist p.1 p.2)
    (b := (1, 2)) ?_)
  · rw [dist_eq_computable]
    decide +kernel
  · have hdeg : g56.degree 1 = g56.minDegree ∧ g56.degree 2 = g56.minDegree := by decide +kernel
    exact Finset.mem_product.mpr ⟨(@Finset.mem_filter _ _ (_) _ _).mpr ⟨Finset.mem_univ _, hdeg.1⟩,
      (@Finset.mem_filter _ _ (_) _ _).mpr ⟨Finset.mem_univ _, hdeg.2⟩⟩

open scoped Classical in
/-- WOWII 56 fails: two vertices of minimum degree have distance `3`, the complement has average
degree `24/5` and the largest induced forest has `4` vertices; the bound is `5`. -/
theorem conjecture56 :
    ¬ ∀ (α : Type) [Fintype α] [DecidableEq α] (G : SimpleGraph α) [DecidableRel G.Adj],
      G.Connected →
      let A := {v | G.degree v = G.minDegree}
      let avgc := (∑ v, (Gᶜ.degree v : ℝ)) / Fintype.card α
      (⌈Real.sqrt (distMaxSet G A * (1 + avgc))⌉ : ℤ) ≤ G.largestInducedForestSize := by
  intro h
  have key : ∀ d S : ℕ, 3 ≤ d → S = 48 →
      ¬ ((⌈Real.sqrt ((d : ℝ) * (1 + (S : ℝ) / (10 : ℕ)))⌉ : ℤ) ≤ g56.largestInducedForestSize) := by
    rintro d S hd rfl hle
    have hd' : (3 : ℝ) ≤ d := by exact_mod_cast hd
    have hc : ((4 : ℤ) : ℝ) < Real.sqrt ((d : ℝ) * (1 + ((48 : ℕ) : ℝ) / (10 : ℕ))) := by
      rw [Real.lt_sqrt (by norm_num)]
      norm_num
      linarith
    have := Int.lt_ceil.mpr hc
    have := g56_forest
    omega
  have h1 := h (Fin 10) g56 g56_connected
  simp only [Fintype.card_fin] at h1
  rw [← Nat.cast_sum] at h1
  exact key _ _ g56_dist (by decide +kernel) h1

end WowiiRefutations.C56
