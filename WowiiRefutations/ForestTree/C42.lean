/-
Copyright 2026 Bora Berk Akdeniz.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import WowiiRefutations.Helpers

/-! Refutation of WOWII 42. -/

@[expose] public section

namespace WowiiRefutations.C42

open SimpleGraph WOWIIRefute

/-- The `10`-vertex counterexample to WOWII 42. -/
abbrev g42 : SimpleGraph (Fin 10) := edgeGraph 10
    [(0, 4), (0, 7), (0, 9), (1, 5), (1, 8), (2, 6), (2, 8), (3, 7), (4, 7), (4, 9), (5, 8), (6,
    9), (7, 9)]

lemma g42_connected : g42.Connected :=
  connected_of_parent 0 ![0, 8, 6, 7, 0, 8, 9, 0, 2, 0]
    ![0, 5, 3, 2, 1, 5, 2, 1, 4, 1] (by decide)

lemma g42_forest : g42.largestInducedForestSize ≤ 7 :=
  largestInducedForestSize_le 7
    [[0, 4, 7], [1, 5, 8], [0, 4, 9], [0, 7, 9], [4, 7, 9]]
    (by decide) (by decide +kernel)

open scoped Classical in
/-- WOWII 42 fails: the average distance from the periphery `{1, 3, 5}` is `95/27` and the largest
induced forest has `7` vertices; the bound is `8`. -/
theorem conjecture42 :
    ¬ ∀ (α : Type) [Fintype α] [DecidableEq α] (G : SimpleGraph α) [DecidableRel G.Adj],
      G.Connected →
      let B := Finset.univ.filter fun v => v ∈ G.maxEccentricityVertices
      let PB := (B ×ˢ Finset.univ).filter fun p => 0 < G.dist p.1 p.2
      let avgB := (∑ p ∈ PB, (G.dist p.1 p.2 : ℝ)) / PB.card
      (⌈2 * avgB⌉ : ℤ) ≤ G.largestInducedForestSize := by
  intro h
  have key2 : ∀ S N : ℕ, S = 95 → N = 27 →
      ¬ ((⌈2 * ((S : ℝ) / N)⌉ : ℤ) ≤ g42.largestInducedForestSize) := by
    rintro S N rfl rfl hle
    have hc : ((7 : ℤ) : ℝ) < 2 * (((95 : ℕ) : ℝ) / (27 : ℕ)) := by norm_num
    have := Int.lt_ceil.mpr hc
    have := g42_forest
    omega
  have key : ∀ B : Finset (Fin 10), B = {1, 3, 5} →
      ¬ (let PB := (B ×ˢ Finset.univ).filter fun p => 0 < g42.dist p.1 p.2
        let avgB := (∑ p ∈ PB, (g42.dist p.1 p.2 : ℝ)) / PB.card
        (⌈2 * avgB⌉ : ℤ) ≤ g42.largestInducedForestSize) := by
    rintro B rfl hle
    have hle := hle
    simp only [dist_eq_computable] at hle
    rw [← Nat.cast_sum] at hle
    exact key2 _ _ (by decide +kernel) (by decide +kernel) hle
  refine key _ ?_ (h (Fin 10) g42 g42_connected)
  ext v
  rw [Finset.mem_filter, mem_maxEccentricityVertices_iff g42_connected]
  revert v
  decide +kernel

end WowiiRefutations.C42
