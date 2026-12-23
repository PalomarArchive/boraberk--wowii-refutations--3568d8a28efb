/-
Copyright 2026 Bora Berk Akdeniz.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import WowiiRefutations.Helpers

/-! Refutation of WOWII 39. -/

@[expose] public section

namespace WowiiRefutations.C39

open SimpleGraph WOWIIRefute

/-- The `24`-vertex counterexample to WOWII 39. -/
abbrev g39 : SimpleGraph (Fin 24) := edgeGraph 24
    [(0, 4), (0, 5), (0, 6), (1, 4), (1, 5), (1, 6), (1, 7), (3, 4), (3, 5), (3, 6), (3, 7), (2,
    5), (2, 6), (2, 7), (0, 8), (0, 9), (0, 10), (0, 11), (1, 12), (1, 13), (1, 14), (1, 15), (2,
    16), (2, 17), (2, 18), (2, 19), (3, 20), (3, 21), (3, 22), (3, 23)]

lemma g39_connected : g39.Connected :=
  connected_of_parent 0 ![0, 4, 5, 4, 0, 0, 0, 1, 0, 0, 0, 0, 1, 1, 1, 1, 2, 2, 2, 2, 3, 3, 3, 3]
    ![0, 2, 2, 2, 1, 1, 1, 3, 1, 1, 1, 1, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3] (by decide)

/-- Any two deleted vertices miss one of these cycles. -/
def L39 : List (List (Fin 24)) :=
    [[0, 4, 1, 5], [0, 4, 1, 6], [1, 4, 3, 7], [0, 5, 1, 6], [1, 5, 2, 7], [1, 6, 2, 7], [0, 4, 3,
    5], [0, 4, 3, 6], [0, 5, 2, 6], [1, 4, 3, 5], [2, 5, 3, 6]]

lemma g39_pairs : ∀ a b : Fin 24, ∃ c ∈ L39, ∀ x ∈ c, x ≠ a ∧ x ≠ b := by decide +kernel

lemma g39_forest : g39.largestInducedForestSize ≤ 21 := by
  refine largestInducedForestSize_le_of_deleted 21 2 (by decide) L39 (by decide +kernel) ?_
  intro t ht
  obtain ⟨a, b, -, rfl⟩ := Finset.card_eq_two.mp (Finset.mem_powersetCard.mp ht).2
  obtain ⟨c, hc, h⟩ := g39_pairs a b
  exact ⟨c, hc, fun x hx => by simpa using h x hx⟩

/-- The distance table of the counterexample. -/
def d39 : Fin 24 → Fin 24 → ℕ :=
    ![![0, 2, 2, 2, 1, 1, 1, 3, 1, 1, 1, 1, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3], ![2, 0, 2, 2, 1,
    1, 1, 1, 3, 3, 3, 3, 1, 1, 1, 1, 3, 3, 3, 3, 3, 3, 3, 3], ![2, 2, 0, 2, 3, 1, 1, 1, 3, 3, 3,
    3, 3, 3, 3, 3, 1, 1, 1, 1, 3, 3, 3, 3], ![2, 2, 2, 0, 1, 1, 1, 1, 3, 3, 3, 3, 3, 3, 3, 3, 3,
    3, 3, 3, 1, 1, 1, 1], ![1, 1, 3, 1, 0, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 4, 4, 4, 4, 2, 2, 2,
    2], ![1, 1, 1, 1, 2, 0, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2], ![1, 1, 1, 1,
    2, 2, 0, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2], ![3, 1, 1, 1, 2, 2, 2, 0, 4, 4,
    4, 4, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2], ![1, 3, 3, 3, 2, 2, 2, 4, 0, 2, 2, 2, 4, 4, 4, 4,
    4, 4, 4, 4, 4, 4, 4, 4], ![1, 3, 3, 3, 2, 2, 2, 4, 2, 0, 2, 2, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4,
    4, 4], ![1, 3, 3, 3, 2, 2, 2, 4, 2, 2, 0, 2, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4], ![1, 3, 3,
    3, 2, 2, 2, 4, 2, 2, 2, 0, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4], ![3, 1, 3, 3, 2, 2, 2, 2, 4,
    4, 4, 4, 0, 2, 2, 2, 4, 4, 4, 4, 4, 4, 4, 4], ![3, 1, 3, 3, 2, 2, 2, 2, 4, 4, 4, 4, 2, 0, 2,
    2, 4, 4, 4, 4, 4, 4, 4, 4], ![3, 1, 3, 3, 2, 2, 2, 2, 4, 4, 4, 4, 2, 2, 0, 2, 4, 4, 4, 4, 4,
    4, 4, 4], ![3, 1, 3, 3, 2, 2, 2, 2, 4, 4, 4, 4, 2, 2, 2, 0, 4, 4, 4, 4, 4, 4, 4, 4], ![3, 3,
    1, 3, 4, 2, 2, 2, 4, 4, 4, 4, 4, 4, 4, 4, 0, 2, 2, 2, 4, 4, 4, 4], ![3, 3, 1, 3, 4, 2, 2, 2,
    4, 4, 4, 4, 4, 4, 4, 4, 2, 0, 2, 2, 4, 4, 4, 4], ![3, 3, 1, 3, 4, 2, 2, 2, 4, 4, 4, 4, 4, 4,
    4, 4, 2, 2, 0, 2, 4, 4, 4, 4], ![3, 3, 1, 3, 4, 2, 2, 2, 4, 4, 4, 4, 4, 4, 4, 4, 2, 2, 2, 0,
    4, 4, 4, 4], ![3, 3, 3, 1, 2, 2, 2, 2, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 0, 2, 2, 2], ![3,
    3, 3, 1, 2, 2, 2, 2, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 2, 0, 2, 2], ![3, 3, 3, 1, 2, 2, 2,
    2, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 2, 2, 0, 2], ![3, 3, 3, 1, 2, 2, 2, 2, 4, 4, 4, 4, 4,
    4, 4, 4, 4, 4, 4, 4, 2, 2, 2, 0]]

lemma g39_dist (u v : Fin 24) : g39.dist u v = d39 u v :=
  dist_eq_of_table d39 (by decide +kernel) (by decide +kernel) (by decide +kernel) u v

lemma g39_indep : 20 ≤ g39.indepNum :=
  le_trans (by decide) (le_indepNum_of (G := g39) (Finset.univ.filter fun v => 4 ≤ v.val)
    (by decide +kernel))

open scoped Classical in
/-- WOWII 39 fails: the independence number is at least `20`, the average distance from the
periphery is `212/69` and the largest induced forest has `21` vertices; the bound is `22`. -/
theorem conjecture39 :
    ¬ ∀ (α : Type) [Fintype α] [DecidableEq α] (G : SimpleGraph α) [DecidableRel G.Adj],
      G.Connected →
      let B := Finset.univ.filter fun v => v ∈ G.maxEccentricityVertices
      let PB := (B ×ˢ Finset.univ).filter fun p => 0 < G.dist p.1 p.2
      let avgB := (∑ p ∈ PB, (G.dist p.1 p.2 : ℝ)) / PB.card
      (G.indepNum : ℤ) + ⌈avgB / 3⌉ ≤ G.largestInducedForestSize := by
  intro h
  have key2 : ∀ S N : ℕ, S = 1272 → N = 414 →
      ¬ ((g39.indepNum : ℤ) + ⌈(S : ℝ) / N / 3⌉ ≤ g39.largestInducedForestSize) := by
    rintro S N rfl rfl hle
    have hc : ((1 : ℤ) : ℝ) < ((1272 : ℕ) : ℝ) / (414 : ℕ) / 3 := by norm_num
    have := Int.lt_ceil.mpr hc
    have := g39_forest
    have := g39_indep
    omega
  have key : ∀ B : Finset (Fin 24), B = Finset.univ.filter (fun v => v.val = 4 ∨ 7 ≤ v.val) →
      ¬ (let PB := (B ×ˢ Finset.univ).filter fun p => 0 < g39.dist p.1 p.2
        let avgB := (∑ p ∈ PB, (g39.dist p.1 p.2 : ℝ)) / PB.card
        (g39.indepNum : ℤ) + ⌈avgB / 3⌉ ≤ g39.largestInducedForestSize) := by
    rintro B rfl hle
    have hle := hle
    simp only [g39_dist] at hle
    rw [← Nat.cast_sum] at hle
    exact key2 _ _ (by decide +kernel) (by decide +kernel) hle
  refine key _ ?_ (h (Fin 24) g39 g39_connected)
  ext v
  rw [Finset.mem_filter, mem_maxEccentricityVertices_iff_table g39_connected d39 g39_dist 4
    (by decide +kernel)]
  revert v
  decide +kernel

end WowiiRefutations.C39
