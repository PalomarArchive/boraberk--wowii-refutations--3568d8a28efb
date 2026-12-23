/-
Copyright 2026 Bora Berk Akdeniz.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import WowiiRefutations.Helpers

/-! Refutation of WOWII 74. -/

@[expose] public section

namespace WowiiRefutations.C74

open SimpleGraph WOWIIRefute

/-- The net: the triangle `0 1 2` with the leaves `3`, `4`, `5` at `0`, `1`, `2`. -/
abbrev net : SimpleGraph (Fin 6) := edgeGraph 6 [(0, 1), (1, 2), (0, 2), (0, 3), (1, 4), (2, 5)]

lemma net_connected : net.Connected :=
  connected_of_parent 0 ![0, 0, 0, 0, 1, 2] ![0, 1, 1, 1, 2, 2] (by decide)

lemma net_mem_maxEccentricityVertices (v : Fin 6) :
    v ∈ net.maxEccentricityVertices ↔ computable_eccent net v = computable_ediam net := by
  simp only [maxEccentricityVertices, Set.mem_ofPred_eq, eccent_eq_computable _ net_connected,
    ediam_eq_computable _ net_connected, Nat.cast_inj]

open scoped Classical in
/-- WOWII 74 fails for the net: the largest induced tree has `4` vertices, while the periphery
is the three leaves and the bound is `⌈2 * 33 / 15⌉ = 5`. -/
theorem conjecture74 :
    ¬ ∀ (α : Type) [Fintype α] [DecidableEq α] (G : SimpleGraph α) [DecidableRel G.Adj],
      G.Connected →
      let B := Finset.univ.filter fun v => v ∈ G.maxEccentricityVertices
      let PB := (B ×ˢ Finset.univ).filter fun p => 0 < G.dist p.1 p.2
      let avgB := (∑ p ∈ PB, (G.dist p.1 p.2 : ℝ)) / PB.card
      (⌈2 * avgB⌉ : ℤ) ≤ G.largestInducedTreeSize := by
  intro h
  have htree : net.largestInducedTreeSize ≤ 4 :=
    largestInducedTreeSize_le 4 [[0, 1, 2]] (by decide) (by decide)
  have key2 : ∀ S N : ℕ, S = 33 → N = 15 →
      ¬ ((⌈2 * ((S : ℝ) / N)⌉ : ℤ) ≤ net.largestInducedTreeSize) := by
    rintro S N rfl rfl hle
    have hc : (4 : ℤ) < ⌈2 * (((33 : ℕ) : ℝ) / ((15 : ℕ) : ℝ))⌉ :=
      Int.lt_ceil.mpr (by norm_num)
    omega
  have key : ∀ B : Finset (Fin 6), B = {3, 4, 5} →
      ¬ (let PB := (B ×ˢ Finset.univ).filter fun p => 0 < net.dist p.1 p.2
        (⌈2 * ((∑ p ∈ PB, (net.dist p.1 p.2 : ℝ)) / PB.card)⌉ : ℤ) ≤
          net.largestInducedTreeSize) := by
    rintro B rfl hle
    simp only [dist_eq_computable] at hle
    rw [← Nat.cast_sum] at hle
    exact key2 _ _ (by decide) (by decide) hle
  refine key _ ?_ (h (Fin 6) net net_connected)
  ext v
  rw [Finset.mem_filter, net_mem_maxEccentricityVertices]
  revert v
  decide +kernel

end WowiiRefutations.C74
