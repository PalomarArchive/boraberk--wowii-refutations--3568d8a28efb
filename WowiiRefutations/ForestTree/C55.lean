/-
Copyright 2026 Bora Berk Akdeniz.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import WowiiRefutations.Helpers

/-! Refutation of WOWII 55. -/

@[expose] public section

namespace WowiiRefutations.C55

open SimpleGraph WOWIIRefute

/-- The `7`-vertex counterexample to WOWII 55. -/
abbrev g55 : SimpleGraph (Fin 7) := edgeGraph 7
    [(0, 3), (0, 4), (0, 5), (0, 6), (1, 3), (1, 5), (1, 6), (2, 4), (2, 5), (2, 6), (3, 4),
    (3, 6)]

lemma g55_connected : g55.Connected :=
  connected_of_parent 0 ![0, 3, 4, 0, 0, 0, 0] ![0, 2, 2, 1, 1, 1, 1] (by decide)

lemma g55_forest : g55.largestInducedForestSize ≤ 4 :=
  largestInducedForestSize_le 4
    [[0, 3, 4], [0, 3, 1, 5], [0, 3, 6], [0, 4, 2, 5], [0, 4, 2, 6], [0, 5, 1, 6],
    [1, 3, 4, 2, 5], [1, 3, 6], [1, 5, 2, 6], [2, 4, 3, 6]]
    (by decide) (by decide +kernel)

lemma g55_distEven (v : Fin 7) : 3 ≤ distEven g55 v := by
  simp only [distEven, dist_eq_computable]
  revert v
  decide +kernel

open scoped Classical in
/-- WOWII 55 fails: the largest induced forest has `4` vertices, while every vertex has at least
`3` vertices at even distance and all `7` vertices are adjacent to a vertex of minimum degree,
so the bound is at least `⌈3 - 1 + 7/3⌉ = 5` at every vertex. -/
theorem conjecture55 :
    ¬ ∀ (α : Type) [Fintype α] [DecidableEq α] (G : SimpleGraph α) [DecidableRel G.Adj],
      G.Connected →
      let A := Finset.univ.filter fun v => G.degree v = G.minDegree
      let NA := Finset.univ.filter fun v => ∃ u ∈ A, G.Adj u v
      ∃ v, (⌈(distEven G v : ℝ) - 1 + NA.card / 3⌉ : ℤ) ≤
        G.largestInducedForestSize := by
  intro h
  have key : ∀ e N : ℕ, 3 ≤ e → N = 7 →
      ¬ ((⌈(e : ℝ) - 1 + (N : ℝ) / 3⌉ : ℤ) ≤ g55.largestInducedForestSize) := by
    rintro e N he rfl hle
    have he' : (3 : ℝ) ≤ e := by exact_mod_cast he
    have hc : ((4 : ℤ) : ℝ) < (e : ℝ) - 1 + ((7 : ℕ) : ℝ) / 3 := by
      push_cast; linarith
    have := Int.lt_ceil.mpr hc
    have := g55_forest
    omega
  obtain ⟨v, hv⟩ := h (Fin 7) g55 g55_connected
  exact key _ _ (g55_distEven v) (by decide +kernel) hv

end WowiiRefutations.C55
