/-
Copyright 2026 Bora Berk Akdeniz.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import WowiiRefutations.Helpers

/-! Refutation of WOWII 52. -/

@[expose] public section

namespace WowiiRefutations.C52

open SimpleGraph WOWIIRefute

/-- The `9`-vertex counterexample to WOWII 52. -/
abbrev g52 : SimpleGraph (Fin 9) := edgeGraph 9
    [(0, 2), (0, 4), (0, 6), (0, 7), (0, 8), (1, 3), (1, 5), (1, 7), (1, 8), (2, 4), (2, 6),
    (2, 7), (2, 8), (3, 5), (3, 8), (4, 6), (4, 7), (4, 8), (6, 7), (6, 8), (7, 8)]

lemma g52_connected : g52.Connected :=
  connected_of_parent 0 ![0, 7, 0, 8, 0, 1, 0, 0, 0] ![0, 2, 1, 2, 1, 3, 1, 1, 1] (by decide)

lemma g52_forest : g52.largestInducedForestSize ≤ 4 :=
  largestInducedForestSize_le 4
    [[0, 2, 4], [1, 3, 5], [0, 2, 6], [0, 2, 7], [0, 2, 8], [0, 4, 6], [0, 4, 7], [0, 4, 8],
    [0, 6, 7], [0, 6, 8], [0, 7, 8], [2, 4, 6], [2, 4, 7], [1, 3, 8], [2, 6, 7], [2, 4, 8],
    [2, 6, 8], [1, 7, 8], [4, 6, 7], [4, 6, 8], [2, 7, 8], [4, 7, 8], [6, 7, 8]]
    (by decide) (by decide +kernel)

open scoped Classical in
/-- WOWII 52 fails: the largest induced forest has `4` vertices, while there are `6` distinct
degrees and the maximum degree is `7`, so the bound is `⌈(6 + 1 + 9 mod 7) / 2⌉ = 5`. -/
theorem conjecture52 :
    ¬ ∀ (α : Type) [Fintype α] [DecidableEq α] [Nontrivial α] (G : SimpleGraph α)
      [DecidableRel G.Adj], G.Connected →
      let dd := (Finset.univ.image fun v => G.degree v).card
      (⌈((dd + 1 + Fintype.card α % G.maxDegree : ℕ) : ℝ) / 2⌉ : ℤ) ≤
        G.largestInducedForestSize := by
  intro h
  have key : ∀ m : ℕ, m = 9 →
      ¬ ((⌈(m : ℝ) / 2⌉ : ℤ) ≤ g52.largestInducedForestSize) := by
    rintro m rfl hle
    have hc : ((4 : ℤ) : ℝ) < ((9 : ℕ) : ℝ) / 2 := by norm_num
    have := Int.lt_ceil.mpr hc
    have := g52_forest
    omega
  exact key _ (by decide +kernel) (h (Fin 9) g52 g52_connected)

end WowiiRefutations.C52
