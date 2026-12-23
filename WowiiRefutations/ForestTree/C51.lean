/-
Copyright 2026 Bora Berk Akdeniz.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import WowiiRefutations.Helpers

/-! Refutation of WOWII 51. -/

@[expose] public section

namespace WowiiRefutations.C51

open SimpleGraph WOWIIRefute

/-- The `9`-vertex counterexample to WOWII 51. -/
abbrev g51 : SimpleGraph (Fin 9) := edgeGraph 9
    [(0, 3), (0, 5), (0, 7), (0, 8), (1, 4), (1, 6), (1, 8), (2, 7), (3, 5), (3, 7), (3, 8),
    (4, 6), (4, 8), (5, 7), (5, 8), (7, 8)]

lemma g51_connected : g51.Connected :=
  connected_of_parent 0 ![0, 8, 7, 0, 8, 0, 1, 0, 0] ![0, 2, 2, 1, 2, 1, 3, 1, 1] (by decide)

lemma g51_forest : g51.largestInducedForestSize ≤ 5 :=
  largestInducedForestSize_le 5
    [[0, 3, 5], [1, 4, 6], [0, 3, 7], [0, 3, 8], [0, 5, 7], [0, 5, 8], [0, 7, 8], [3, 5, 7],
    [1, 4, 8], [3, 5, 8], [3, 7, 8], [5, 7, 8]]
    (by decide) (by decide +kernel)

open scoped Classical in
/-- WOWII 51 fails: the largest induced forest has `5` vertices, while the diameter is `4` and
there are `6` distinct degrees, so the bound is `4 + 2 = 6`. -/
theorem conjecture51 :
    ¬ ∀ (α : Type) [Fintype α] [DecidableEq α] (G : SimpleGraph α) [DecidableRel G.Adj],
      G.Connected →
      G.diam + (Finset.univ.image fun v => G.degree v).card / 3 ≤
        G.largestInducedForestSize := by
  intro h
  have key : ∀ D d : ℕ, D = 4 → d = 6 →
      ¬ (D + d / 3 ≤ g51.largestInducedForestSize) := by
    rintro D d rfl rfl hle
    have := g51_forest
    omega
  have hD : g51.diam = 4 := by
    rw [SimpleGraph.diam, ediam_eq_computable _ g51_connected, ENat.toNat_natCast]
    decide +kernel
  exact key _ _ hD (by decide +kernel) (h (Fin 9) g51 g51_connected)

end WowiiRefutations.C51
