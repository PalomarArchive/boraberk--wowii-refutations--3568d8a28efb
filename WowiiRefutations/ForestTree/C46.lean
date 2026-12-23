/-
Copyright 2026 Bora Berk Akdeniz.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import WowiiRefutations.Helpers

/-! Refutation of WOWII 46. -/

@[expose] public section

namespace WowiiRefutations.C46

open SimpleGraph WOWIIRefute

/-- The `13`-vertex counterexample to WOWII 46. -/
abbrev g46 : SimpleGraph (Fin 13) := edgeGraph 13
    [(0, 1), (0, 2), (0, 3), (0, 4), (0, 5), (0, 6), (1, 2), (1, 3), (1, 4), (1, 5), (1, 6), (2,
    3), (2, 4), (2, 5), (2, 6), (3, 4), (3, 5), (3, 6), (4, 5), (4, 6), (5, 6), (0, 7), (7, 8),
    (8, 9), (9, 10), (10, 11), (11, 12)]

lemma g46_connected : g46.Connected :=
  connected_of_parent 0 ![0, 0, 0, 0, 0, 0, 0, 0, 7, 8, 9, 10, 11]
    ![0, 1, 1, 1, 1, 1, 1, 1, 2, 3, 4, 5, 6] (by decide)

lemma g46_forest : g46.largestInducedForestSize ≤ 8 :=
  (largestInducedForestSize_le_of_clique (G := g46) {0, 1, 2, 3, 4, 5, 6} (by decide)).trans
    (by decide)

lemma g46_path : 8 ≤ g46.path :=
  length_le_path_of_isInducedPath g46 [1, 0, 7, 8, 9, 10, 11, 12] ⟨by decide, by decide⟩

open scoped Classical in
/-- WOWII 46 fails: the maximum degree is `7`, `13 % 7 = 6`, there is an induced path on `8`
vertices and the largest induced forest has `8`; the bound is `9`. -/
theorem conjecture46 :
    ¬ ∀ (α : Type) [Fintype α] [DecidableEq α] [Nontrivial α]
      (G : SimpleGraph α) [DecidableRel G.Adj],
      G.Connected →
      ⌊(G.path : ℝ) - 1 + ((Fintype.card α % G.maxDegree : ℕ) : ℝ) / 3⌋ ≤
        (G.largestInducedForestSize : ℤ) := by
  intro h
  have key : ∀ p D : ℕ, 8 ≤ p → D = 7 →
      ¬ (⌊(p : ℝ) - 1 + ((13 % D : ℕ) : ℝ) / 3⌋ ≤ (g46.largestInducedForestSize : ℤ)) := by
    rintro p D hp rfl hle
    have hp' : (8 : ℝ) ≤ p := by exact_mod_cast hp
    have h9 : (9 : ℤ) ≤ ⌊(p : ℝ) - 1 + ((13 % 7 : ℕ) : ℝ) / 3⌋ :=
      Int.le_floor.mpr (by norm_num; linarith)
    have := g46_forest
    omega
  have h1 := h (Fin 13) g46 g46_connected
  simp only [Fintype.card_fin] at h1
  exact key _ _ g46_path (by decide +kernel) h1

end WowiiRefutations.C46
