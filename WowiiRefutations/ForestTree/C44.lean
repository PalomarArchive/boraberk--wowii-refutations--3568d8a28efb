/-
Copyright 2026 Bora Berk Akdeniz.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import WowiiRefutations.Helpers

/-! Refutation of WOWII 44. -/

@[expose] public section

namespace WowiiRefutations.C44

open SimpleGraph WOWIIRefute

/-- The `11`-vertex counterexample to WOWII 44. -/
abbrev g44 : SimpleGraph (Fin 11) := edgeGraph 11
    [(0, 7), (0, 9), (1, 7), (1, 9), (2, 7), (2, 10), (3, 8), (3, 10), (4, 8), (4, 10), (5, 8),
    (6, 9)]

lemma g44_connected : g44.Connected :=
  connected_of_parent 0 ![0, 7, 7, 10, 10, 8, 9, 0, 3, 0, 2]
    ![0, 2, 2, 4, 4, 6, 2, 1, 5, 1, 3] (by decide)

lemma g44_forest : g44.largestInducedForestSize ≤ 9 :=
  largestInducedForestSize_le_of_deleted 9 1 (by decide)
    [[0, 7, 1, 9], [3, 8, 4, 10]]
    (by decide) (by decide +kernel)

lemma g44_indep : 7 ≤ g44.indepNum :=
  le_indepNum_of (G := g44) {0, 1, 2, 3, 4, 5, 6} (by decide)

open scoped Classical in
/-- WOWII 44 fails: the independence number is at least `7`, the average eccentricity is `68/11`
and the largest induced forest has `9` vertices; the bound is `10`. -/
theorem conjecture44 :
    ¬ ∀ (α : Type) [Fintype α] [DecidableEq α] (G : SimpleGraph α) [DecidableRel G.Adj],
      G.Connected →
      let avgecc := (∑ v, ((G.eccent v).toNat : ℝ)) / Fintype.card α
      (G.indepNum : ℤ) + ⌊avgecc / 2⌋ ≤ G.largestInducedForestSize := by
  intro h
  have key : ∀ a S : ℕ, 7 ≤ a → S = 68 →
      ¬ ((a : ℤ) + ⌊(S : ℝ) / (11 : ℕ) / 2⌋ ≤ g44.largestInducedForestSize) := by
    rintro a S ha rfl hle
    have h3 : (3 : ℤ) ≤ ⌊((68 : ℕ) : ℝ) / (11 : ℕ) / 2⌋ := Int.le_floor.mpr (by norm_num)
    have := g44_forest
    omega
  have h1 := h (Fin 11) g44 g44_connected
  simp only [eccent_eq_computable _ g44_connected, ENat.toNat_natCast, Fintype.card_fin] at h1
  rw [← Nat.cast_sum] at h1
  exact key _ _ g44_indep (by decide +kernel) h1

end WowiiRefutations.C44
