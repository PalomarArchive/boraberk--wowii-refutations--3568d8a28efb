/-
Copyright 2026 Bora Berk Akdeniz.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import WowiiRefutations.Helpers

/-! Refutation of WOWII 49. -/

@[expose] public section

namespace WowiiRefutations.C49

open SimpleGraph WOWIIRefute

/-- `K₇` on `0, …, 6` with the pendant vertex `7` at `0`. -/
abbrev g49 : SimpleGraph (Fin 8) := edgeGraph 8
    [(0, 1), (0, 2), (0, 3), (0, 4), (0, 5), (0, 6), (1, 2), (1, 3), (1, 4), (1, 5), (1, 6),
    (2, 3), (2, 4), (2, 5), (2, 6), (3, 4), (3, 5), (3, 6), (4, 5), (4, 6), (5, 6), (0, 7)]

lemma g49_connected : g49.Connected :=
  connected_of_parent 0 ![0, 0, 0, 0, 0, 0, 0, 0] ![0, 1, 1, 1, 1, 1, 1, 1] (by decide)

lemma g49_forest : g49.largestInducedForestSize ≤ 3 :=
  largestInducedForestSize_le 3
    [[0, 1, 2], [0, 1, 3], [0, 1, 4], [0, 1, 5], [0, 1, 6], [0, 2, 3], [0, 2, 4], [0, 2, 5],
    [0, 2, 6], [0, 3, 4], [0, 3, 5], [0, 3, 6], [0, 4, 5], [0, 4, 6], [0, 5, 6], [1, 2, 3],
    [1, 2, 4], [1, 2, 5], [1, 2, 6], [1, 3, 4], [1, 3, 5], [1, 3, 6], [1, 4, 5], [1, 4, 6],
    [1, 5, 6], [2, 3, 4], [2, 3, 5], [2, 3, 6], [2, 4, 5], [2, 4, 6], [2, 5, 6], [3, 4, 5],
    [3, 4, 6], [3, 5, 6], [4, 5, 6]]
    (by decide) (by decide +kernel)

open scoped Classical in
/-- WOWII 49 fails for `K₇` with a pendant vertex: the largest induced forest has `3` vertices,
while the complement has squared degree sum `42` and the bound is `⌈2 + √42 / 6⌉ = 4`. -/
theorem conjecture49 :
    ¬ ∀ (α : Type) [Fintype α] [DecidableEq α] [Nontrivial α] (G : SimpleGraph α)
      [DecidableRel G.Adj], G.Connected →
      (⌈2 + Gᶜ.degreeL2Norm / 6⌉ : ℤ) ≤ G.largestInducedForestSize := by
  intro h
  have key : ∀ S : ℕ, S = 42 →
      ¬ ((⌈2 + Real.sqrt (S : ℝ) / 6⌉ : ℤ) ≤ g49.largestInducedForestSize) := by
    rintro S rfl hle
    have h6 : (6 : ℝ) < Real.sqrt 42 := by
      rw [Real.lt_sqrt (by norm_num)]; norm_num
    have hc : ((3 : ℤ) : ℝ) < 2 + Real.sqrt ((42 : ℕ) : ℝ) / 6 := by
      push_cast; linarith
    have := Int.lt_ceil.mpr hc
    have := g49_forest
    omega
  have h1 := h (Fin 8) g49 g49_connected
  rw [degreeL2Norm] at h1
  simp only [← Nat.cast_pow, ← Nat.cast_sum] at h1
  exact key _ (by decide +kernel) h1

end WowiiRefutations.C49
