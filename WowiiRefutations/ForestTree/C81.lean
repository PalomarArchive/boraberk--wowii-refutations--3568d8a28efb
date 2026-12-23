/-
Copyright 2026 Bora Berk Akdeniz.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import WowiiRefutations.Helpers

/-! Refutation of WOWII 81. -/

@[expose] public section

namespace WowiiRefutations.C81

open SimpleGraph WOWIIRefute

open scoped Classical in
/-- WOWII 81 fails for `K₂`: the largest induced tree has `2` vertices, the bound is `3`. -/
theorem conjecture81 :
    ¬ ∀ (α : Type) [Fintype α] [DecidableEq α] [Nontrivial α] (G : SimpleGraph α)
      [DecidableRel G.Adj], G.Connected →
      let A := Finset.univ.filter fun v => G.degree v = G.minDegree
      let NA := Finset.univ.filter fun v => ∃ u ∈ A, G.Adj u v
      (⌈Real.sqrt (2 * (1 + Real.sqrt NA.card))⌉ : ℤ) ≤ G.largestInducedTreeSize := by
  intro h
  have htree : (⊤ : SimpleGraph (Fin 2)).largestInducedTreeSize ≤ 2 :=
    (largestInducedTreeSize_le_card _).trans (by simp)
  have key : ∀ n : ℕ, n = 2 → ¬ ((⌈Real.sqrt (2 * (1 + Real.sqrt n))⌉ : ℤ) ≤
      (⊤ : SimpleGraph (Fin 2)).largestInducedTreeSize) := by
    rintro n rfl hle
    have h2 : (1 : ℝ) < Real.sqrt 2 := by
      rw [Real.lt_sqrt (by norm_num)]; norm_num
    have hsq : ((2 : ℤ) : ℝ) < Real.sqrt (2 * (1 + Real.sqrt 2)) := by
      rw [Real.lt_sqrt (by norm_num)]; push_cast; nlinarith
    have hc := Int.lt_ceil.mpr hsq
    push_cast at hle
    omega
  exact key _ (by decide) (h (Fin 2) (⊤ : SimpleGraph (Fin 2)) connected_top)

end WowiiRefutations.C81
