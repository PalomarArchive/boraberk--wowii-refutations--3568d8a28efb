/-
Copyright 2026 Bora Berk Akdeniz.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import WowiiRefutations.Helpers

/-! Refutation of WOWII 83. -/

@[expose] public section

namespace WowiiRefutations.C83

open SimpleGraph WOWIIRefute

/-- The `4`-cycle `0 1 2 3`. -/
abbrev cycle4 : SimpleGraph (Fin 4) := edgeGraph 4 [(0, 1), (1, 2), (2, 3), (3, 0)]

lemma cycle4_connected : cycle4.Connected :=
  connected_of_parent 0 ![0, 0, 1, 0] ![0, 1, 2, 1] (by decide)

lemma cycle4_mem_center (v : Fin 4) : v ∈ cycle4.center := by
  have h : ∀ v, computable_eccent cycle4 v = computable_radius cycle4 := by decide
  rw [mem_center_iff, eccent_eq_computable _ cycle4_connected,
    radius_eq_computable _ cycle4_connected, h v]

open scoped Classical in
/-- WOWII 83 fails for the `4`-cycle: the largest induced tree has `3` vertices, while the bound
is `1 + (4/3) * 2 = 11/3` at every vertex. -/
theorem conjecture83 :
    ¬ ∀ (α : Type) [Fintype α] [DecidableEq α] (G : SimpleGraph α) [DecidableRel G.Adj],
      G.Connected →
      let C := Finset.univ.filter fun v => v ∈ G.center
      let PC := (C ×ˢ Finset.univ).filter fun p => 0 < G.dist p.1 p.2
      let avgC := (∑ p ∈ PC, (G.dist p.1 p.2 : ℝ)) / PC.card
      ∃ v, 1 + avgC * indepNeighborsCard G v ≤ G.largestInducedTreeSize := by
  intro h
  have htree : cycle4.largestInducedTreeSize ≤ 3 :=
    largestInducedTreeSize_le 3 [[0, 1, 2, 3]] (by decide) (by decide)
  have hlam : ∀ v, 2 ≤ indepNeighborsCard cycle4 v := by
    intro v
    fin_cases v
    · exact le_indepNeighborsCard (G := cycle4) _
        ({1, 3} : Finset (Fin 4)) (by decide) (by decide)
    · exact le_indepNeighborsCard (G := cycle4) _
        ({0, 2} : Finset (Fin 4)) (by decide) (by decide)
    · exact le_indepNeighborsCard (G := cycle4) _
        ({1, 3} : Finset (Fin 4)) (by decide) (by decide)
    · exact le_indepNeighborsCard (G := cycle4) _
        ({0, 2} : Finset (Fin 4)) (by decide) (by decide)
  have key : ∀ S N l : ℕ, S = 16 → N = 12 → 2 ≤ l →
      ¬ (1 + (S : ℝ) / N * l ≤ cycle4.largestInducedTreeSize) := by
    rintro S N l rfl rfl hl hle
    have hl' : (2 : ℝ) ≤ l := by exact_mod_cast hl
    have ht' : (cycle4.largestInducedTreeSize : ℝ) ≤ 3 := by exact_mod_cast htree
    norm_num at hle
    nlinarith
  obtain ⟨v, hv⟩ := h (Fin 4) cycle4 cycle4_connected
  simp only [cycle4_mem_center, Finset.filter_true, dist_eq_computable] at hv
  rw [← Nat.cast_sum] at hv
  exact key _ _ _ (by decide) (by decide) (hlam v) hv

end WowiiRefutations.C83
