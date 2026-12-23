/-
Copyright 2026 Bora Berk Akdeniz.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import WowiiRefutations.Helpers

/-! Refutation of WOWII 70. -/

@[expose] public section

namespace WowiiRefutations.C70

open SimpleGraph WOWIIRefute

/-- The `11`-vertex counterexample to WOWII 70. -/
abbrev g70 : SimpleGraph (Fin 11) := edgeGraph 11
    [(0, 7), (0, 9), (1, 8), (2, 8), (3, 9), (4, 9), (5, 9), (6, 9), (1, 10), (2, 10), (3, 10),
    (4, 10), (5, 10), (6, 10)]

lemma g70_connected : g70.Connected :=
  connected_of_parent 0 ![0, 10, 10, 9, 9, 9, 9, 0, 1, 0, 3]
    ![0, 4, 4, 2, 2, 2, 2, 1, 5, 1, 3] (by decide)

lemma g70_tree : g70.largestInducedTreeSize ≤ 7 :=
  largestInducedTreeSize_le 7
    [[3, 9, 4, 10], [3, 9, 5, 10], [3, 9, 6, 10], [1, 8, 2, 10], [4, 9, 5, 10], [4, 9, 6, 10], [5,
    9, 6, 10]]
    (by decide) (by decide +kernel)

lemma g70_lam : 6 ≤ indepNeighborsCard g70 10 :=
  le_indepNeighborsCard (G := g70) 10 ({1, 2, 3, 4, 5, 6} : Finset (Fin 11)) (by decide) (by decide)

open scoped Classical in
/-- WOWII 70 fails: the average distance from the center `{3, 4, 5, 6}` is `2`, `λ(10) ≥ 6` and
the largest induced tree has `7` vertices; the bound is `8`. -/
theorem conjecture70 :
    ¬ ∀ (α : Type) [Fintype α] [DecidableEq α] (G : SimpleGraph α) [DecidableRel G.Adj],
      G.Connected →
      let C := Finset.univ.filter fun v => v ∈ G.center
      let PC := (C ×ˢ Finset.univ).filter fun p => 0 < G.dist p.1 p.2
      let avgC := (∑ p ∈ PC, (G.dist p.1 p.2 : ℝ)) / PC.card
      ∀ v, ⌊avgC⌋ + indepNeighborsCard G v ≤ (G.largestInducedTreeSize : ℤ) := by
  intro h
  have key2 : ∀ S N : ℕ, S = 80 → N = 40 →
      ¬ (⌊(S : ℝ) / N⌋ + indepNeighborsCard g70 10 ≤ (g70.largestInducedTreeSize : ℤ)) := by
    rintro S N rfl rfl hle
    have h2 : (2 : ℤ) ≤ ⌊((80 : ℕ) : ℝ) / (40 : ℕ)⌋ := Int.le_floor.mpr (by norm_num)
    have := g70_tree
    have := g70_lam
    omega
  have key : ∀ C : Finset (Fin 11), C = {3, 4, 5, 6} →
      ¬ (let PC := (C ×ˢ Finset.univ).filter fun p => 0 < g70.dist p.1 p.2
        let avgC := (∑ p ∈ PC, (g70.dist p.1 p.2 : ℝ)) / PC.card
        ∀ v, ⌊avgC⌋ + indepNeighborsCard g70 v ≤ (g70.largestInducedTreeSize : ℤ)) := by
    rintro C rfl hle
    have hle := hle 10
    simp only [dist_eq_computable] at hle
    rw [← Nat.cast_sum] at hle
    exact key2 _ _ (by decide +kernel) (by decide +kernel) hle
  refine key _ ?_ (h (Fin 11) g70 g70_connected)
  ext v
  rw [Finset.mem_filter, mem_center_iff_computable g70_connected]
  revert v
  decide +kernel

end WowiiRefutations.C70
