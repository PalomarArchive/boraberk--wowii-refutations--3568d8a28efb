/-
Copyright 2026 Bora Berk Akdeniz.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import WowiiRefutations.Helpers

/-! Refutation of WOWII 69. -/

@[expose] public section

namespace WowiiRefutations.C69

open SimpleGraph WOWIIRefute

/-- The triangle `0 1 2` with the leaves `3`, `4`, `5`, and the vertices `6`, `7` adjacent
to `0`, `1`, `2` and to `8`. -/
abbrev g69 : SimpleGraph (Fin 9) := edgeGraph 9
    [(0, 1), (1, 2), (0, 2), (0, 3), (1, 4), (2, 5), (0, 6), (1, 6), (2, 6), (0, 7), (1, 7),
    (2, 7), (6, 8), (7, 8)]

lemma g69_connected : g69.Connected :=
  connected_of_parent 0 ![0, 0, 0, 0, 1, 2, 0, 0, 6] ![0, 1, 1, 1, 2, 2, 1, 1, 2] (by decide)

lemma g69_tree : g69.largestInducedTreeSize ≤ 4 :=
  largestInducedTreeSize_le 4
    [[0, 1, 2], [0, 1, 6], [0, 1, 7], [0, 2, 6], [0, 2, 7], [0, 6, 8, 7], [1, 2, 6], [1, 2, 7],
    [1, 6, 8, 7], [2, 6, 8, 7]]
    (by decide) (by decide +kernel)

open scoped Classical in
/-- WOWII 69 fails: the largest induced tree has `4` vertices, while `{3, 6, 7}` is an
independent set of neighbours of `0` and the domination number is `4`, so the bound is at least
`3 + 2 = 5`. -/
theorem conjecture69 :
    ¬ ∀ (α : Type) [Fintype α] [DecidableEq α] (G : SimpleGraph α) [DecidableRel G.Adj],
      G.Connected →
      Finset.univ.sup (fun v => indepNeighborsCard G v) + Nat.sqrt G.dominationNumber ≤
        G.largestInducedTreeSize := by
  intro h
  have key : ∀ a b : ℕ, 3 ≤ a → b = 4 →
      ¬ (a + Nat.sqrt b ≤ g69.largestInducedTreeSize) := by
    rintro a b ha rfl hle
    have h2 : Nat.sqrt 4 = 2 := Nat.sqrt_eq 2
    have := g69_tree
    omega
  have hlam : 3 ≤ Finset.univ.sup (fun v => indepNeighborsCard g69 v) :=
    le_trans (le_indepNeighborsCard (G := g69) 0 ({3, 6, 7} : Finset (Fin 9)) (by decide)
      (by decide)) (Finset.le_sup (f := fun v => indepNeighborsCard g69 v) (Finset.mem_univ 0))
  have hdom : g69.dominationNumber = 4 := by
    rw [dom_num_eq_computable]
    decide +kernel
  exact key _ _ hlam hdom (h (Fin 9) g69 g69_connected)

end WowiiRefutations.C69
