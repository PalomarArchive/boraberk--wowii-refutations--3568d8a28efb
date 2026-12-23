/-
Copyright 2026 Bora Berk Akdeniz.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import WowiiRefutations.Helpers

/-! Refutation of WOWII 289. -/

@[expose] public section

namespace WowiiRefutations.C289

open SimpleGraph WOWIIRefute

/-- The `20`-vertex counterexample to WOWII 289. -/
abbrev g289 : SimpleGraph (Fin 20) := edgeGraph 20
    [(0, 1), (1, 2), (2, 3), (3, 4), (4, 0), (5, 6), (6, 7), (7, 8), (8, 9), (9, 5), (10, 11),
    (11, 12), (12, 13), (13, 14), (14, 10), (15, 16), (16, 17), (17, 18), (18, 19), (19, 15), (3,
    7), (8, 12), (13, 17)]

lemma g289_connected : g289.Connected :=
  connected_of_parent 0
    ![0, 0, 1, 4, 0, 6, 7, 3, 7, 8, 11, 12, 8, 12, 13, 16, 17, 13, 17, 18]
    ![0, 1, 2, 2, 1, 5, 4, 3, 4, 5, 7, 6, 5, 6, 7, 9, 8, 7, 8, 9] (by decide +kernel)

lemma g289_gt : 10 ≤ g289.totalDominationNumber := by
  have h := sum_le_mul_totalDominationNumber (G := g289)
    ![3, 3, 2, 2, 2, 4, 2, 1, 1, 3, 4, 3, 1, 1, 2, 3, 2, 2, 2, 3] 5 Finset.univ
    (by decide +kernel) (by decide +kernel)
  rw [show ∑ v, (![3, 3, 2, 2, 2, 4, 2, 1, 1, 3, 4, 3, 1, 1, 2, 3, 2, 2, 2, 3] : Fin 20 → ℕ) v = 46
    by decide +kernel] at h
  omega

/-- The four `5`-cycles. -/
def L289 : List (List (Fin 20)) :=
  [[0, 1, 2, 3, 4], [5, 6, 7, 8, 9], [10, 11, 12, 13, 14], [15, 16, 17, 18, 19]]

/-- Any three deleted vertices miss one of the cycles. -/
lemma g289_triples : ∀ a b c : Fin 20, ∃ l ∈ L289, ∀ x ∈ l, x ≠ a ∧ x ≠ b ∧ x ≠ c := by
  decide +kernel

lemma g289_cycles : IsOddCycleList g289 L289 := by decide +kernel

lemma g289_bip : g289.largestInducedBipartiteSubgraphSize ≤ 16 := by
  refine largestInducedBipartiteSubgraphSize_le 16 L289 g289_cycles fun s hs => ?_
  have hs' := (Finset.mem_powersetCard.mp hs).2
  obtain ⟨a, b, c, -, -, -, habc⟩ := Finset.card_eq_three.mp
    (show sᶜ.card = 3 by rw [Finset.card_compl, hs', Fintype.card_fin])
  obtain ⟨l, hl, h⟩ := g289_triples a b c
  refine ⟨l, hl, fun x hx => ?_⟩
  by_contra hn
  have hx' : x ∈ ({a, b, c} : Finset (Fin 20)) := habc ▸ Finset.mem_compl.mpr hn
  simp only [Finset.mem_insert, Finset.mem_singleton] at hx'
  rcases hx' with hx' | hx' | hx'
  · exact (h x hx).1 hx'
  · exact (h x hx).2.1 hx'
  · exact (h x hx).2.2 hx'

/-- A Hamiltonian path. -/
def p289 : g289.Walk 2 18 :=
  .cons (show g289.Adj 2 1 by decide +kernel) <|
  .cons (show g289.Adj 1 0 by decide +kernel) <|
  .cons (show g289.Adj 0 4 by decide +kernel) <|
  .cons (show g289.Adj 4 3 by decide +kernel) <|
  .cons (show g289.Adj 3 7 by decide +kernel) <|
  .cons (show g289.Adj 7 6 by decide +kernel) <|
  .cons (show g289.Adj 6 5 by decide +kernel) <|
  .cons (show g289.Adj 5 9 by decide +kernel) <|
  .cons (show g289.Adj 9 8 by decide +kernel) <|
  .cons (show g289.Adj 8 12 by decide +kernel) <|
  .cons (show g289.Adj 12 11 by decide +kernel) <|
  .cons (show g289.Adj 11 10 by decide +kernel) <|
  .cons (show g289.Adj 10 14 by decide +kernel) <|
  .cons (show g289.Adj 14 13 by decide +kernel) <|
  .cons (show g289.Adj 13 17 by decide +kernel) <|
  .cons (show g289.Adj 17 16 by decide +kernel) <|
  .cons (show g289.Adj 16 15 by decide +kernel) <|
  .cons (show g289.Adj 15 19 by decide +kernel) <|
  .cons (show g289.Adj 19 18 by decide +kernel) <|
  .nil

lemma g289_path : g289.pathCoverNumber ≤ 1 := by
  have hs : p289.support = [2, 1, 0, 4, 3, 7, 6, 5, 9, 8, 12, 11, 10, 14, 13, 17, 16, 15, 19, 18] := rfl
  refine Nat.sInf_le ⟨{Finset.univ}, by simp, ?_, by simp, ?_⟩
  · intro s1 h1 s2 h2 hne
    exact absurd ((Finset.mem_singleton.mp h1).trans (Finset.mem_singleton.mp h2).symm) hne
  · intro s hs'
    refine ⟨_, _, p289, ?_, ?_⟩
    · rw [Walk.isPath_def, hs]
      decide +kernel
    · rw [Finset.mem_singleton.mp hs', hs]
      decide +kernel

/-- WOWII 289 fails: there is a Hamiltonian path, the largest induced bipartite subgraph has at
most `16` vertices, and a fractional open packing of weight `46/5` gives total domination number
at least `10`; the bound is `9`. -/
theorem conjecture289 :
    ¬ ∀ (α : Type) [Fintype α] [DecidableEq α] (G : SimpleGraph α) [DecidableRel G.Adj],
      G.Connected → 2 < Fintype.card α →
      (G.totalDominationNumber : ℤ) ≤ G.pathCoverNumber + ⌈G.b / 2⌉ := by
  intro h
  have h1 := h (Fin 20) g289 g289_connected (by decide)
  have hb : ⌈g289.b / 2⌉ ≤ 8 := by
    rw [Int.ceil_le, SimpleGraph.b]
    have : (g289.largestInducedBipartiteSubgraphSize : ℝ) ≤ 16 := by exact_mod_cast g289_bip
    push_cast
    linarith
  have key : ∀ t p : ℕ, 10 ≤ t → p ≤ 1 → ¬ ((t : ℤ) ≤ p + ⌈g289.b / 2⌉) := by
    intro t p ht hp hle
    omega
  exact key _ _ g289_gt g289_path h1

end WowiiRefutations.C289
