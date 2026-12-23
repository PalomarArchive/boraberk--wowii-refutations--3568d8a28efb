/-
Copyright 2026 Bora Berk Akdeniz.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import WowiiRefutations.Helpers

/-! Refutation of WOWII 300. -/

@[expose] public section

namespace WowiiRefutations.C300

open SimpleGraph WOWIIRefute

/-- The `15`-vertex counterexample to WOWII 300. -/
abbrev g300 : SimpleGraph (Fin 15) := edgeGraph 15
    [(0, 1), (0, 2), (0, 3), (1, 2), (1, 3), (2, 3), (0, 4), (0, 5), (1, 6), (2, 7), (3, 8), (4,
    9), (5, 10), (6, 11), (7, 12), (8, 13), (9, 14)]

lemma g300_connected : g300.Connected :=
  connected_of_parent 0
    ![0, 0, 0, 0, 0, 0, 1, 2, 3, 4, 5, 6, 7, 8, 9]
    ![0, 1, 1, 1, 1, 1, 2, 2, 2, 2, 2, 3, 3, 3, 3] (by decide +kernel)

lemma g300_gt : 10 ≤ g300.totalDominationNumber :=
  le_trans (by decide) (le_totalDominationNumber (G := g300)
    (Finset.univ.filter fun v => 5 ≤ v.val) (Finset.univ.filter fun v => v.val < 10)
    (by decide +kernel) (by decide +kernel))

/-- For each vertex `v` listed, a proper `2`-colouring of the graph without the closed neighbourhood of `v`. -/
def g300_col : ℕ → Fin 15 → Fin 2
    | 0 => ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 1, 1]
    | _ => fun _ => 0

lemma g300_low (v : Fin 15) (hv : v ∈ ({0} : Finset (Fin 15))) :
    indepNeighborsCard g300ᶜ v ≤ 2 := by
  refine indepNeighborsCard_le_of_cover v 2 (g300_col v.val) ?_
  revert v
  decide +kernel

lemma g300_high (v : Fin 15) (hv : 4 ≤ v.val) : 3 ≤ indepNeighborsCard g300ᶜ v := by
  have key : ∀ v : Fin 15, 4 ≤ v.val → ∃ t ∈ [({1, 2, 3} : Finset (Fin 15)), {0, 2, 3},
      {0, 1, 3}, {0, 1, 2}],
      t.card = 3 ∧ (∀ x ∈ t, g300ᶜ.Adj v x) ∧ ∀ x ∈ t, ∀ y ∈ t, ¬ g300ᶜ.Adj x y := by
    decide +kernel
  obtain ⟨t, -, h3, h1, h2⟩ := key v hv
  exact h3 ▸ le_indepNeighborsCard (G := g300ᶜ) v t h1 h2

/-- WOWII 300 fails: the total domination number is at least `10`, and at most the four clique
vertices attain the smallest local independence number `2` of the complement, so the bound is at
most `19/2`. -/
theorem conjecture300 :
    ¬ ∀ (α : Type) [Fintype α] [DecidableEq α] (G : SimpleGraph α) [DecidableRel G.Adj],
      G.Connected → 2 < Fintype.card α →
      let M := Finset.univ.filter fun v =>
        ∀ w, indepNeighborsCard Gᶜ v ≤ indepNeighborsCard Gᶜ w
      (G.totalDominationNumber : ℝ) ≤ (Fintype.card α + M.card) / 2 := by
  intro h
  have h1 := h (Fin 15) g300 g300_connected (by decide)
  have hM : ∀ M : Finset (Fin 15), (∀ v ∈ M, ∀ w, indepNeighborsCard g300ᶜ v ≤
      indepNeighborsCard g300ᶜ w) → M.card ≤ 4 := by
    intro M hMv
    refine le_trans (Finset.card_le_card (t := {0, 1, 2, 3}) ?_) (by decide)
    intro v hv
    have hv' := hMv v hv 0
    have h0 := g300_low 0 (by decide)
    have hlt : v.val < 4 := by
      by_contra hn
      have := g300_high v (by omega)
      omega
    have hall : ∀ v : Fin 15, v.val < 4 → v ∈ ({0, 1, 2, 3} : Finset (Fin 15)) := by decide
    exact hall v hlt
  have key : ∀ m : ℕ, m ≤ 4 →
      ¬ ((g300.totalDominationNumber : ℝ) ≤ (((15 : ℕ) : ℝ) + m) / 2) := by
    intro m hm hle
    have hm' : (m : ℝ) ≤ 4 := by exact_mod_cast hm
    have h10 : (10 : ℝ) ≤ g300.totalDominationNumber := by exact_mod_cast g300_gt
    push_cast at hle
    linarith
  simp only [Fintype.card_fin] at h1
  refine key _ ?_ h1
  exact hM _ fun v hv => ((@Finset.mem_filter _ _ (_) _ _).mp hv).2

end WowiiRefutations.C300
