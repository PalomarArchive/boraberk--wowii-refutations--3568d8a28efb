/-
Copyright 2026 Bora Berk Akdeniz.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import WowiiRefutations.Helpers

/-! Refutation of WOWII 303. -/

@[expose] public section

namespace WowiiRefutations.C303

open SimpleGraph WOWIIRefute

/-- The `21`-vertex counterexample to WOWII 303. -/
abbrev g303 : SimpleGraph (Fin 21) := edgeGraph 21
    [(0, 1), (0, 2), (0, 3), (0, 4), (1, 2), (1, 3), (1, 4), (2, 3), (2, 4), (3, 4), (0, 5), (5,
    6), (1, 6), (0, 7), (1, 8), (2, 9), (3, 10), (4, 11), (5, 12), (6, 13), (7, 14), (8, 15), (9,
    16), (10, 17), (11, 18), (12, 19), (13, 20)]

lemma g303_connected : g303.Connected :=
  connected_of_parent 0
    ![0, 0, 0, 0, 0, 0, 1, 0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13]
    ![0, 1, 1, 1, 1, 1, 2, 1, 2, 2, 2, 2, 2, 3, 2, 3, 3, 3, 3, 3, 4] (by decide +kernel)

lemma g303_gt : 14 ≤ g303.totalDominationNumber :=
  le_trans (by decide) (le_totalDominationNumber (G := g303)
    (Finset.univ.filter fun v => 7 ≤ v.val) (Finset.univ.filter fun v => v.val < 14)
    (by decide +kernel) (by decide +kernel))

/-- For each vertex `v` listed, a proper `4`-colouring of the graph without the closed neighbourhood of `v`. -/
def g303_col : ℕ → Fin 21 → Fin 4
    | 0 => ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 1, 1, 1, 1, 1, 0]
    | 1 => ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 1, 0, 1, 1, 1, 0, 1]
    | 2 => ![0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 1, 0, 1, 1, 0, 1, 1, 0, 1]
    | 3 => ![0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 1, 0, 1, 1, 1, 0, 1, 0, 1]
    | 4 => ![0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 1, 0, 1, 1, 1, 1, 0, 0, 1]
    | 5 => ![0, 0, 1, 2, 3, 0, 0, 0, 1, 0, 0, 0, 0, 0, 1, 0, 1, 1, 1, 0, 1]
    | 6 => ![0, 0, 1, 2, 3, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 1, 1, 1, 1, 1, 0]
    | 7 => ![0, 0, 1, 2, 3, 0, 1, 0, 1, 0, 0, 0, 1, 0, 0, 0, 1, 1, 1, 0, 1]
    | 8 => ![0, 0, 1, 2, 3, 1, 0, 1, 0, 0, 0, 0, 0, 1, 0, 0, 1, 1, 1, 1, 0]
    | 9 => ![0, 1, 0, 2, 3, 1, 0, 1, 0, 0, 0, 0, 0, 1, 0, 1, 0, 1, 1, 1, 0]
    | 10 => ![0, 1, 2, 0, 3, 1, 0, 1, 0, 0, 0, 0, 0, 1, 0, 1, 1, 0, 1, 1, 0]
    | 11 => ![0, 1, 2, 3, 0, 1, 0, 1, 0, 0, 0, 0, 0, 1, 0, 1, 1, 1, 0, 1, 0]
    | _ => fun _ => 0

lemma g303_low (v : Fin 21) (hv : v ∈ ({0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11} : Finset (Fin 21))) :
    indepNeighborsCard g303ᶜ v ≤ 4 := by
  refine indepNeighborsCard_le_of_cover v 4 (g303_col v.val) ?_
  revert v
  decide +kernel

lemma g303_high : 5 ≤ indepNeighborsCard g303ᶜ 14 :=
  le_indepNeighborsCard (G := g303ᶜ) 14 ({0, 1, 2, 3, 4} : Finset (Fin 21)) (by decide +kernel)
    (by decide +kernel)

lemma g303_max (M : Finset (Fin 21)) (hMv : ∀ v ∈ M, ∀ w, indepNeighborsCard g303ᶜ w ≤
    indepNeighborsCard g303ᶜ v) : M.card ≤ 9 := by
  refine le_trans (Finset.card_le_card (t := Finset.univ.filter fun v => 12 ≤ v.val) ?_)
    (by decide +kernel)
  intro v hv
  have hv' := hMv v hv 14
  refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
  by_contra hn
  have hall : ∀ v : Fin 21, ¬ 12 ≤ v.val →
      v ∈ ({0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11} : Finset (Fin 21)) := by decide +kernel
  have := g303_low v (hall v hn)
  have := g303_high
  omega

lemma g303_center (v : Fin 21) :
    v ∈ g303.center ↔ v ∈ ({0, 1, 2, 3, 4, 5, 6} : Finset (Fin 21)) := by
  rw [mem_center_iff_computable g303_connected]
  revert v
  decide +kernel

lemma g303_sum : ∑ v ∈ ({0, 1, 2, 3, 4, 5, 6} : Finset (Fin 21)), g303.degree v = 33 := by
  decide +kernel

lemma g303_key (C : Finset (Fin 21)) (hC : C = {0, 1, 2, 3, 4, 5, 6}) (m : ℕ) (hm : m ≤ 9) :
    ¬ ((g303.totalDominationNumber : ℝ) ≤ (∑ v ∈ C, (g303.degree v : ℝ)) / C.card + m) := by
  subst hC
  intro hle
  rw [← Nat.cast_sum, g303_sum,
    show ({0, 1, 2, 3, 4, 5, 6} : Finset (Fin 21)).card = 7 by decide] at hle
  have hm' : (m : ℝ) ≤ 9 := by exact_mod_cast hm
  have h14 : (14 : ℝ) ≤ g303.totalDominationNumber := by exact_mod_cast g303_gt
  norm_num at hle
  linarith

open scoped Classical in
/-- WOWII 303 fails: the total domination number is at least `14`, the center has `7` vertices
with degree sum `33`, and at most the `9` vertices from `12` on attain the largest local
independence number of the complement, so the bound is at most `96/7`. -/
theorem conjecture303 :
    ¬ ∀ (α : Type) [Fintype α] [DecidableEq α] (G : SimpleGraph α) [DecidableRel G.Adj],
      G.Connected → 2 < Fintype.card α →
      let C := Finset.univ.filter fun v => v ∈ G.center
      let M := Finset.univ.filter fun v =>
        ∀ w, indepNeighborsCard Gᶜ w ≤ indepNeighborsCard Gᶜ v
      (G.totalDominationNumber : ℝ) ≤ (∑ v ∈ C, (G.degree v : ℝ)) / C.card + M.card := by
  intro h
  have h1 := h (Fin 21) g303 g303_connected (by decide)
  dsimp only at h1
  refine g303_key _ ?_ _ ?_ h1
  · ext v
    exact ((@Finset.mem_filter _ _ (_) _ _).trans (and_iff_right (Finset.mem_univ v))).trans
      (g303_center v)
  · exact g303_max _ fun v hv => ((@Finset.mem_filter _ _ (_) _ _).mp hv).2

end WowiiRefutations.C303
