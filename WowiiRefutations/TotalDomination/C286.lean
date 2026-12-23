/-
Copyright 2026 Bora Berk Akdeniz.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import WowiiRefutations.Helpers

/-! Refutation of WOWII 286. -/

@[expose] public section

namespace WowiiRefutations.C286

open SimpleGraph WOWIIRefute

/-- The `15`-vertex counterexample to WOWII 286. -/
abbrev g286 : SimpleGraph (Fin 15) := edgeGraph 15
    [(0, 1), (0, 2), (0, 3), (1, 2), (1, 3), (0, 4), (0, 5), (1, 6), (2, 7), (3, 8), (4, 9), (5,
    10), (6, 11), (7, 12), (8, 13), (9, 14)]

lemma g286_connected : g286.Connected :=
  connected_of_parent 0
    ![0, 0, 0, 0, 0, 0, 1, 2, 3, 4, 5, 6, 7, 8, 9]
    ![0, 1, 1, 1, 1, 1, 2, 2, 2, 2, 2, 3, 3, 3, 3] (by decide +kernel)

lemma g286_gt : 10 ≤ g286.totalDominationNumber :=
  le_trans (by decide) (le_totalDominationNumber (G := g286)
    (Finset.univ.filter fun v => 5 ≤ v.val) (Finset.univ.filter fun v => v.val < 10)
    (by decide +kernel) (by decide +kernel))

lemma g286_matching : g286.matchingNumber ≤ 7 := by
  have := matchingNumber_le_of_cover (G := g286) {0, 1, 5, 6, 7, 8, 9} (by decide +kernel)
  rw [show (({0, 1, 5, 6, 7, 8, 9} : Finset (Fin 15)).card) = 7 by decide] at this
  exact_mod_cast this

lemma g286_triangles : (∀ v, v ≠ 0 → v ≠ 1 → numTrianglesAtVertex g286 v ≤ 1) ∧
    numTrianglesAtVertex g286 0 = 2 := by
  simp only [numTrianglesAtVertex_eq]
  decide +kernel

/-- WOWII 286 fails: the total domination number is at least `10`, the matching number is at most
`7` and only the vertices `0` and `1` lie in the largest number of triangles. -/
theorem conjecture286 :
    ¬ ∀ (α : Type) [Fintype α] [DecidableEq α] (G : SimpleGraph α) [DecidableRel G.Adj],
      G.Connected → 2 < Fintype.card α →
      let T := Finset.univ.sup fun v => numTrianglesAtVertex G v
      (G.totalDominationNumber : ℝ) ≤
        G.matchingNumber + (Finset.univ.filter fun v => numTrianglesAtVertex G v = T).card := by
  intro h
  have h1 := h (Fin 15) g286 g286_connected (by decide)
  have hM : (Finset.univ.filter fun v => numTrianglesAtVertex g286 v =
      Finset.univ.sup fun v => numTrianglesAtVertex g286 v).card ≤ 2 := by
    refine le_trans (Finset.card_le_card (t := {0, 1}) ?_) (by decide)
    intro v hv
    have hv' := (Finset.mem_filter.mp hv).2
    have h0 : numTrianglesAtVertex g286 0 ≤
        Finset.univ.sup fun v => numTrianglesAtVertex g286 v :=
      Finset.le_sup (f := fun v => numTrianglesAtVertex g286 v) (Finset.mem_univ 0)
    rw [← hv', g286_triangles.2] at h0
    by_contra hn
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hn
    have := g286_triangles.1 v hn.1 hn.2
    omega
  have key : ∀ m : ℕ, m ≤ 2 → ¬ ((g286.totalDominationNumber : ℝ) ≤ g286.matchingNumber + m) := by
    intro m hm hle
    have hm' : (m : ℝ) ≤ 2 := by exact_mod_cast hm
    have h10 : (10 : ℝ) ≤ g286.totalDominationNumber := by exact_mod_cast g286_gt
    have := g286_matching
    linarith
  exact key _ hM h1

end WowiiRefutations.C286
