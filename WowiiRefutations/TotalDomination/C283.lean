/-
Copyright 2026 Bora Berk Akdeniz.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import WowiiRefutations.Helpers

/-! Refutation of WOWII 283 and 284. -/

@[expose] public section

namespace WowiiRefutations.C283

open SimpleGraph WOWIIRefute

/-- The `35`-vertex counterexample to WOWII 283 and 284: the path `0 … 8`, five `5`-cycles joined to
`0, 2, 4, 6, 8`, and the leaf `34` at `4`. -/
abbrev g283 : SimpleGraph (Fin 35) := edgeGraph 35
    [(0, 1), (1, 2), (2, 3), (3, 4), (4, 5), (5, 6), (6, 7), (7, 8), (9, 10), (10, 11), (11, 12),
    (12, 13), (13, 9), (0, 9), (14, 15), (15, 16), (16, 17), (17, 18), (18, 14), (2, 14), (19,
    20), (20, 21), (21, 22), (22, 23), (23, 19), (4, 19), (24, 25), (25, 26), (26, 27), (27, 28),
    (28, 24), (6, 24), (29, 30), (30, 31), (31, 32), (32, 33), (33, 29), (8, 29), (4, 34)]

lemma g283_connected : g283.Connected :=
  connected_of_parent 0
    ![0, 0, 1, 2, 3, 4, 5, 6, 7, 0, 9, 10, 13, 9, 2, 14, 15, 18, 14, 4, 19, 20, 23, 19, 6, 24, 25,
    28, 24, 8, 29, 30, 33, 29, 4]
    ![0, 1, 2, 3, 4, 5, 6, 7, 8, 1, 2, 3, 3, 2, 3, 4, 5, 5, 4, 5, 6, 7, 7, 6, 7, 8, 9, 9, 8, 9,
    10, 11, 11, 10, 5] (by decide +kernel)

/-- Classes: each path vertex, each `5`-cycle, the leaf. -/
def cls283 : Fin 35 → ℕ :=
    ![0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 9, 9, 9, 9, 10, 10, 10, 10, 10, 11, 11, 11, 11, 11, 12, 12,
    12, 12, 12, 13, 13, 13, 13, 13, 14]

/-- The neighbour lists. -/
def nb283 : Fin 35 → List ℕ :=
    ![[1, 9], [0, 2], [1, 3, 14], [2, 4], [3, 5, 19, 34], [4, 6], [5, 7, 24], [6, 8], [7, 29], [0,
    10, 13], [9, 11], [10, 12], [11, 13], [9, 12], [2, 15, 18], [14, 16], [15, 17], [16, 18], [14,
    17], [4, 20, 23], [19, 21], [20, 22], [21, 23], [19, 22], [6, 25, 28], [24, 26], [25, 27],
    [26, 28], [24, 27], [8, 30, 33], [29, 31], [30, 32], [31, 33], [29, 32], [4]]

lemma g283_gt : 17 ≤ g283.totalDominationNumber := by
  refine le_totalDominationNumber_of_ind 17 (by decide +kernel) nb283 (by decide +kernel) ?_
  intro F h
  have p1 : 1 ≤ F 0 + F 2 := by simpa [nb283, add_assoc] using h 1
  have p3 : 1 ≤ F 2 + F 4 := by simpa [nb283, add_assoc] using h 3
  have p5 : 1 ≤ F 4 + F 6 := by simpa [nb283, add_assoc] using h 5
  have p7 : 1 ≤ F 6 + F 8 := by simpa [nb283, add_assoc] using h 7
  have p34 : 1 ≤ F 4 := by simpa [nb283, add_assoc] using h 34
  have y0 : 2 ≤ F 9 + F 10 + F 11 + F 12 + F 13 ∧ (F 9 + F 10 + F 11 + F 12 + F 13 ≤ 2 →
      1 ≤ F 0 ∧ 1 ≤ F 1) := by
    have h9 : 1 ≤ F 0 + F 10 + F 13 := by simpa [nb283, add_assoc] using h 9
    have h10 : 1 ≤ F 9 + F 11 := by simpa [nb283, add_assoc] using h 10
    have h11 : 1 ≤ F 10 + F 12 := by simpa [nb283, add_assoc] using h 11
    have h12 : 1 ≤ F 11 + F 13 := by simpa [nb283, add_assoc] using h 12
    have h13 : 1 ≤ F 9 + F 12 := by simpa [nb283, add_assoc] using h 13
    have h0 : 1 ≤ F 1 + F 9 := by simpa [nb283, add_assoc] using h 0
    omega
  have y1 : 2 ≤ F 14 + F 15 + F 16 + F 17 + F 18 ∧ (F 14 + F 15 + F 16 + F 17 + F 18 ≤ 2 →
      1 ≤ F 2 ∧ 1 ≤ F 1 + F 3) := by
    have h14 : 1 ≤ F 2 + F 15 + F 18 := by simpa [nb283, add_assoc] using h 14
    have h15 : 1 ≤ F 14 + F 16 := by simpa [nb283, add_assoc] using h 15
    have h16 : 1 ≤ F 15 + F 17 := by simpa [nb283, add_assoc] using h 16
    have h17 : 1 ≤ F 16 + F 18 := by simpa [nb283, add_assoc] using h 17
    have h18 : 1 ≤ F 14 + F 17 := by simpa [nb283, add_assoc] using h 18
    have h2 : 1 ≤ F 1 + F 3 + F 14 := by simpa [nb283, add_assoc] using h 2
    omega
  have y2 : 2 ≤ F 19 + F 20 + F 21 + F 22 + F 23 ∧ (F 19 + F 20 + F 21 + F 22 + F 23 ≤ 2 →
      1 ≤ F 4 ∧ 1 ≤ F 3 + F 5 + F 34) := by
    have h19 : 1 ≤ F 4 + F 20 + F 23 := by simpa [nb283, add_assoc] using h 19
    have h20 : 1 ≤ F 19 + F 21 := by simpa [nb283, add_assoc] using h 20
    have h21 : 1 ≤ F 20 + F 22 := by simpa [nb283, add_assoc] using h 21
    have h22 : 1 ≤ F 21 + F 23 := by simpa [nb283, add_assoc] using h 22
    have h23 : 1 ≤ F 19 + F 22 := by simpa [nb283, add_assoc] using h 23
    have h4 : 1 ≤ F 3 + F 5 + F 19 + F 34 := by simpa [nb283, add_assoc] using h 4
    omega
  have y3 : 2 ≤ F 24 + F 25 + F 26 + F 27 + F 28 ∧ (F 24 + F 25 + F 26 + F 27 + F 28 ≤ 2 →
      1 ≤ F 6 ∧ 1 ≤ F 5 + F 7) := by
    have h24 : 1 ≤ F 6 + F 25 + F 28 := by simpa [nb283, add_assoc] using h 24
    have h25 : 1 ≤ F 24 + F 26 := by simpa [nb283, add_assoc] using h 25
    have h26 : 1 ≤ F 25 + F 27 := by simpa [nb283, add_assoc] using h 26
    have h27 : 1 ≤ F 26 + F 28 := by simpa [nb283, add_assoc] using h 27
    have h28 : 1 ≤ F 24 + F 27 := by simpa [nb283, add_assoc] using h 28
    have h6 : 1 ≤ F 5 + F 7 + F 24 := by simpa [nb283, add_assoc] using h 6
    omega
  have y4 : 2 ≤ F 29 + F 30 + F 31 + F 32 + F 33 ∧ (F 29 + F 30 + F 31 + F 32 + F 33 ≤ 2 →
      1 ≤ F 8 ∧ 1 ≤ F 7) := by
    have h29 : 1 ≤ F 8 + F 30 + F 33 := by simpa [nb283, add_assoc] using h 29
    have h30 : 1 ≤ F 29 + F 31 := by simpa [nb283, add_assoc] using h 30
    have h31 : 1 ≤ F 30 + F 32 := by simpa [nb283, add_assoc] using h 31
    have h32 : 1 ≤ F 31 + F 33 := by simpa [nb283, add_assoc] using h 32
    have h33 : 1 ≤ F 29 + F 32 := by simpa [nb283, add_assoc] using h 33
    have h8 : 1 ≤ F 7 + F 29 := by simpa [nb283, add_assoc] using h 8
    omega
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
  clear h
  omega

lemma g283_matching : g283.matchingNumber ≤ 15 := by
  have := matchingNumber_le_of_blocks (G := g283) {0, 2, 4, 6, 8} 5 2
    (fun b => Finset.univ.filter fun v => cls283 v = 9 + b.val) (by decide +kernel)
    (by decide +kernel)
  refine this.trans ?_
  rw [show ({0, 2, 4, 6, 8} : Finset (Fin 35)).card + 5 * 2 = 15 by decide]
  norm_num

lemma g283_min : (∀ v, g283.degree v = g283.minDegree ↔ v = 34) := by
  have h1 : g283.minDegree = 1 := by decide +kernel
  rw [h1]
  decide +kernel

lemma g283_key (m : ℕ) (hm : m ≤ 1) :
    ¬ ((g283.totalDominationNumber : ℝ) ≤ m + g283.matchingNumber) := by
  intro hle
  have hm' : (m : ℝ) ≤ 1 := by exact_mod_cast hm
  have h17 : (17 : ℝ) ≤ g283.totalDominationNumber := by exact_mod_cast g283_gt
  have := g283_matching
  linarith

/-- WOWII 283 fails: the total domination number is at least `17`, the only vertex of minimum degree is
the leaf, and the matching number is at most `15`, so the bound is at most `16`. -/
theorem conjecture283 :
    ¬ ∀ (α : Type) [Fintype α] [DecidableEq α] (G : SimpleGraph α) [DecidableRel G.Adj],
      G.Connected → 2 < Fintype.card α →
      let A := Finset.univ.filter fun v => G.degree v = G.minDegree
      let NA := Finset.univ.filter fun v => ∃ u ∈ A, G.Adj u v
      (G.totalDominationNumber : ℝ) ≤ NA.card + G.matchingNumber := by
  intro h
  have h1 := h (Fin 35) g283 g283_connected (by decide)
  refine g283_key _ ?_ h1
  refine (Finset.card_le_card (t := {4}) fun v hv => ?_).trans (by decide)
  obtain ⟨u, hu, huv⟩ := ((@Finset.mem_filter _ _ (_) _ _).mp hv).2
  have hu' : u = 34 := (g283_min u).mp ((@Finset.mem_filter _ _ (_) _ _).mp hu).2
  subst hu'
  have hall : ∀ v, g283.Adj 34 v → v ∈ ({4} : Finset (Fin 35)) := by decide +kernel
  exact hall v huv

/-- WOWII 284 fails for the same graph: the leaf is the only vertex of minimum degree. -/
theorem conjecture284 :
    ¬ ∀ (α : Type) [Fintype α] [DecidableEq α] (G : SimpleGraph α) [DecidableRel G.Adj],
      G.Connected → 2 < Fintype.card α →
      let A := Finset.univ.filter fun v => G.degree v = G.minDegree
      (G.totalDominationNumber : ℝ) ≤ A.card + G.matchingNumber := by
  intro h
  have h1 := h (Fin 35) g283 g283_connected (by decide)
  refine g283_key _ ?_ h1
  refine (Finset.card_le_card (t := {34}) fun v hv => ?_).trans (by decide)
  exact Finset.mem_singleton.mpr ((g283_min v).mp ((@Finset.mem_filter _ _ (_) _ _).mp hv).2)

end WowiiRefutations.C283
