/-
Copyright 2026 Bora Berk Akdeniz.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import WowiiRefutations.Helpers

/-! Refutation of WOWII 313. -/

@[expose] public section

namespace WowiiRefutations.C313

open SimpleGraph WOWIIRefute

/-- The `42`-vertex counterexample to WOWII 313: four ladders with `3, 5, 5, 3` squares and one
diagonal per square, joined along the bottom, and the leaves `40` and `41`. -/
abbrev g313 : SimpleGraph (Fin 42) := edgeGraph 42
    [(0, 1), (1, 2), (2, 3), (4, 5), (5, 6), (6, 7), (0, 5), (1, 6), (2, 7), (0, 4), (1, 5), (2,
    6), (3, 7), (8, 9), (9, 10), (10, 11), (11, 12), (12, 13), (14, 15), (15, 16), (16, 17), (17,
    18), (18, 19), (8, 15), (9, 16), (10, 17), (11, 18), (12, 19), (8, 14), (9, 15), (10, 16),
    (11, 17), (12, 18), (13, 19), (20, 21), (21, 22), (22, 23), (23, 24), (24, 25), (26, 27), (27,
    28), (28, 29), (29, 30), (30, 31), (20, 27), (21, 28), (22, 29), (23, 30), (24, 31), (20, 26),
    (21, 27), (22, 28), (23, 29), (24, 30), (25, 31), (32, 33), (33, 34), (34, 35), (36, 37), (37,
    38), (38, 39), (32, 37), (33, 38), (34, 39), (32, 36), (33, 37), (34, 38), (35, 39), (4, 8),
    (14, 20), (26, 32), (0, 40), (36, 41)]

lemma g313_connected : g313.Connected :=
  connected_of_parent 0
    ![0, 0, 1, 2, 0, 0, 1, 2, 4, 8, 9, 10, 11, 12, 8, 8, 9, 10, 11, 12, 14, 20, 21, 22, 23, 24,
    20, 20, 21, 22, 23, 24, 26, 32, 33, 34, 32, 32, 33, 34, 0, 36]
    ![0, 1, 2, 3, 1, 1, 2, 3, 2, 3, 4, 5, 6, 7, 3, 3, 4, 5, 6, 7, 4, 5, 6, 7, 8, 9, 5, 5, 6, 7, 8,
    9, 6, 7, 8, 9, 7, 7, 8, 9, 1, 8] (by decide +kernel)

/-- The neighbour lists. -/
def nb313 : Fin 42 → List ℕ :=
    ![[1, 4, 5, 40], [0, 2, 5, 6], [1, 3, 6, 7], [2, 7], [0, 5, 8], [0, 1, 4, 6], [1, 2, 5, 7],
    [2, 3, 6], [4, 9, 14, 15], [8, 10, 15, 16], [9, 11, 16, 17], [10, 12, 17, 18], [11, 13, 18,
    19], [12, 19], [8, 15, 20], [8, 9, 14, 16], [9, 10, 15, 17], [10, 11, 16, 18], [11, 12, 17,
    19], [12, 13, 18], [14, 21, 26, 27], [20, 22, 27, 28], [21, 23, 28, 29], [22, 24, 29, 30],
    [23, 25, 30, 31], [24, 31], [20, 27, 32], [20, 21, 26, 28], [21, 22, 27, 29], [22, 23, 28,
    30], [23, 24, 29, 31], [24, 25, 30], [26, 33, 36, 37], [32, 34, 37, 38], [33, 35, 38, 39],
    [34, 39], [32, 37, 41], [32, 33, 36, 38], [33, 34, 37, 39], [34, 35, 38], [0], [36]]

set_option maxHeartbeats 1000000 in
-- four ladders are treated one after another
lemma g313_gt : 15 ≤ g313.totalDominationNumber := by
  refine le_totalDominationNumber_of_ind 15 (by decide +kernel) nb313 (by decide +kernel) ?_
  intro F h
  have y0 : 2 + F 0 + F 4 ≤ F 0 + F 1 + F 2 + F 3 + F 4 + F 5 + F 6 + F 7 ∧
      2 + F 4 + F 5 ≤ F 0 + F 1 + F 2 + F 3 + F 4 + F 5 + F 6 + F 7 := by
    have h1 : 1 ≤ F 0 + F 2 + F 5 + F 6 := by simpa [nb313, add_assoc] using h 1
    have h5 : 1 ≤ F 0 + F 1 + F 4 + F 6 := by simpa [nb313, add_assoc] using h 5
    have h2 : 1 ≤ F 1 + F 3 + F 6 + F 7 := by simpa [nb313, add_assoc] using h 2
    have h6 : 1 ≤ F 1 + F 2 + F 5 + F 7 := by simpa [nb313, add_assoc] using h 6
    have h3 : 1 ≤ F 2 + F 7 := by simpa [nb313, add_assoc] using h 3
    have h7 : 1 ≤ F 2 + F 3 + F 6 := by simpa [nb313, add_assoc] using h 7
    clear h
    omega
  have y1 : 4 ≤ F 8 + F 9 + F 10 + F 11 + F 12 + F 13 + F 14 + F 15 + F 16 + F 17 + F 18 + F 19 ∧
      (1 ≤ F 8 → 1 ≤ F 14 → 5 ≤ F 8 + F 9 + F 10 + F 11 + F 12 + F 13 + F 14 + F 15 + F 16 + F 17 + F 18 + F 19) := by
    have h9 : 1 ≤ F 8 + F 10 + F 15 + F 16 := by simpa [nb313, add_assoc] using h 9
    have h15 : 1 ≤ F 8 + F 9 + F 14 + F 16 := by simpa [nb313, add_assoc] using h 15
    have h10 : 1 ≤ F 9 + F 11 + F 16 + F 17 := by simpa [nb313, add_assoc] using h 10
    have h16 : 1 ≤ F 9 + F 10 + F 15 + F 17 := by simpa [nb313, add_assoc] using h 16
    have h11 : 1 ≤ F 10 + F 12 + F 17 + F 18 := by simpa [nb313, add_assoc] using h 11
    have h17 : 1 ≤ F 10 + F 11 + F 16 + F 18 := by simpa [nb313, add_assoc] using h 17
    have h12 : 1 ≤ F 11 + F 13 + F 18 + F 19 := by simpa [nb313, add_assoc] using h 12
    have h18 : 1 ≤ F 11 + F 12 + F 17 + F 19 := by simpa [nb313, add_assoc] using h 18
    have h13 : 1 ≤ F 12 + F 19 := by simpa [nb313, add_assoc] using h 13
    have h19 : 1 ≤ F 12 + F 13 + F 18 := by simpa [nb313, add_assoc] using h 19
    clear h
    omega
  have y2 : 4 ≤ F 20 + F 21 + F 22 + F 23 + F 24 + F 25 + F 26 + F 27 + F 28 + F 29 + F 30 + F 31 ∧
      (1 ≤ F 20 → 1 ≤ F 26 → 5 ≤ F 20 + F 21 + F 22 + F 23 + F 24 + F 25 + F 26 + F 27 + F 28 + F 29 + F 30 + F 31) := by
    have h21 : 1 ≤ F 20 + F 22 + F 27 + F 28 := by simpa [nb313, add_assoc] using h 21
    have h27 : 1 ≤ F 20 + F 21 + F 26 + F 28 := by simpa [nb313, add_assoc] using h 27
    have h22 : 1 ≤ F 21 + F 23 + F 28 + F 29 := by simpa [nb313, add_assoc] using h 22
    have h28 : 1 ≤ F 21 + F 22 + F 27 + F 29 := by simpa [nb313, add_assoc] using h 28
    have h23 : 1 ≤ F 22 + F 24 + F 29 + F 30 := by simpa [nb313, add_assoc] using h 23
    have h29 : 1 ≤ F 22 + F 23 + F 28 + F 30 := by simpa [nb313, add_assoc] using h 29
    have h24 : 1 ≤ F 23 + F 25 + F 30 + F 31 := by simpa [nb313, add_assoc] using h 24
    have h30 : 1 ≤ F 23 + F 24 + F 29 + F 31 := by simpa [nb313, add_assoc] using h 30
    have h25 : 1 ≤ F 24 + F 31 := by simpa [nb313, add_assoc] using h 25
    have h31 : 1 ≤ F 24 + F 25 + F 30 := by simpa [nb313, add_assoc] using h 31
    clear h
    omega
  have y3 : 2 + F 32 + F 36 ≤ F 32 + F 33 + F 34 + F 35 + F 36 + F 37 + F 38 + F 39 ∧
      2 + F 36 + F 37 ≤ F 32 + F 33 + F 34 + F 35 + F 36 + F 37 + F 38 + F 39 := by
    have h33 : 1 ≤ F 32 + F 34 + F 37 + F 38 := by simpa [nb313, add_assoc] using h 33
    have h37 : 1 ≤ F 32 + F 33 + F 36 + F 38 := by simpa [nb313, add_assoc] using h 37
    have h34 : 1 ≤ F 33 + F 35 + F 38 + F 39 := by simpa [nb313, add_assoc] using h 34
    have h38 : 1 ≤ F 33 + F 34 + F 37 + F 39 := by simpa [nb313, add_assoc] using h 38
    have h35 : 1 ≤ F 34 + F 39 := by simpa [nb313, add_assoc] using h 35
    have h39 : 1 ≤ F 34 + F 35 + F 38 := by simpa [nb313, add_assoc] using h 39
    clear h
    omega
  have h40 : 1 ≤ F 0 := by simpa [nb313, add_assoc] using h 40
  have h41 : 1 ≤ F 36 := by simpa [nb313, add_assoc] using h 41
  have h0 : 1 ≤ F 1 + F 4 + F 5 + F 40 := by simpa [nb313, add_assoc] using h 0
  have h36 : 1 ≤ F 32 + F 37 + F 41 := by simpa [nb313, add_assoc] using h 36
  have h4 : 1 ≤ F 0 + F 5 + F 8 := by simpa [nb313, add_assoc] using h 4
  have h14 : 1 ≤ F 8 + F 15 + F 20 := by simpa [nb313, add_assoc] using h 14
  have h26 : 1 ≤ F 20 + F 27 + F 32 := by simpa [nb313, add_assoc] using h 26
  have h8 : 1 ≤ F 4 + F 9 + F 14 + F 15 := by simpa [nb313, add_assoc] using h 8
  have h20 : 1 ≤ F 14 + F 21 + F 26 + F 27 := by simpa [nb313, add_assoc] using h 20
  have h32 : 1 ≤ F 26 + F 33 + F 36 + F 37 := by simpa [nb313, add_assoc] using h 32
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
  clear h
  omega

/-- The distance table of the counterexample. -/
def d313 : Fin 42 → Fin 42 → ℕ :=
    ![![0, 1, 2, 3, 1, 1, 2, 3, 2, 3, 4, 5, 6, 7, 3, 3, 4, 5, 6, 7, 4, 5, 6, 7, 8, 9, 5, 5, 6, 7,
    8, 9, 6, 7, 8, 9, 7, 7, 8, 9, 1, 8], ![1, 0, 1, 2, 2, 1, 1, 2, 3, 4, 5, 6, 7, 8, 4, 4, 5, 6,
    7, 8, 5, 6, 7, 8, 9, 10, 6, 6, 7, 8, 9, 10, 7, 8, 9, 10, 8, 8, 9, 10, 2, 9], ![2, 1, 0, 1, 3,
    2, 1, 1, 4, 5, 6, 7, 8, 9, 5, 5, 6, 7, 8, 9, 6, 7, 8, 9, 10, 11, 7, 7, 8, 9, 10, 11, 8, 9, 10,
    11, 9, 9, 10, 11, 3, 10], ![3, 2, 1, 0, 4, 3, 2, 1, 5, 6, 7, 8, 9, 10, 6, 6, 7, 8, 9, 10, 7,
    8, 9, 10, 11, 12, 8, 8, 9, 10, 11, 12, 9, 10, 11, 12, 10, 10, 11, 12, 4, 11], ![1, 2, 3, 4, 0,
    1, 2, 3, 1, 2, 3, 4, 5, 6, 2, 2, 3, 4, 5, 6, 3, 4, 5, 6, 7, 8, 4, 4, 5, 6, 7, 8, 5, 6, 7, 8,
    6, 6, 7, 8, 2, 7], ![1, 1, 2, 3, 1, 0, 1, 2, 2, 3, 4, 5, 6, 7, 3, 3, 4, 5, 6, 7, 4, 5, 6, 7,
    8, 9, 5, 5, 6, 7, 8, 9, 6, 7, 8, 9, 7, 7, 8, 9, 2, 8], ![2, 1, 1, 2, 2, 1, 0, 1, 3, 4, 5, 6,
    7, 8, 4, 4, 5, 6, 7, 8, 5, 6, 7, 8, 9, 10, 6, 6, 7, 8, 9, 10, 7, 8, 9, 10, 8, 8, 9, 10, 3, 9],
    ![3, 2, 1, 1, 3, 2, 1, 0, 4, 5, 6, 7, 8, 9, 5, 5, 6, 7, 8, 9, 6, 7, 8, 9, 10, 11, 7, 7, 8, 9,
    10, 11, 8, 9, 10, 11, 9, 9, 10, 11, 4, 10], ![2, 3, 4, 5, 1, 2, 3, 4, 0, 1, 2, 3, 4, 5, 1, 1,
    2, 3, 4, 5, 2, 3, 4, 5, 6, 7, 3, 3, 4, 5, 6, 7, 4, 5, 6, 7, 5, 5, 6, 7, 3, 6], ![3, 4, 5, 6,
    2, 3, 4, 5, 1, 0, 1, 2, 3, 4, 2, 1, 1, 2, 3, 4, 3, 4, 5, 6, 7, 8, 4, 4, 5, 6, 7, 8, 5, 6, 7,
    8, 6, 6, 7, 8, 4, 7], ![4, 5, 6, 7, 3, 4, 5, 6, 2, 1, 0, 1, 2, 3, 3, 2, 1, 1, 2, 3, 4, 5, 6,
    7, 8, 9, 5, 5, 6, 7, 8, 9, 6, 7, 8, 9, 7, 7, 8, 9, 5, 8], ![5, 6, 7, 8, 4, 5, 6, 7, 3, 2, 1,
    0, 1, 2, 4, 3, 2, 1, 1, 2, 5, 6, 7, 8, 9, 10, 6, 6, 7, 8, 9, 10, 7, 8, 9, 10, 8, 8, 9, 10, 6,
    9], ![6, 7, 8, 9, 5, 6, 7, 8, 4, 3, 2, 1, 0, 1, 5, 4, 3, 2, 1, 1, 6, 7, 8, 9, 10, 11, 7, 7, 8,
    9, 10, 11, 8, 9, 10, 11, 9, 9, 10, 11, 7, 10], ![7, 8, 9, 10, 6, 7, 8, 9, 5, 4, 3, 2, 1, 0, 6,
    5, 4, 3, 2, 1, 7, 8, 9, 10, 11, 12, 8, 8, 9, 10, 11, 12, 9, 10, 11, 12, 10, 10, 11, 12, 8,
    11], ![3, 4, 5, 6, 2, 3, 4, 5, 1, 2, 3, 4, 5, 6, 0, 1, 2, 3, 4, 5, 1, 2, 3, 4, 5, 6, 2, 2, 3,
    4, 5, 6, 3, 4, 5, 6, 4, 4, 5, 6, 4, 5], ![3, 4, 5, 6, 2, 3, 4, 5, 1, 1, 2, 3, 4, 5, 1, 0, 1,
    2, 3, 4, 2, 3, 4, 5, 6, 7, 3, 3, 4, 5, 6, 7, 4, 5, 6, 7, 5, 5, 6, 7, 4, 6], ![4, 5, 6, 7, 3,
    4, 5, 6, 2, 1, 1, 2, 3, 4, 2, 1, 0, 1, 2, 3, 3, 4, 5, 6, 7, 8, 4, 4, 5, 6, 7, 8, 5, 6, 7, 8,
    6, 6, 7, 8, 5, 7], ![5, 6, 7, 8, 4, 5, 6, 7, 3, 2, 1, 1, 2, 3, 3, 2, 1, 0, 1, 2, 4, 5, 6, 7,
    8, 9, 5, 5, 6, 7, 8, 9, 6, 7, 8, 9, 7, 7, 8, 9, 6, 8], ![6, 7, 8, 9, 5, 6, 7, 8, 4, 3, 2, 1,
    1, 2, 4, 3, 2, 1, 0, 1, 5, 6, 7, 8, 9, 10, 6, 6, 7, 8, 9, 10, 7, 8, 9, 10, 8, 8, 9, 10, 7, 9],
    ![7, 8, 9, 10, 6, 7, 8, 9, 5, 4, 3, 2, 1, 1, 5, 4, 3, 2, 1, 0, 6, 7, 8, 9, 10, 11, 7, 7, 8, 9,
    10, 11, 8, 9, 10, 11, 9, 9, 10, 11, 8, 10], ![4, 5, 6, 7, 3, 4, 5, 6, 2, 3, 4, 5, 6, 7, 1, 2,
    3, 4, 5, 6, 0, 1, 2, 3, 4, 5, 1, 1, 2, 3, 4, 5, 2, 3, 4, 5, 3, 3, 4, 5, 5, 4], ![5, 6, 7, 8,
    4, 5, 6, 7, 3, 4, 5, 6, 7, 8, 2, 3, 4, 5, 6, 7, 1, 0, 1, 2, 3, 4, 2, 1, 1, 2, 3, 4, 3, 4, 5,
    6, 4, 4, 5, 6, 6, 5], ![6, 7, 8, 9, 5, 6, 7, 8, 4, 5, 6, 7, 8, 9, 3, 4, 5, 6, 7, 8, 2, 1, 0,
    1, 2, 3, 3, 2, 1, 1, 2, 3, 4, 5, 6, 7, 5, 5, 6, 7, 7, 6], ![7, 8, 9, 10, 6, 7, 8, 9, 5, 6, 7,
    8, 9, 10, 4, 5, 6, 7, 8, 9, 3, 2, 1, 0, 1, 2, 4, 3, 2, 1, 1, 2, 5, 6, 7, 8, 6, 6, 7, 8, 8, 7],
    ![8, 9, 10, 11, 7, 8, 9, 10, 6, 7, 8, 9, 10, 11, 5, 6, 7, 8, 9, 10, 4, 3, 2, 1, 0, 1, 5, 4, 3,
    2, 1, 1, 6, 7, 8, 9, 7, 7, 8, 9, 9, 8], ![9, 10, 11, 12, 8, 9, 10, 11, 7, 8, 9, 10, 11, 12, 6,
    7, 8, 9, 10, 11, 5, 4, 3, 2, 1, 0, 6, 5, 4, 3, 2, 1, 7, 8, 9, 10, 8, 8, 9, 10, 10, 9], ![5, 6,
    7, 8, 4, 5, 6, 7, 3, 4, 5, 6, 7, 8, 2, 3, 4, 5, 6, 7, 1, 2, 3, 4, 5, 6, 0, 1, 2, 3, 4, 5, 1,
    2, 3, 4, 2, 2, 3, 4, 6, 3], ![5, 6, 7, 8, 4, 5, 6, 7, 3, 4, 5, 6, 7, 8, 2, 3, 4, 5, 6, 7, 1,
    1, 2, 3, 4, 5, 1, 0, 1, 2, 3, 4, 2, 3, 4, 5, 3, 3, 4, 5, 6, 4], ![6, 7, 8, 9, 5, 6, 7, 8, 4,
    5, 6, 7, 8, 9, 3, 4, 5, 6, 7, 8, 2, 1, 1, 2, 3, 4, 2, 1, 0, 1, 2, 3, 3, 4, 5, 6, 4, 4, 5, 6,
    7, 5], ![7, 8, 9, 10, 6, 7, 8, 9, 5, 6, 7, 8, 9, 10, 4, 5, 6, 7, 8, 9, 3, 2, 1, 1, 2, 3, 3, 2,
    1, 0, 1, 2, 4, 5, 6, 7, 5, 5, 6, 7, 8, 6], ![8, 9, 10, 11, 7, 8, 9, 10, 6, 7, 8, 9, 10, 11, 5,
    6, 7, 8, 9, 10, 4, 3, 2, 1, 1, 2, 4, 3, 2, 1, 0, 1, 5, 6, 7, 8, 6, 6, 7, 8, 9, 7], ![9, 10,
    11, 12, 8, 9, 10, 11, 7, 8, 9, 10, 11, 12, 6, 7, 8, 9, 10, 11, 5, 4, 3, 2, 1, 1, 5, 4, 3, 2,
    1, 0, 6, 7, 8, 9, 7, 7, 8, 9, 10, 8], ![6, 7, 8, 9, 5, 6, 7, 8, 4, 5, 6, 7, 8, 9, 3, 4, 5, 6,
    7, 8, 2, 3, 4, 5, 6, 7, 1, 2, 3, 4, 5, 6, 0, 1, 2, 3, 1, 1, 2, 3, 7, 2], ![7, 8, 9, 10, 6, 7,
    8, 9, 5, 6, 7, 8, 9, 10, 4, 5, 6, 7, 8, 9, 3, 4, 5, 6, 7, 8, 2, 3, 4, 5, 6, 7, 1, 0, 1, 2, 2,
    1, 1, 2, 8, 3], ![8, 9, 10, 11, 7, 8, 9, 10, 6, 7, 8, 9, 10, 11, 5, 6, 7, 8, 9, 10, 4, 5, 6,
    7, 8, 9, 3, 4, 5, 6, 7, 8, 2, 1, 0, 1, 3, 2, 1, 1, 9, 4], ![9, 10, 11, 12, 8, 9, 10, 11, 7, 8,
    9, 10, 11, 12, 6, 7, 8, 9, 10, 11, 5, 6, 7, 8, 9, 10, 4, 5, 6, 7, 8, 9, 3, 2, 1, 0, 4, 3, 2,
    1, 10, 5], ![7, 8, 9, 10, 6, 7, 8, 9, 5, 6, 7, 8, 9, 10, 4, 5, 6, 7, 8, 9, 3, 4, 5, 6, 7, 8,
    2, 3, 4, 5, 6, 7, 1, 2, 3, 4, 0, 1, 2, 3, 8, 1], ![7, 8, 9, 10, 6, 7, 8, 9, 5, 6, 7, 8, 9, 10,
    4, 5, 6, 7, 8, 9, 3, 4, 5, 6, 7, 8, 2, 3, 4, 5, 6, 7, 1, 1, 2, 3, 1, 0, 1, 2, 8, 2], ![8, 9,
    10, 11, 7, 8, 9, 10, 6, 7, 8, 9, 10, 11, 5, 6, 7, 8, 9, 10, 4, 5, 6, 7, 8, 9, 3, 4, 5, 6, 7,
    8, 2, 1, 1, 2, 2, 1, 0, 1, 9, 3], ![9, 10, 11, 12, 8, 9, 10, 11, 7, 8, 9, 10, 11, 12, 6, 7, 8,
    9, 10, 11, 5, 6, 7, 8, 9, 10, 4, 5, 6, 7, 8, 9, 3, 2, 1, 1, 3, 2, 1, 0, 10, 4], ![1, 2, 3, 4,
    2, 2, 3, 4, 3, 4, 5, 6, 7, 8, 4, 4, 5, 6, 7, 8, 5, 6, 7, 8, 9, 10, 6, 6, 7, 8, 9, 10, 7, 8, 9,
    10, 8, 8, 9, 10, 0, 9], ![8, 9, 10, 11, 7, 8, 9, 10, 6, 7, 8, 9, 10, 11, 5, 6, 7, 8, 9, 10, 4,
    5, 6, 7, 8, 9, 3, 4, 5, 6, 7, 8, 2, 3, 4, 5, 1, 2, 3, 4, 9, 0]]

lemma g313_dist (u v : Fin 42) : g313.dist u v = d313 u v :=
  dist_eq_of_table d313 (by decide +kernel) (by decide +kernel) (by decide +kernel) u v

lemma g313_diam : g313.diam ≤ 12 := by
  obtain ⟨u, v, huv⟩ := g313.exists_dist_eq_diam
  rw [← huv, g313_dist]
  revert u v
  have : ∀ u v, d313 u v ≤ 12 := by decide +kernel
  exact fun u v _ => this u v

lemma g313_leaf : numTrianglesAtVertex g313 40 = 0 := by
  rw [numTrianglesAtVertex_eq, Finset.card_eq_zero, Finset.image_eq_empty,
    Finset.filter_eq_empty_iff]
  have : ∀ x y : Fin 42, ¬ (g313.Adj 40 x ∧ g313.Adj 40 y ∧ g313.Adj x y) := by decide +kernel
  exact fun p _ => this p.1 p.2

lemma g313_pos (v : Fin 42) (hv : v.val < 40) : 0 < numTrianglesAtVertex g313 v := by
  have key : ∀ v : Fin 42, v.val < 40 →
      g313.Adj v
        (![1, 0, 1, 2, 0, 0, 1, 2, 9, 8, 9, 10, 11, 12, 8, 8, 9, 10, 11, 12, 21, 20, 21, 22, 23,
        24, 20, 20, 21, 22, 23, 24, 33, 32, 33, 34, 32, 32, 33, 34, 0, 0] v) ∧
      g313.Adj v
        (![5, 5, 6, 7, 5, 1, 2, 3, 15, 15, 16, 17, 18, 19, 15, 9, 10, 11, 12, 13, 27, 27, 28, 29,
        30, 31, 27, 21, 22, 23, 24, 25, 37, 37, 38, 39, 37, 33, 34, 35, 0, 0] v) ∧
      g313.Adj
        (![1, 0, 1, 2, 0, 0, 1, 2, 9, 8, 9, 10, 11, 12, 8, 8, 9, 10, 11, 12, 21, 20, 21, 22, 23,
        24, 20, 20, 21, 22, 23, 24, 33, 32, 33, 34, 32, 32, 33, 34, 0, 0] v)
        (![5, 5, 6, 7, 5, 1, 2, 3, 15, 15, 16, 17, 18, 19, 15, 9, 10, 11, 12, 13, 27, 27, 28, 29,
        30, 31, 27, 21, 22, 23, 24, 25, 37, 37, 38, 39, 37, 33, 34, 35, 0, 0] v) := by
    decide +kernel
  rw [numTrianglesAtVertex_eq, Finset.card_pos]
  exact Finset.Nonempty.image ⟨(_, _), Finset.mem_filter.mpr ⟨Finset.mem_univ _, key v hv⟩⟩ _

/-- WOWII 313 fails: the total domination number is at least `15`, the diameter is at most `12` and
only the two leaves lie in no triangle, so the bound is at most `14`. -/
theorem conjecture313 :
    ¬ ∀ (α : Type) [Fintype α] [DecidableEq α] (G : SimpleGraph α) [DecidableRel G.Adj],
      G.Connected → 2 < Fintype.card α →
      let M := Finset.univ.filter fun v => ∀ w, numTrianglesAtVertex G v ≤ numTrianglesAtVertex G w
      G.totalDominationNumber ≤ G.diam + M.card := by
  intro h
  have h1 := h (Fin 42) g313 g313_connected (by decide)
  have hM : ∀ M : Finset (Fin 42), (∀ v ∈ M, ∀ w, numTrianglesAtVertex g313 v ≤
      numTrianglesAtVertex g313 w) → M.card ≤ 2 := by
    intro M hMv
    refine (Finset.card_le_card (t := {40, 41}) fun v hv => ?_).trans (by decide)
    have h0 := hMv v hv 40
    rw [g313_leaf] at h0
    have hge : ¬ v.val < 40 := fun hlt => by
      have := g313_pos v hlt
      omega
    have hall : ∀ v : Fin 42, ¬ v.val < 40 → v ∈ ({40, 41} : Finset (Fin 42)) := by decide +kernel
    exact hall v hge
  have key : ∀ m : ℕ, m ≤ 2 → ¬ (g313.totalDominationNumber ≤ g313.diam + m) := by
    intro m hm hle
    have := g313_gt
    have := g313_diam
    omega
  refine key _ ?_ h1
  exact hM _ fun v hv => ((@Finset.mem_filter _ _ (_) _ _).mp hv).2

end WowiiRefutations.C313
