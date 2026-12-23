/-
Copyright 2026 Bora Berk Akdeniz.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import WowiiRefutations.Helpers

/-! Refutation of WOWII 71. -/

@[expose] public section

namespace WowiiRefutations.C71

open SimpleGraph WOWIIRefute

/-- The register's `27`-vertex counterexample to WOWII 71: the paths `0 … 4` and `5 … 9`, the triangle
`4 9 10`, the common neighbours `12, …, 18` of `10` and `11`, and eight leaves at `11`. -/
abbrev g71 : SimpleGraph (Fin 27) := edgeGraph 27
    [(0, 1), (1, 2), (2, 3), (3, 4), (5, 6), (6, 7), (7, 8), (8, 9), (4, 9), (4, 10), (9, 10),
    (10, 12), (10, 13), (10, 14), (10, 15), (10, 16), (10, 17), (10, 18), (11, 12), (11, 13), (11,
    14), (11, 15), (11, 16), (11, 17), (11, 18), (11, 19), (11, 20), (11, 21), (11, 22), (11, 23),
    (11, 24), (11, 25), (11, 26)]

lemma g71_connected : g71.Connected :=
  connected_of_parent 0
    ![0, 0, 1, 2, 3, 6, 7, 8, 9, 4, 4, 12, 10, 10, 10, 10, 10, 10, 10, 11, 11, 11, 11, 11, 11, 11,
    11]
    ![0, 1, 2, 3, 4, 9, 8, 7, 6, 5, 5, 7, 6, 6, 6, 6, 6, 6, 6, 8, 8, 8, 8, 8, 8, 8, 8] (by decide +kernel)

/-- Vertex classes: `0 … 3`, `4`, `5 … 8`, `9`, `10`, the common neighbours, `11`, the leaves. -/
def cls71 : Fin 27 → ℕ :=
    ![0, 0, 0, 0, 1, 2, 2, 2, 2, 3, 4, 6, 5, 5, 5, 5, 5, 5, 5, 7, 7, 7, 7, 7, 7, 7, 7]

/-- An induced tree `s` lies on one side of a vertex set that separates `P` from the rest. -/
lemma g71_cut (s : Finset (Fin 27)) (hT : (g71.induce (s : Set (Fin 27))).IsTree)
    (P : Fin 27 → Prop) [DecidablePred P]
    (h : ∀ a ∈ s, ∀ b ∈ s, P a → ¬ P b → ¬ g71.Adj a b) :
    (∀ x ∈ s, P x) ∨ ∀ x ∈ s, ¬ P x := by
  by_contra hn
  push Not at hn
  obtain ⟨⟨y, hy, hyP⟩, x, hx, hxP⟩ := hn
  exact not_connected_induce_of_cut (G := g71) (s := s) (s.filter P)
    ⟨x, Finset.mem_filter.mpr ⟨hx, hxP⟩, hx⟩
    ⟨y, hy, fun h' => hyP (Finset.mem_filter.mp h').2⟩
    (fun a ha b hb hbt => h a (Finset.mem_filter.mp ha).1 b hb (Finset.mem_filter.mp ha).2
      fun hP => hbt (Finset.mem_filter.mpr ⟨hb, hP⟩)) hT.connected

lemma g71_tree : g71.largestInducedTreeSize ≤ 16 := by
  unfold largestInducedTreeSize
  apply csSup_le'
  rintro n ⟨s, rfl, hT⟩
  have hsum : s.card = ∑ p ∈ Finset.range 8, (s.filter fun x => cls71 x = p).card :=
    Finset.card_eq_sum_card_fiberwise fun x _ => Finset.mem_coe.mpr (Finset.mem_range.mpr
      ((by decide +kernel : ∀ x, cls71 x < 8) x))
  have hsize : ∀ p, (s.filter fun x => cls71 x = p).card ≤
      (Finset.univ.filter fun x => cls71 x = p).card := fun p =>
    Finset.card_le_card (Finset.filter_subset_filter _ (Finset.subset_univ s))
  have b0 : (s.filter fun x => cls71 x = 0).card ≤ 4 := (hsize 0).trans (by decide +kernel)
  have b1 : (s.filter fun x => cls71 x = 1).card ≤ 1 := (hsize 1).trans (by decide +kernel)
  have b2 : (s.filter fun x => cls71 x = 2).card ≤ 4 := (hsize 2).trans (by decide +kernel)
  have b3 : (s.filter fun x => cls71 x = 3).card ≤ 1 := (hsize 3).trans (by decide +kernel)
  have b4 : (s.filter fun x => cls71 x = 4).card ≤ 1 := (hsize 4).trans (by decide +kernel)
  have b5 : (s.filter fun x => cls71 x = 5).card ≤ 7 := (hsize 5).trans (by decide +kernel)
  have b6 : (s.filter fun x => cls71 x = 6).card ≤ 1 := (hsize 6).trans (by decide +kernel)
  have b7 : (s.filter fun x => cls71 x = 7).card ≤ 8 := (hsize 7).trans (by decide +kernel)
  have hzero : ∀ p, (∀ x ∈ s, cls71 x ≠ p) → (s.filter fun x => cls71 x = p).card = 0 :=
    fun p hp => by rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]; exact hp
  -- a missing cut vertex puts the whole tree on one side
  have c1 : (s.filter fun x => cls71 x = 1).card = 0 →
      ((s.filter fun x => cls71 x = 2).card = 0 ∧ (s.filter fun x => cls71 x = 3).card = 0 ∧ (s.filter fun x => cls71 x = 4).card = 0 ∧ (s.filter fun x => cls71 x = 5).card = 0 ∧ (s.filter fun x => cls71 x = 6).card = 0 ∧ (s.filter fun x => cls71 x = 7).card = 0) ∨
      ((s.filter fun x => cls71 x = 0).card = 0) := by
    intro h0
    rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff] at h0
    have hadj : ∀ a b, g71.Adj a b → cls71 a = 0 → ¬ cls71 b = 0 → cls71 a = 1 ∨ cls71 b = 1 := by
      decide +kernel
    rcases g71_cut s hT (fun x => cls71 x = 0) (fun a ha b hb h1 h2 hab => by
      rcases hadj a b hab h1 h2 with h | h
      · exact h0 ha h
      · exact h0 hb h) with h | h
    · exact Or.inl (⟨hzero 2 fun x hx hc => by have := h x hx; omega, hzero 3 fun x hx hc => by have := h x hx; omega, hzero 4 fun x hx hc => by have := h x hx; omega, hzero 5 fun x hx hc => by have := h x hx; omega, hzero 6 fun x hx hc => by have := h x hx; omega, hzero 7 fun x hx hc => by have := h x hx; omega⟩)
    · exact Or.inr (hzero 0 fun x hx hc => by have := h x hx; omega)
  have c3 : (s.filter fun x => cls71 x = 3).card = 0 →
      ((s.filter fun x => cls71 x = 0).card = 0 ∧ (s.filter fun x => cls71 x = 1).card = 0 ∧ (s.filter fun x => cls71 x = 4).card = 0 ∧ (s.filter fun x => cls71 x = 5).card = 0 ∧ (s.filter fun x => cls71 x = 6).card = 0 ∧ (s.filter fun x => cls71 x = 7).card = 0) ∨
      ((s.filter fun x => cls71 x = 2).card = 0) := by
    intro h0
    rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff] at h0
    have hadj : ∀ a b, g71.Adj a b → cls71 a = 2 → ¬ cls71 b = 2 → cls71 a = 3 ∨ cls71 b = 3 := by
      decide +kernel
    rcases g71_cut s hT (fun x => cls71 x = 2) (fun a ha b hb h1 h2 hab => by
      rcases hadj a b hab h1 h2 with h | h
      · exact h0 ha h
      · exact h0 hb h) with h | h
    · exact Or.inl (⟨hzero 0 fun x hx hc => by have := h x hx; omega, hzero 1 fun x hx hc => by have := h x hx; omega, hzero 4 fun x hx hc => by have := h x hx; omega, hzero 5 fun x hx hc => by have := h x hx; omega, hzero 6 fun x hx hc => by have := h x hx; omega, hzero 7 fun x hx hc => by have := h x hx; omega⟩)
    · exact Or.inr (hzero 2 fun x hx hc => by have := h x hx; omega)
  have c4 : (s.filter fun x => cls71 x = 4).card = 0 →
      ((s.filter fun x => cls71 x = 5).card = 0 ∧ (s.filter fun x => cls71 x = 6).card = 0 ∧ (s.filter fun x => cls71 x = 7).card = 0) ∨
      ((s.filter fun x => cls71 x = 0).card = 0 ∧ (s.filter fun x => cls71 x = 1).card = 0 ∧ (s.filter fun x => cls71 x = 2).card = 0 ∧ (s.filter fun x => cls71 x = 3).card = 0) := by
    intro h0
    rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff] at h0
    have hadj : ∀ a b, g71.Adj a b → cls71 a < 4 → ¬ cls71 b < 4 → cls71 a = 4 ∨ cls71 b = 4 := by
      decide +kernel
    rcases g71_cut s hT (fun x => cls71 x < 4) (fun a ha b hb h1 h2 hab => by
      rcases hadj a b hab h1 h2 with h | h
      · exact h0 ha h
      · exact h0 hb h) with h | h
    · exact Or.inl (⟨hzero 5 fun x hx hc => by have := h x hx; omega, hzero 6 fun x hx hc => by have := h x hx; omega, hzero 7 fun x hx hc => by have := h x hx; omega⟩)
    · exact Or.inr (⟨hzero 0 fun x hx hc => by have := h x hx; omega, hzero 1 fun x hx hc => by have := h x hx; omega, hzero 2 fun x hx hc => by have := h x hx; omega, hzero 3 fun x hx hc => by have := h x hx; omega⟩)
  have c6 : (s.filter fun x => cls71 x = 6).card = 0 →
      ((s.filter fun x => cls71 x = 0).card = 0 ∧ (s.filter fun x => cls71 x = 1).card = 0 ∧ (s.filter fun x => cls71 x = 2).card = 0 ∧ (s.filter fun x => cls71 x = 3).card = 0 ∧ (s.filter fun x => cls71 x = 4).card = 0 ∧ (s.filter fun x => cls71 x = 5).card = 0) ∨
      ((s.filter fun x => cls71 x = 7).card = 0) := by
    intro h0
    rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff] at h0
    have hadj : ∀ a b, g71.Adj a b → cls71 a = 7 → ¬ cls71 b = 7 → cls71 a = 6 ∨ cls71 b = 6 := by
      decide +kernel
    rcases g71_cut s hT (fun x => cls71 x = 7) (fun a ha b hb h1 h2 hab => by
      rcases hadj a b hab h1 h2 with h | h
      · exact h0 ha h
      · exact h0 hb h) with h | h
    · exact Or.inl (⟨hzero 0 fun x hx hc => by have := h x hx; omega, hzero 1 fun x hx hc => by have := h x hx; omega, hzero 2 fun x hx hc => by have := h x hx; omega, hzero 3 fun x hx hc => by have := h x hx; omega, hzero 4 fun x hx hc => by have := h x hx; omega, hzero 5 fun x hx hc => by have := h x hx; omega⟩)
    · exact Or.inr (hzero 7 fun x hx hc => by have := h x hx; omega)
  have hmem : ∀ p, 0 < (s.filter fun x => cls71 x = p).card → ∃ x ∈ s, cls71 x = p := by
    intro p hp
    obtain ⟨x, hx⟩ := Finset.card_pos.mp hp
    exact ⟨x, (Finset.mem_filter.mp hx).1, (Finset.mem_filter.mp hx).2⟩
  -- the triangle `4 9 10`
  have t : ¬ (0 < (s.filter fun x => cls71 x = 1).card ∧ 0 < (s.filter fun x => cls71 x = 3).card ∧
      0 < (s.filter fun x => cls71 x = 4).card) := by
    rintro ⟨h1, h3, h4⟩
    obtain ⟨a, ha, ha'⟩ := hmem 1 h1
    obtain ⟨b, hb, hb'⟩ := hmem 3 h3
    obtain ⟨c, hc, hc'⟩ := hmem 4 h4
    have e1 : ∀ x, cls71 x = 1 → x = 4 := by decide +kernel
    have e3 : ∀ x, cls71 x = 3 → x = 9 := by decide +kernel
    have e4 : ∀ x, cls71 x = 4 → x = 10 := by decide +kernel
    rw [e1 a ha'] at ha
    rw [e3 b hb'] at hb
    rw [e4 c hc'] at hc
    refine not_isAcyclic_induce_of_cycle (G := g71) (s := (s : Set (Fin 27))) [4, 9, 10]
      (by decide) (by decide) ?_ (by decide +kernel) hT.isAcyclic
    intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl <;> assumption
  -- the vertices `10` and `11` keep at most one common neighbour
  have q : 0 < (s.filter fun x => cls71 x = 4).card → 0 < (s.filter fun x => cls71 x = 6).card →
      (s.filter fun x => cls71 x = 5).card ≤ 1 := by
    intro h4 h6
    by_contra hn
    push Not at hn
    obtain ⟨u, hu, hu'⟩ := hmem 4 h4
    obtain ⟨v, hv, hv'⟩ := hmem 6 h6
    obtain ⟨a, ha, b, hb, hab⟩ := Finset.one_lt_card.mp hn
    rw [Finset.mem_filter] at ha hb
    have key : ∀ u v x : Fin 27, cls71 u = 4 → cls71 v = 6 → cls71 x = 5 →
        g71.Adj u x ∧ g71.Adj x v := by decide +kernel
    have hne : u ≠ v := fun h => by rw [h] at hu'; omega
    exact not_isAcyclic_induce_of_square (s := (s : Set (Fin 27))) u a v b hu ha.1 hv hb.1
      hne hab (key u v a hu' hv' ha.2).1 (key u v a hu' hv' ha.2).2
      (key u v b hu' hv' hb.2).2.symm (key u v b hu' hv' hb.2).1.symm hT.isAcyclic
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add] at hsum
  clear hsize hzero hmem
  omega

/-- The distance table of the counterexample. -/
def d71 : Fin 27 → Fin 27 → ℕ :=
    ![![0, 1, 2, 3, 4, 9, 8, 7, 6, 5, 5, 7, 6, 6, 6, 6, 6, 6, 6, 8, 8, 8, 8, 8, 8, 8, 8], ![1, 0,
    1, 2, 3, 8, 7, 6, 5, 4, 4, 6, 5, 5, 5, 5, 5, 5, 5, 7, 7, 7, 7, 7, 7, 7, 7], ![2, 1, 0, 1, 2,
    7, 6, 5, 4, 3, 3, 5, 4, 4, 4, 4, 4, 4, 4, 6, 6, 6, 6, 6, 6, 6, 6], ![3, 2, 1, 0, 1, 6, 5, 4,
    3, 2, 2, 4, 3, 3, 3, 3, 3, 3, 3, 5, 5, 5, 5, 5, 5, 5, 5], ![4, 3, 2, 1, 0, 5, 4, 3, 2, 1, 1,
    3, 2, 2, 2, 2, 2, 2, 2, 4, 4, 4, 4, 4, 4, 4, 4], ![9, 8, 7, 6, 5, 0, 1, 2, 3, 4, 5, 7, 6, 6,
    6, 6, 6, 6, 6, 8, 8, 8, 8, 8, 8, 8, 8], ![8, 7, 6, 5, 4, 1, 0, 1, 2, 3, 4, 6, 5, 5, 5, 5, 5,
    5, 5, 7, 7, 7, 7, 7, 7, 7, 7], ![7, 6, 5, 4, 3, 2, 1, 0, 1, 2, 3, 5, 4, 4, 4, 4, 4, 4, 4, 6,
    6, 6, 6, 6, 6, 6, 6], ![6, 5, 4, 3, 2, 3, 2, 1, 0, 1, 2, 4, 3, 3, 3, 3, 3, 3, 3, 5, 5, 5, 5,
    5, 5, 5, 5], ![5, 4, 3, 2, 1, 4, 3, 2, 1, 0, 1, 3, 2, 2, 2, 2, 2, 2, 2, 4, 4, 4, 4, 4, 4, 4,
    4], ![5, 4, 3, 2, 1, 5, 4, 3, 2, 1, 0, 2, 1, 1, 1, 1, 1, 1, 1, 3, 3, 3, 3, 3, 3, 3, 3], ![7,
    6, 5, 4, 3, 7, 6, 5, 4, 3, 2, 0, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1], ![6, 5, 4, 3,
    2, 6, 5, 4, 3, 2, 1, 1, 0, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2], ![6, 5, 4, 3, 2, 6, 5,
    4, 3, 2, 1, 1, 2, 0, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2], ![6, 5, 4, 3, 2, 6, 5, 4, 3, 2,
    1, 1, 2, 2, 0, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2], ![6, 5, 4, 3, 2, 6, 5, 4, 3, 2, 1, 1, 2,
    2, 2, 0, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2], ![6, 5, 4, 3, 2, 6, 5, 4, 3, 2, 1, 1, 2, 2, 2, 2,
    0, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2], ![6, 5, 4, 3, 2, 6, 5, 4, 3, 2, 1, 1, 2, 2, 2, 2, 2, 0, 2,
    2, 2, 2, 2, 2, 2, 2, 2], ![6, 5, 4, 3, 2, 6, 5, 4, 3, 2, 1, 1, 2, 2, 2, 2, 2, 2, 0, 2, 2, 2,
    2, 2, 2, 2, 2], ![8, 7, 6, 5, 4, 8, 7, 6, 5, 4, 3, 1, 2, 2, 2, 2, 2, 2, 2, 0, 2, 2, 2, 2, 2,
    2, 2], ![8, 7, 6, 5, 4, 8, 7, 6, 5, 4, 3, 1, 2, 2, 2, 2, 2, 2, 2, 2, 0, 2, 2, 2, 2, 2, 2],
    ![8, 7, 6, 5, 4, 8, 7, 6, 5, 4, 3, 1, 2, 2, 2, 2, 2, 2, 2, 2, 2, 0, 2, 2, 2, 2, 2], ![8, 7, 6,
    5, 4, 8, 7, 6, 5, 4, 3, 1, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 0, 2, 2, 2, 2], ![8, 7, 6, 5, 4, 8,
    7, 6, 5, 4, 3, 1, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 0, 2, 2, 2], ![8, 7, 6, 5, 4, 8, 7, 6, 5,
    4, 3, 1, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 0, 2, 2], ![8, 7, 6, 5, 4, 8, 7, 6, 5, 4, 3, 1,
    2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 0, 2], ![8, 7, 6, 5, 4, 8, 7, 6, 5, 4, 3, 1, 2, 2, 2,
    2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 0]]

lemma g71_dist (u v : Fin 27) : g71.dist u v = d71 u v :=
  dist_eq_of_table d71 (by decide +kernel) (by decide +kernel) (by decide +kernel) u v

lemma g71_periphery (v : Fin 27) :
    v ∈ g71.maxEccentricityVertices ↔ v ∈ ({0, 5} : Finset (Fin 27)) := by
  rw [mem_maxEccentricityVertices_iff_table g71_connected d71 g71_dist 9 (by decide +kernel)]
  revert v
  decide +kernel

lemma g71_lam : 15 ≤ indepNeighborsCard g71 11 :=
  le_trans (by decide +kernel) (le_indepNeighborsCard (G := g71) 11
    (Finset.univ.filter fun v => 12 ≤ v.val) (by decide +kernel) (by decide +kernel))

open scoped Classical in
/-- WOWII 71 fails: the average distance from the periphery `{0, 5}` is `163/26`, `λ(11) ≥ 15` and
the largest induced tree has at most `16` vertices, while the bound is `17`. -/
theorem conjecture71 :
    ¬ ∀ (α : Type) [Fintype α] [DecidableEq α] (G : SimpleGraph α) [DecidableRel G.Adj],
      G.Connected →
      let B := Finset.univ.filter fun v => v ∈ G.maxEccentricityVertices
      let PB := (B ×ˢ Finset.univ).filter fun p => 0 < G.dist p.1 p.2
      let avgB := (∑ p ∈ PB, (G.dist p.1 p.2 : ℝ)) / PB.card
      ∀ v, ⌊avgB / 3⌋ + indepNeighborsCard G v ≤ (G.largestInducedTreeSize : ℤ) := by
  intro h
  have key2 : ∀ S N : ℕ, S = 326 → N = 52 →
      ¬ (⌊(S : ℝ) / N / 3⌋ + indepNeighborsCard g71 11 ≤ (g71.largestInducedTreeSize : ℤ)) := by
    rintro S N rfl rfl hle
    have h2 : (2 : ℤ) ≤ ⌊((326 : ℕ) : ℝ) / (52 : ℕ) / 3⌋ := Int.le_floor.mpr (by norm_num)
    have := g71_tree
    have := g71_lam
    omega
  have key : ∀ B : Finset (Fin 27), B = {0, 5} →
      ¬ (let PB := (B ×ˢ Finset.univ).filter fun p => 0 < g71.dist p.1 p.2
        let avgB := (∑ p ∈ PB, (g71.dist p.1 p.2 : ℝ)) / PB.card
        ∀ v, ⌊avgB / 3⌋ + indepNeighborsCard g71 v ≤ (g71.largestInducedTreeSize : ℤ)) := by
    rintro B rfl hle
    have hle := hle 11
    simp only [g71_dist] at hle
    rw [← Nat.cast_sum] at hle
    exact key2 _ _ (by decide +kernel) (by decide +kernel) hle
  refine key _ ?_ (h (Fin 27) g71 g71_connected)
  ext v
  rw [Finset.mem_filter, g71_periphery]
  exact and_iff_right (Finset.mem_univ v)

end WowiiRefutations.C71
