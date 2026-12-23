/-
Copyright 2026 Bora Berk Akdeniz.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import WowiiRefutations.Helpers

/-! Refutation of WOWII 75. -/

@[expose] public section

namespace WowiiRefutations.C75

open SimpleGraph WOWIIRefute

/-- The `23`-vertex counterexample to WOWII 75: every vertex from `6` on is joined to two
consecutive vertices of `0, …, 5`. -/
abbrev g75 : SimpleGraph (Fin 23) := edgeGraph 23
    [(0, 6), (1, 6), (0, 7), (1, 7), (1, 8), (2, 8), (1, 9), (2, 9), (1, 10), (2, 10), (1, 11),
    (2, 11), (2, 12), (3, 12), (2, 13), (3, 13), (2, 14), (3, 14), (2, 15), (3, 15), (2, 16), (3,
    16), (3, 17), (4, 17), (3, 18), (4, 18), (3, 19), (4, 19), (3, 20), (4, 20), (4, 21), (5, 21),
    (4, 22), (5, 22)]

lemma g75_connected : g75.Connected :=
  connected_of_parent 0
    ![0, 6, 8, 12, 17, 21, 0, 0, 1, 1, 1, 1, 2, 2, 2, 2, 2, 3, 3, 3, 3, 4, 4]
    ![0, 2, 4, 6, 8, 10, 1, 1, 3, 3, 3, 3, 5, 5, 5, 5, 5, 7, 7, 7, 7, 9, 9] (by decide +kernel)

/-- The position along the chain: `2 i` for the hub `i`, `2 i + 1` between the hubs `i` and `i + 1`. -/
def pos75 : Fin 23 → ℕ :=
    ![0, 2, 4, 6, 8, 10, 1, 1, 3, 3, 3, 3, 5, 5, 5, 5, 5, 7, 7, 7, 7, 9, 9]

/-- An induced tree `s` lies on one side of a vertex set that separates `P` from the rest. -/
lemma g75_cut (s : Finset (Fin 23)) (hT : (g75.induce (s : Set (Fin 23))).IsTree)
    (P : Fin 23 → Prop) [DecidablePred P]
    (h : ∀ a ∈ s, ∀ b ∈ s, P a → ¬ P b → ¬ g75.Adj a b) :
    (∀ x ∈ s, P x) ∨ ∀ x ∈ s, ¬ P x := by
  by_contra hn
  push Not at hn
  obtain ⟨⟨y, hy, hyP⟩, x, hx, hxP⟩ := hn
  exact not_connected_induce_of_cut (G := g75) (s := s) (s.filter P)
    ⟨x, Finset.mem_filter.mpr ⟨hx, hxP⟩, hx⟩
    ⟨y, hy, fun h' => hyP (Finset.mem_filter.mp h').2⟩
    (fun a ha b hb hbt => h a (Finset.mem_filter.mp ha).1 b hb (Finset.mem_filter.mp ha).2
      fun hP => hbt (Finset.mem_filter.mpr ⟨hb, hP⟩)) hT.connected

lemma g75_tree : g75.largestInducedTreeSize ≤ 11 := by
  unfold largestInducedTreeSize
  apply csSup_le'
  rintro n ⟨s, rfl, hT⟩
  have hsum : s.card = ∑ p ∈ Finset.range 11, (s.filter fun x => pos75 x = p).card :=
    Finset.card_eq_sum_card_fiberwise fun x _ => Finset.mem_coe.mpr (Finset.mem_range.mpr
      ((by decide +kernel : ∀ x, pos75 x < 11) x))
  have hsize : ∀ p, (s.filter fun x => pos75 x = p).card ≤
      (Finset.univ.filter fun x => pos75 x = p).card := fun p =>
    Finset.card_le_card (Finset.filter_subset_filter _ (Finset.subset_univ s))
  have hzero : ∀ p, (∀ x ∈ s, pos75 x ≠ p) → (s.filter fun x => pos75 x = p).card = 0 :=
    fun p hp => by rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]; exact hp
  -- a missing hub puts the whole tree on one side
  have hcut : ∀ k : Fin 6, (s.filter fun x => pos75 x = 2 * k.val).card = 0 →
      (∀ p, p < 2 * k.val → (s.filter fun x => pos75 x = p).card = 0) ∨
      (∀ p, 2 * k.val < p → (s.filter fun x => pos75 x = p).card = 0) := by
    intro k hk
    rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff] at hk
    have hadj : ∀ a b, g75.Adj a b → pos75 b = pos75 a + 1 ∨ pos75 a = pos75 b + 1 := by
      decide +kernel
    rcases g75_cut s hT (fun x => pos75 x < 2 * k.val) (fun a ha b hb h1 h2 hab => by
      have := hk ha
      have := hk hb
      rcases hadj a b hab with h | h <;> omega) with h | h
    · exact Or.inr fun p hp => hzero p fun x hx => by have := h x hx; omega
    · exact Or.inl fun p hp => hzero p fun x hx => by have := h x hx; omega
  -- two consecutive hubs keep at most one common neighbour
  have hone : ∀ i : Fin 5, 0 < (s.filter fun x => pos75 x = 2 * i.val).card →
      0 < (s.filter fun x => pos75 x = 2 * i.val + 2).card →
      (s.filter fun x => pos75 x = 2 * i.val + 1).card ≤ 1 := by
    intro i h1 h2
    by_contra hn
    push Not at hn
    obtain ⟨u, hu⟩ := Finset.card_pos.mp h1
    obtain ⟨v, hv⟩ := Finset.card_pos.mp h2
    obtain ⟨a, ha, b, hb, hab⟩ := Finset.one_lt_card.mp hn
    rw [Finset.mem_filter] at hu hv ha hb
    have key : ∀ i : Fin 5, ∀ u v x : Fin 23, pos75 u = 2 * i.val → pos75 v = 2 * i.val + 2 →
        pos75 x = 2 * i.val + 1 → g75.Adj u x ∧ g75.Adj x v := by decide +kernel
    have hne : ∀ x y : Fin 23, pos75 x ≠ pos75 y → x ≠ y := fun x y h h' => h (h' ▸ rfl)
    exact not_isAcyclic_induce_of_square (s := (s : Set (Fin 23))) u a v b hu.1 ha.1 hv.1 hb.1
      (hne _ _ (by omega)) hab (key i u v a hu.2 hv.2 ha.2).1 (key i u v a hu.2 hv.2 ha.2).2
      (key i u v b hu.2 hv.2 hb.2).2.symm (key i u v b hu.2 hv.2 hb.2).1.symm hT.isAcyclic
  -- name the counts and add up
  have H : ∀ f : ℕ → ℕ, (∀ k : Fin 6, f (2 * k.val) = 0 →
      (∀ p, p < 2 * k.val → f p = 0) ∨ (∀ p, 2 * k.val < p → f p = 0)) →
      (∀ i : Fin 5, 0 < f (2 * i.val) → 0 < f (2 * i.val + 2) → f (2 * i.val + 1) ≤ 1) →
      (∀ p, f p ≤ (Finset.univ.filter fun x => pos75 x = p).card) →
      ∑ p ∈ Finset.range 11, f p ≤ 11 := by
    intro f hc ho hf
    have hcut' : ∀ k : Fin 6, f (2 * k.val) = 0 →
        (∀ p ∈ Finset.range 11, p < 2 * k.val → f p = 0) ∨
        (∀ p ∈ Finset.range 11, 2 * k.val < p → f p = 0) := fun k hk =>
      (hc k hk).imp (fun h p _ => h p) (fun h p _ => h p)
    have b0 : f 0 ≤ 1 := (hf 0).trans (by decide +kernel)
    have b1 : f 1 ≤ 2 := (hf 1).trans (by decide +kernel)
    have b2 : f 2 ≤ 1 := (hf 2).trans (by decide +kernel)
    have b3 : f 3 ≤ 4 := (hf 3).trans (by decide +kernel)
    have b4 : f 4 ≤ 1 := (hf 4).trans (by decide +kernel)
    have b5 : f 5 ≤ 5 := (hf 5).trans (by decide +kernel)
    have b6 : f 6 ≤ 1 := (hf 6).trans (by decide +kernel)
    have b7 : f 7 ≤ 4 := (hf 7).trans (by decide +kernel)
    have b8 : f 8 ≤ 1 := (hf 8).trans (by decide +kernel)
    have b9 : f 9 ≤ 2 := (hf 9).trans (by decide +kernel)
    have b10 : f 10 ≤ 1 := (hf 10).trans (by decide +kernel)
    have o0 : 0 < f 0 → 0 < f 2 → f 1 ≤ 1 := ho 0
    have o1 : 0 < f 2 → 0 < f 4 → f 3 ≤ 1 := ho 1
    have o2 : 0 < f 4 → 0 < f 6 → f 5 ≤ 1 := ho 2
    have o3 : 0 < f 6 → 0 < f 8 → f 7 ≤ 1 := ho 3
    have o4 : 0 < f 8 → 0 < f 10 → f 9 ≤ 1 := ho 4
    have c0 : f 0 = 0 → (True) ∨
        (f 1 = 0 ∧ f 2 = 0 ∧ f 3 = 0 ∧ f 4 = 0 ∧ f 5 = 0 ∧ f 6 = 0 ∧ f 7 = 0 ∧ f 8 = 0 ∧ f 9 = 0 ∧ f 10 = 0) := fun h =>
      (hc 0 h).imp (fun h => trivial) (fun h => by refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> exact h _ (by decide))
    have c1 : f 2 = 0 → (f 0 = 0 ∧ f 1 = 0) ∨
        (f 3 = 0 ∧ f 4 = 0 ∧ f 5 = 0 ∧ f 6 = 0 ∧ f 7 = 0 ∧ f 8 = 0 ∧ f 9 = 0 ∧ f 10 = 0) := fun h =>
      (hc 1 h).imp (fun h => by refine ⟨?_, ?_⟩ <;> exact h _ (by decide)) (fun h => by refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> exact h _ (by decide))
    have c2 : f 4 = 0 → (f 0 = 0 ∧ f 1 = 0 ∧ f 2 = 0 ∧ f 3 = 0) ∨
        (f 5 = 0 ∧ f 6 = 0 ∧ f 7 = 0 ∧ f 8 = 0 ∧ f 9 = 0 ∧ f 10 = 0) := fun h =>
      (hc 2 h).imp (fun h => by refine ⟨?_, ?_, ?_, ?_⟩ <;> exact h _ (by decide)) (fun h => by refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> exact h _ (by decide))
    have c3 : f 6 = 0 → (f 0 = 0 ∧ f 1 = 0 ∧ f 2 = 0 ∧ f 3 = 0 ∧ f 4 = 0 ∧ f 5 = 0) ∨
        (f 7 = 0 ∧ f 8 = 0 ∧ f 9 = 0 ∧ f 10 = 0) := fun h =>
      (hc 3 h).imp (fun h => by refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> exact h _ (by decide)) (fun h => by refine ⟨?_, ?_, ?_, ?_⟩ <;> exact h _ (by decide))
    have c4 : f 8 = 0 → (f 0 = 0 ∧ f 1 = 0 ∧ f 2 = 0 ∧ f 3 = 0 ∧ f 4 = 0 ∧ f 5 = 0 ∧ f 6 = 0 ∧ f 7 = 0) ∨
        (f 9 = 0 ∧ f 10 = 0) := fun h =>
      (hc 4 h).imp (fun h => by refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> exact h _ (by decide)) (fun h => by refine ⟨?_, ?_⟩ <;> exact h _ (by decide))
    have c5 : f 10 = 0 → (f 0 = 0 ∧ f 1 = 0 ∧ f 2 = 0 ∧ f 3 = 0 ∧ f 4 = 0 ∧ f 5 = 0 ∧ f 6 = 0 ∧ f 7 = 0 ∧ f 8 = 0 ∧ f 9 = 0) ∨
        (True) := fun h =>
      (hc 5 h).imp (fun h => by refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> exact h _ (by decide)) (fun h => trivial)
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
    omega
  rw [hsum]
  exact H (fun p => (s.filter fun x => pos75 x = p).card) hcut hone hsize

lemma g75_bip : 23 ≤ g75.largestInducedBipartiteSubgraphSize :=
  le_trans (by decide) (le_largestInducedBipartiteSubgraphSize (G := g75) Finset.univ
    (fun v => if v.val < 6 then 0 else 1) (by decide +kernel))

open scoped Classical in
/-- WOWII 75 fails: the graph is bipartite with `23` vertices, the average degree is `68/23`, and
the largest induced tree has at most `11` vertices, while the bound is `23/2`. -/
theorem conjecture75 :
    ¬ ∀ (α : Type) [Fintype α] [DecidableEq α] [Nontrivial α]
      (G : SimpleGraph α) [DecidableRel G.Adj],
      G.Connected →
      let degAvg := (∑ v, (G.degree v : ℝ)) / Fintype.card α
      G.b / (⌊degAvg⌋ : ℝ) ≤ G.largestInducedTreeSize := by
  intro h
  have key : ∀ S : ℕ, S = 68 →
      ¬ (g75.b / (⌊(S : ℝ) / (23 : ℕ)⌋ : ℝ) ≤ g75.largestInducedTreeSize) := by
    rintro S rfl hle
    have hf : ⌊((68 : ℕ) : ℝ) / (23 : ℕ)⌋ = 2 := by
      rw [Int.floor_eq_iff]
      norm_num
    have hb : (23 : ℝ) ≤ g75.b := by
      rw [SimpleGraph.b]
      exact_mod_cast g75_bip
    have ht : (g75.largestInducedTreeSize : ℝ) ≤ 11 := by exact_mod_cast g75_tree
    rw [hf] at hle
    push_cast at hle
    linarith
  have h1 := h (Fin 23) g75 g75_connected
  simp only [Fintype.card_fin] at h1
  rw [← Nat.cast_sum] at h1
  exact key _ (by decide +kernel) h1

end WowiiRefutations.C75
