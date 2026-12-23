/-
Copyright 2026 Bora Berk Akdeniz.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import WowiiRefutations.Helpers

/-! Refutation of WOWII 311. -/

@[expose] public section

namespace WowiiRefutations.C311

open SimpleGraph WOWIIRefute

/-- The `13`-vertex counterexample to WOWII 311. -/
abbrev g311 : SimpleGraph (Fin 13) := edgeGraph 13
    [(0, 1), (0, 5), (0, 9), (1, 2), (1, 3), (1, 4), (2, 3), (2, 4), (3, 4), (5, 6), (5, 7), (5,
    8), (6, 7), (6, 8), (7, 8), (9, 10), (9, 11), (9, 12), (10, 11), (10, 12), (11, 12)]

lemma g311_connected : g311.Connected :=
  connected_of_parent 0
    ![0, 0, 1, 1, 1, 0, 5, 5, 5, 0, 9, 9, 9]
    ![0, 1, 2, 2, 2, 1, 2, 2, 2, 1, 2, 2, 2] (by decide +kernel)

lemma g311_gt : 3 < g311.totalDominationNumber :=
  lt_totalDominationNumber 3 (by decide) Finset.univ (by decide +kernel) fun s hs => by
    have key : ∀ a b c : Fin 13, ∃ v, ¬ g311.Adj v a ∧ ¬ g311.Adj v b ∧ ¬ g311.Adj v c := by
      decide +kernel
    obtain ⟨a, b, c, -, -, -, rfl⟩ := Finset.card_eq_three.mp (Finset.mem_powersetCard.mp hs).2
    obtain ⟨v, h1, h2, h3⟩ := key a b c
    exact ⟨v, by simp [h1, h2, h3]⟩

lemma g311_radius : g311.radius = 2 := by
  rw [radius_eq_computable _ g311_connected]
  exact_mod_cast (by decide +kernel : computable_radius g311 = 2)

/-- WOWII 311 fails: the total domination number is at least `4`, the radius is `2` and only the
vertex `0` lies in no `K₄`. -/
theorem conjecture311 :
    ¬ ∀ (α : Type) [Fintype α] [DecidableEq α] (G : SimpleGraph α) [DecidableRel G.Adj],
      G.Connected → 2 < Fintype.card α →
      let K : α → ℕ := fun v => ((G.cliqueFinset 4).filter fun s => v ∈ s).card
      let M := Finset.univ.filter fun v => ∀ w, K v ≤ K w
      (G.totalDominationNumber : ℕ∞) ≤ G.radius + M.card := by
  intro h
  have h1 := h (Fin 13) g311 g311_connected (by decide)
  have h0 : ((g311.cliqueFinset 4).filter fun s => (0 : Fin 13) ∈ s).card = 0 := by
    rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro s hs h0s
    have hs' := mem_cliqueFinset_iff.mp hs
    have hc : 1 < (s.erase 0).card := by
      rw [Finset.card_erase_of_mem h0s, hs'.card_eq]
      norm_num
    obtain ⟨a, ha, b, hb, hab⟩ := Finset.one_lt_card.mp hc
    rw [Finset.mem_erase] at ha hb
    have hn : ∀ a b : Fin 13, g311.Adj 0 a → g311.Adj 0 b → ¬ g311.Adj a b := by decide +kernel
    exact hn a b (hs'.isClique h0s ha.2 (Ne.symm ha.1)) (hs'.isClique h0s hb.2 (Ne.symm hb.1))
      (hs'.isClique ha.2 hb.2 hab)
  have hpos : ∀ v : Fin 13, v ≠ 0 →
      0 < ((g311.cliqueFinset 4).filter fun s => v ∈ s).card := by
    intro v hv
    have hall : ∀ v : Fin 13, v ≠ 0 → ∃ s ∈ [({1, 2, 3, 4} : Finset (Fin 13)), {5, 6, 7, 8},
        {9, 10, 11, 12}], v ∈ s ∧ s.card = 4 ∧ ∀ a ∈ s, ∀ b ∈ s, a ≠ b → g311.Adj a b := by
      decide +kernel
    obtain ⟨s, -, hvs, h4, hcl⟩ := hall v hv
    exact Finset.card_pos.mpr ⟨s, Finset.mem_filter.mpr ⟨mem_cliqueFinset_iff.mpr
      ⟨fun a ha b hb hab => hcl a ha b hb hab, h4⟩, hvs⟩⟩
  have hM : ∀ M : Finset (Fin 13), (∀ v ∈ M, ∀ w : Fin 13,
      ((g311.cliqueFinset 4).filter fun s => v ∈ s).card ≤
        ((g311.cliqueFinset 4).filter fun s => w ∈ s).card) → M.card ≤ 1 := by
    intro M hMv
    refine le_trans (Finset.card_le_card (t := {0}) ?_) (by decide)
    intro v hv
    have hv' := hMv v hv 0
    rw [Finset.mem_singleton]
    by_contra hne
    have := hpos v hne
    omega
  have key : ∀ m : ℕ, m ≤ 1 → ¬ ((g311.totalDominationNumber : ℕ∞) ≤ g311.radius + m) := by
    intro m hm hle
    rw [g311_radius] at hle
    have hle' : g311.totalDominationNumber ≤ 2 + m := by exact_mod_cast hle
    have := g311_gt
    omega
  refine key _ ?_ h1
  exact hM _ fun v hv => ((@Finset.mem_filter _ _ (_) _ _).mp hv).2

end WowiiRefutations.C311
