/-
Copyright 2026 Bora Berk Akdeniz.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import WowiiRefutations.Helpers

/-! Refutation of WOWII 53. -/

@[expose] public section

namespace WowiiRefutations.C53

open SimpleGraph WOWIIRefute

/-- The `10`-vertex counterexample to WOWII 53. -/
abbrev g53 : SimpleGraph (Fin 10) := edgeGraph 10
    [(0, 5), (0, 7), (0, 8), (0, 9), (1, 6), (1, 8), (2, 8), (3, 9), (4, 9), (5, 7), (5, 9), (6,
    8), (7, 9)]

lemma g53_connected : g53.Connected :=
  connected_of_parent 0 ![0, 8, 8, 9, 9, 0, 8, 0, 0, 0]
    ![0, 2, 2, 2, 2, 1, 2, 1, 1, 1] (by decide)

lemma g53_forest : g53.largestInducedForestSize ≤ 7 :=
  largestInducedForestSize_le 7
    [[0, 5, 7], [1, 6, 8], [0, 5, 9], [0, 7, 9], [5, 7, 9]]
    (by decide) (by decide +kernel)

open scoped Classical in
/-- WOWII 53 fails: the only most frequent degree of the complement is `8`, the average degree is
`13/5` and the largest induced forest has `7` vertices; the bound is `8`. -/
theorem conjecture53 :
    ¬ ∀ (α : Type) [Fintype α] [DecidableEq α] [Nontrivial α]
      (G : SimpleGraph α) [DecidableRel G.Adj],
      G.Connected →
      let cnt := fun d => (Finset.univ.filter fun v => Gᶜ.degree v = d).card
      let avg := (∑ v, (G.degree v : ℝ)) / Fintype.card α
      ∃ d, (∀ e, cnt e ≤ cnt d) ∧ 2 * ⌈(d : ℝ) / avg⌉ ≤ (G.largestInducedForestSize : ℤ) := by
  intro h
  have key : ∀ S : ℕ, S = 26 →
      ¬ (2 * ⌈((8 : ℕ) : ℝ) / ((S : ℝ) / (10 : ℕ))⌉ ≤ (g53.largestInducedForestSize : ℤ)) := by
    rintro S rfl hle
    have hc : ((3 : ℤ) : ℝ) < ((8 : ℕ) : ℝ) / (((26 : ℕ) : ℝ) / (10 : ℕ)) := by norm_num
    have := Int.lt_ceil.mpr hc
    have := g53_forest
    omega
  obtain ⟨d, hd1, hd2⟩ := h (Fin 10) g53 g53_connected
  have hd : d = 8 := by
    have h8 : ∀ v, (Finset.univ.filter fun u => g53ᶜ.degree u = 8).card ≤
        (Finset.univ.filter fun u => g53ᶜ.degree u = g53ᶜ.degree v).card →
        g53ᶜ.degree v = 8 := by decide +kernel
    have h1 : (Finset.univ.filter fun u => g53ᶜ.degree u = 8).card ≤
        (Finset.univ.filter fun u => g53ᶜ.degree u = d).card := hd1 8
    have hpos : 0 < (Finset.univ.filter fun u => g53ᶜ.degree u = 8).card := by decide +kernel
    obtain ⟨v, hv⟩ := Finset.card_pos.mp (hpos.trans_le h1)
    have hv' : g53ᶜ.degree v = d := (Finset.mem_filter.mp hv).2
    rw [← hv'] at h1 ⊢
    exact h8 v h1
  subst hd
  simp only [Fintype.card_fin] at hd2
  rw [← Nat.cast_sum] at hd2
  exact key _ (by decide +kernel) hd2

end WowiiRefutations.C53
