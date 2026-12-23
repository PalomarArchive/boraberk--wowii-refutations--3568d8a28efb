/-
Copyright 2026 Bora Berk Akdeniz.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import WowiiRefutations.Helpers

/-! Refutation of WOWII 312. -/

@[expose] public section

namespace WowiiRefutations.C312

open SimpleGraph WOWIIRefute

/-- The `15`-vertex counterexample to WOWII 312. -/
abbrev g312 : SimpleGraph (Fin 15) := edgeGraph 15
    [(0, 1), (0, 2), (0, 3), (0, 4), (1, 2), (1, 3), (1, 4), (2, 3), (2, 4), (3, 4), (0, 5), (1,
    6), (2, 7), (3, 8), (4, 9), (5, 10), (6, 11), (7, 12), (8, 13), (9, 14)]

lemma g312_connected : g312.Connected :=
  connected_of_parent 0
    ![0, 0, 0, 0, 0, 0, 1, 2, 3, 4, 5, 6, 7, 8, 9]
    ![0, 1, 1, 1, 1, 1, 2, 2, 2, 2, 2, 3, 3, 3, 3] (by decide +kernel)

lemma g312_gt : 10 ≤ g312.totalDominationNumber :=
  le_trans (by decide) (le_totalDominationNumber (G := g312)
    (Finset.univ.filter fun v => 5 ≤ v.val) (Finset.univ.filter fun v => v.val < 10)
    (by decide +kernel) (by decide +kernel))

lemma g312_indep : g312.indepNum ≤ 6 :=
  indepNum_le_of_cover 6 ![0, 0, 0, 0, 0, 1, 2, 3, 4, 5, 1, 2, 3, 4, 5] (by decide +kernel)

/-- WOWII 312 fails: the total domination number is at least `10`, the largest even degree is `2`
and the independence number is at most `6`. -/
theorem conjecture312 :
    ¬ ∀ (α : Type) [Fintype α] [DecidableEq α] (G : SimpleGraph α) [DecidableRel G.Adj],
      G.Connected → 2 < Fintype.card α →
      (∃ v, Even (G.degree v)) →
      G.totalDominationNumber ≤
        (Finset.univ.filter fun v => Even (G.degree v)).sup (fun v => G.degree v) + G.indepNum := by
  intro h
  have key : ∀ s : ℕ, s = 2 → ¬ (g312.totalDominationNumber ≤ s + g312.indepNum) := by
    rintro s rfl hle
    have := g312_gt
    have := g312_indep
    omega
  exact key _ (by decide +kernel) (h (Fin 15) g312 g312_connected (by decide) ⟨5, by decide +kernel⟩)

end WowiiRefutations.C312
