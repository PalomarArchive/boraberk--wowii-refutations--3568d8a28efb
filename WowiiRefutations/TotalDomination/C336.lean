/-
Copyright 2026 Bora Berk Akdeniz.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import WowiiRefutations.Helpers

/-! Refutation of WOWII 336. -/

@[expose] public section

namespace WowiiRefutations.C336

open SimpleGraph WOWIIRefute

/-- The tree of WOWII 336: `r = 0` with neighbours `1, 2, 3`; `4` at `1` with `5, 6`;
`7` at `5` and `8` at `6`, each with two leaves; `13` at `2` and `17` at `3`, each with a leaf and a
pendant path of length `2`. -/
abbrev t336 : SimpleGraph (Fin 21) := edgeGraph 21
    [(0, 1), (0, 2), (0, 3), (1, 4), (4, 5), (4, 6), (5, 7), (6, 8), (7, 9), (7, 10), (8, 11),
     (8, 12), (2, 13), (13, 14), (13, 15), (15, 16), (3, 17), (17, 18), (17, 19), (19, 20)]

lemma t336_tree : t336.IsTree :=
  isTree_of_parent 0 ![0, 0, 0, 0, 1, 4, 4, 5, 6, 7, 7, 8, 8, 2, 13, 13, 15, 3, 17, 17, 19]
    ![0, 1, 1, 1, 2, 3, 3, 4, 4, 5, 5, 5, 5, 2, 3, 3, 4, 2, 3, 3, 4] (by decide)
    (by decide +kernel)

open scoped Classical in
/-- WOWII 336 fails: the total domination number is `10` (an open packing of `10` vertices), while
`isolates(⟨S⟩) = 2`, `γ ≤ 7` and no edge joins two vertices of equal degree. -/
theorem conjecture336 :
    ¬ ∀ (α : Type) [Fintype α] [DecidableEq α] (G : SimpleGraph α) [DecidableRel G.Adj],
      G.IsTree → 2 < Fintype.card α →
      let S := Finset.univ.filter fun v => ∃ u, G.Adj v u ∧ G.degree u = 1
      let EB := G.edgeFinset.filter fun e => ∀ u ∈ e, ∀ v ∈ e, G.degree u = G.degree v
      G.totalDominationNumber ≤
        (S.filter fun v => ∀ u ∈ S, ¬ G.Adj v u).card + G.dominationNumber + EB.card := by
  intro h
  have hgt : 10 ≤ t336.totalDominationNumber :=
    (by decide : 10 ≤ ({0, 1, 7, 8, 9, 11, 14, 16, 18, 20} : Finset (Fin 21)).card).trans
      (le_totalDominationNumber _ {0, 1, 5, 6, 7, 8, 13, 15, 17, 19} (by decide +kernel)
        (by decide +kernel))
  have hg : t336.dominationNumber ≤ 7 :=
    (dominationNumber_le ({1, 7, 8, 13, 15, 17, 19} : Finset (Fin 21)) (by decide +kernel)).trans
      (by decide)
  have key : ∀ I g E : ℕ, I = 2 → g ≤ 7 → E = 0 →
      ¬ (t336.totalDominationNumber ≤ I + g + E) := by
    intro I g E hI hg' hE hle
    omega
  exact key _ _ _ (by decide +kernel) hg (by decide +kernel)
    (h (Fin 21) t336 t336_tree (by decide))

end WowiiRefutations.C336
