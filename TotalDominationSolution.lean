/-
Copyright 2026 The Formal Conjectures Authors and Bora Berk Akdeniz.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import WowiiRefutations.TotalDomination.C283
public import WowiiRefutations.TotalDomination.C286
public import WowiiRefutations.TotalDomination.C289
public import WowiiRefutations.TotalDomination.C292
public import WowiiRefutations.TotalDomination.C293
public import WowiiRefutations.TotalDomination.C300
public import WowiiRefutations.TotalDomination.C303
public import WowiiRefutations.TotalDomination.C311
public import WowiiRefutations.TotalDomination.C312
public import WowiiRefutations.TotalDomination.C313
public import WowiiRefutations.TotalDomination.C336
public import WowiiRefutations.TotalDomination.C339
public import WowiiRefutations.TotalDomination.C358
public import WowiiRefutations.TotalDomination.C359
public import WowiiRefutations.TotalDomination.C368
public import WowiiRefutations.TotalDomination.C374
public import WowiiRefutations.TotalDomination.C375
public import WowiiRefutations.TotalDomination.C378

/-! The proofs of the statements in `TotalDominationChallenge`. -/

@[expose] public section

namespace WrittenOnTheWallII.GraphConjecture283

open SimpleGraph

/-- WOWII Conjecture 283 is false; see the Challenge for the statement in words. -/
theorem conjecture283 :
    ¬ ∀ (α : Type) [Fintype α] [DecidableEq α] (G : SimpleGraph α) [DecidableRel G.Adj],
      G.Connected → 2 < Fintype.card α →
      let A := Finset.univ.filter fun v => G.degree v = G.minDegree
      let NA := Finset.univ.filter fun v => ∃ u ∈ A, G.Adj u v
      (G.totalDominationNumber : ℝ) ≤ NA.card + G.matchingNumber :=
  WowiiRefutations.C283.conjecture283

end WrittenOnTheWallII.GraphConjecture283

namespace WrittenOnTheWallII.GraphConjecture284

open SimpleGraph

/-- WOWII Conjecture 284 is false; see the Challenge for the statement in words. -/
theorem conjecture284 :
    ¬ ∀ (α : Type) [Fintype α] [DecidableEq α] (G : SimpleGraph α) [DecidableRel G.Adj],
      G.Connected → 2 < Fintype.card α →
      let A := Finset.univ.filter fun v => G.degree v = G.minDegree
      (G.totalDominationNumber : ℝ) ≤ A.card + G.matchingNumber :=
  WowiiRefutations.C283.conjecture284

end WrittenOnTheWallII.GraphConjecture284

namespace WrittenOnTheWallII.GraphConjecture286

open SimpleGraph

/-- WOWII Conjecture 286 is false; see the Challenge for the statement in words. -/
theorem conjecture286 :
    ¬ ∀ (α : Type) [Fintype α] [DecidableEq α] (G : SimpleGraph α) [DecidableRel G.Adj],
      G.Connected → 2 < Fintype.card α →
      let T := Finset.univ.sup fun v => numTrianglesAtVertex G v
      (G.totalDominationNumber : ℝ) ≤
        G.matchingNumber + (Finset.univ.filter fun v => numTrianglesAtVertex G v = T).card :=
  WowiiRefutations.C286.conjecture286

end WrittenOnTheWallII.GraphConjecture286

namespace WrittenOnTheWallII.GraphConjecture289

open SimpleGraph

/-- WOWII Conjecture 289 is false; see the Challenge for the statement in words. -/
theorem conjecture289 :
    ¬ ∀ (α : Type) [Fintype α] [DecidableEq α] (G : SimpleGraph α) [DecidableRel G.Adj],
      G.Connected → 2 < Fintype.card α →
      (G.totalDominationNumber : ℤ) ≤ G.pathCoverNumber + ⌈G.b / 2⌉ :=
  WowiiRefutations.C289.conjecture289

end WrittenOnTheWallII.GraphConjecture289

namespace WrittenOnTheWallII.GraphConjecture292

open SimpleGraph

/-- WOWII Conjecture 292 is false; see the Challenge for the statement in words. -/
theorem conjecture292 :
    ¬ ∀ (α : Type) [Fintype α] [DecidableEq α] (G : SimpleGraph α) [DecidableRel G.Adj],
      G.Connected → 2 < Fintype.card α →
      let d := (Finset.univ.val.map fun v => G.degree v).sort (· ≥ ·)
      let k := sInf {i | 0 ∈ havelHakimiStep^[i] d ∨ havelHakimiStep^[i] d = []}
      G.totalDominationNumber ≤ k + G.residue :=
  WowiiRefutations.C292.conjecture292

end WrittenOnTheWallII.GraphConjecture292

namespace WrittenOnTheWallII.GraphConjecture293

open SimpleGraph

/-- WOWII Conjecture 293 is false; see the Challenge for the statement in words. -/
theorem conjecture293 :
    ¬ ∀ (α : Type) [Fintype α] [DecidableEq α] (G : SimpleGraph α) [DecidableRel G.Adj],
      G.Connected → 2 < Fintype.card α →
      G.totalDominationNumber ≤ 2 * G.residue :=
  WowiiRefutations.C293.conjecture293

end WrittenOnTheWallII.GraphConjecture293

namespace WrittenOnTheWallII.GraphConjecture300

open SimpleGraph

/-- WOWII Conjecture 300 is false; see the Challenge for the statement in words. -/
theorem conjecture300 :
    ¬ ∀ (α : Type) [Fintype α] [DecidableEq α] (G : SimpleGraph α) [DecidableRel G.Adj],
      G.Connected → 2 < Fintype.card α →
      let M := Finset.univ.filter fun v =>
        ∀ w, indepNeighborsCard Gᶜ v ≤ indepNeighborsCard Gᶜ w
      (G.totalDominationNumber : ℝ) ≤ (Fintype.card α + M.card) / 2 :=
  WowiiRefutations.C300.conjecture300

end WrittenOnTheWallII.GraphConjecture300

namespace WrittenOnTheWallII.GraphConjecture303

open SimpleGraph

open scoped Classical in
/-- WOWII Conjecture 303 is false; see the Challenge for the statement in words. -/
theorem conjecture303 :
    ¬ ∀ (α : Type) [Fintype α] [DecidableEq α] (G : SimpleGraph α) [DecidableRel G.Adj],
      G.Connected → 2 < Fintype.card α →
      let C := Finset.univ.filter fun v => v ∈ G.center
      let M := Finset.univ.filter fun v =>
        ∀ w, indepNeighborsCard Gᶜ w ≤ indepNeighborsCard Gᶜ v
      (G.totalDominationNumber : ℝ) ≤ (∑ v ∈ C, (G.degree v : ℝ)) / C.card + M.card :=
  WowiiRefutations.C303.conjecture303

end WrittenOnTheWallII.GraphConjecture303

namespace WrittenOnTheWallII.GraphConjecture311

open SimpleGraph

/-- WOWII Conjecture 311 is false; see the Challenge for the statement in words. -/
theorem conjecture311 :
    ¬ ∀ (α : Type) [Fintype α] [DecidableEq α] (G : SimpleGraph α) [DecidableRel G.Adj],
      G.Connected → 2 < Fintype.card α →
      let K : α → ℕ := fun v => ((G.cliqueFinset 4).filter fun s => v ∈ s).card
      let M := Finset.univ.filter fun v => ∀ w, K v ≤ K w
      (G.totalDominationNumber : ℕ∞) ≤ G.radius + M.card :=
  WowiiRefutations.C311.conjecture311

end WrittenOnTheWallII.GraphConjecture311

namespace WrittenOnTheWallII.GraphConjecture312

open SimpleGraph

/-- WOWII Conjecture 312 is false; see the Challenge for the statement in words. -/
theorem conjecture312 :
    ¬ ∀ (α : Type) [Fintype α] [DecidableEq α] (G : SimpleGraph α) [DecidableRel G.Adj],
      G.Connected → 2 < Fintype.card α →
      (∃ v, Even (G.degree v)) →
      G.totalDominationNumber ≤
        (Finset.univ.filter fun v => Even (G.degree v)).sup (fun v => G.degree v) + G.indepNum :=
  WowiiRefutations.C312.conjecture312

end WrittenOnTheWallII.GraphConjecture312

namespace WrittenOnTheWallII.GraphConjecture313

open SimpleGraph

/-- WOWII Conjecture 313 is false; see the Challenge for the statement in words. -/
theorem conjecture313 :
    ¬ ∀ (α : Type) [Fintype α] [DecidableEq α] (G : SimpleGraph α) [DecidableRel G.Adj],
      G.Connected → 2 < Fintype.card α →
      let M := Finset.univ.filter fun v => ∀ w, numTrianglesAtVertex G v ≤ numTrianglesAtVertex G w
      G.totalDominationNumber ≤ G.diam + M.card :=
  WowiiRefutations.C313.conjecture313

end WrittenOnTheWallII.GraphConjecture313

namespace WrittenOnTheWallII.GraphConjecture336

open SimpleGraph

open scoped Classical in
/-- WOWII Conjecture 336 is false; see the Challenge for the statement in words. -/
theorem conjecture336 :
    ¬ ∀ (α : Type) [Fintype α] [DecidableEq α] (G : SimpleGraph α) [DecidableRel G.Adj],
      G.IsTree → 2 < Fintype.card α →
      let S := Finset.univ.filter fun v => ∃ u, G.Adj v u ∧ G.degree u = 1
      let EB := G.edgeFinset.filter fun e => ∀ u ∈ e, ∀ v ∈ e, G.degree u = G.degree v
      G.totalDominationNumber ≤
        (S.filter fun v => ∀ u ∈ S, ¬ G.Adj v u).card + G.dominationNumber + EB.card :=
  WowiiRefutations.C336.conjecture336

end WrittenOnTheWallII.GraphConjecture336

namespace WrittenOnTheWallII.GraphConjecture339

open SimpleGraph

open scoped Classical in
/-- WOWII Conjecture 339 is false; see the Challenge for the statement in words. -/
theorem conjecture339 :
    ¬ ∀ (α : Type) [Fintype α] [DecidableEq α] (G : SimpleGraph α) [DecidableRel G.Adj],
      G.IsTree → 2 < Fintype.card α →
      let B := Finset.univ.filter fun v => v ∈ G.maxEccentricityVertices
      let eccB := (Finset.univ.filter fun v => v ∉ B).sup fun v =>
        sInf {d | ∃ x ∈ B, G.dist x v = d}
      let f : ℕ → ℕ := fun d => (Finset.univ.filter fun v => G.degree v = d).card
      let modemax :=
        (Finset.univ.filter fun v => ∀ u, f (G.degree u) ≤ f (G.degree v)).sup fun v => G.degree v
      G.totalDominationNumber ≤ eccB + modemax * G.dominationNumber :=
  WowiiRefutations.C339.conjecture339

end WrittenOnTheWallII.GraphConjecture339

namespace WrittenOnTheWallII.GraphConjecture358

open SimpleGraph

open scoped Classical in
/-- WOWII Conjecture 358 is false; see the Challenge for the statement in words. -/
theorem conjecture358 :
    ¬ ∀ (α : Type) [Fintype α] [DecidableEq α] (G : SimpleGraph α) [DecidableRel G.Adj],
      G.IsTree → 2 < Fintype.card α →
      let C := Finset.univ.filter fun v => v ∈ G.center
      let eccC := (Finset.univ.filter fun v => v ∉ C).sup fun v =>
        sInf {d | ∃ x ∈ C, G.dist x v = d}
      let S := Finset.univ.filter fun v => ∃ u, G.Adj v u ∧ G.degree u = 1
      (eccC : ℝ) / 2 + (S.filter fun v => ∀ u ∈ S, ¬ G.Adj v u).card ≤ G.totalDominationNumber :=
  WowiiRefutations.C358.conjecture358

end WrittenOnTheWallII.GraphConjecture358

namespace WrittenOnTheWallII.GraphConjecture359

open SimpleGraph

open scoped Classical in
/-- WOWII Conjecture 359 is false; see the Challenge for the statement in words. -/
theorem conjecture359 :
    ¬ ∀ (α : Type) [Fintype α] [DecidableEq α] (G : SimpleGraph α) [DecidableRel G.Adj],
      G.IsTree → 2 < Fintype.card α →
      let C := Finset.univ.filter fun v => v ∈ G.center
      let eccC := (Finset.univ.filter fun v => v ∉ C).sup fun v =>
        sInf {d | ∃ x ∈ C, G.dist x v = d}
      let SL := Finset.univ.filter fun v => (∃ u, G.Adj v u ∧ G.degree u = 1) ∨ G.degree v = 1
      (eccC : ℝ) / 2 + Nat.card (G.induce (SL : Set α)).ConnectedComponent ≤
        G.totalDominationNumber :=
  WowiiRefutations.C359.conjecture359

end WrittenOnTheWallII.GraphConjecture359

namespace WrittenOnTheWallII.GraphConjecture368

open SimpleGraph

open scoped Classical in
/-- WOWII Conjecture 368 is false; see the Challenge for the statement in words. -/
theorem conjecture368 :
    ¬ ∀ (α : Type) [Fintype α] [DecidableEq α] (G : SimpleGraph α) [DecidableRel G.Adj],
      G.IsTree → 2 < Fintype.card α →
      let s : List ℕ := (Finset.univ.val.map fun v => G.degree v).sort (· ≥ ·)
      let k := sInf {i | 0 ∈ havelHakimiStep^[i] s ∨ havelHakimiStep^[i] s = []}
      1 + k ≤ G.totalDominationNumber :=
  WowiiRefutations.C368.conjecture368

end WrittenOnTheWallII.GraphConjecture368

namespace WrittenOnTheWallII.GraphConjecture374

open SimpleGraph

open scoped Classical in
/-- WOWII Conjecture 374 is false; see the Challenge for the statement in words. -/
theorem conjecture374 :
    ¬ ∀ (α : Type) [Fintype α] [DecidableEq α] (G : SimpleGraph α) [DecidableRel G.Adj],
      G.IsTree → 2 < Fintype.card α →
      let B := Finset.univ.filter fun v => v ∈ G.maxEccentricityVertices
      let O := Finset.univ.filter fun v => v ∉ B
      let d := degreeSequence G
      let n := Fintype.card α
      let median : ℝ :=
        if Odd n then d.getD (n / 2) 0 else (d.getD (n / 2 - 1) 0 + d.getD (n / 2) 0) / 2
      (∑ v ∈ O, (sInf {d | ∃ x ∈ B, G.dist x v = d} : ℝ)) / O.card + median ≤
        G.totalDominationNumber :=
  WowiiRefutations.C374.conjecture374

end WrittenOnTheWallII.GraphConjecture374

namespace WrittenOnTheWallII.GraphConjecture375

open SimpleGraph

open scoped Classical in
/-- WOWII Conjecture 375 is false; see the Challenge for the statement in words. -/
theorem conjecture375 :
    ¬ ∀ (α : Type) [Fintype α] [DecidableEq α] (G : SimpleGraph α) [DecidableRel G.Adj],
      G.IsTree → 2 < Fintype.card α →
      let B := Finset.univ.filter fun v => v ∈ G.maxEccentricityVertices
      let eccB := (Finset.univ.filter fun v => v ∉ B).sup fun v =>
        sInf {d | ∃ x ∈ B, G.dist x v = d}
      eccB + (degreeSequence G).getD ((Fintype.card α - 1) / 2) 0 ≤ G.totalDominationNumber :=
  WowiiRefutations.C375.conjecture375

end WrittenOnTheWallII.GraphConjecture375

namespace WrittenOnTheWallII.GraphConjecture378

open SimpleGraph

open scoped Classical in
/-- WOWII Conjecture 378 is false; see the Challenge for the statement in words. -/
theorem conjecture378 :
    ¬ ∀ (α : Type) [Fintype α] [DecidableEq α] (G : SimpleGraph α) [DecidableRel G.Adj],
      G.IsTree → 2 < Fintype.card α →
      let M := Finset.univ.filter fun v => G.degree v = G.maxDegree
      let D2 := Finset.univ.filter fun v => G.degree v = 2
      let O := Finset.univ.filter fun v => v ∉ D2
      Nat.card (G.induce (M : Set α)).ConnectedComponent +
          (∑ v ∈ O, (sInf {d | ∃ x ∈ D2, G.dist x v = d} : ℝ)) / O.card ≤
        G.totalDominationNumber :=
  WowiiRefutations.C378.conjecture378

end WrittenOnTheWallII.GraphConjecture378
