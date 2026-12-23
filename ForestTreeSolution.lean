/-
Copyright 2026 The Formal Conjectures Authors and Bora Berk Akdeniz.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import WowiiRefutations.ForestTree.C38
public import WowiiRefutations.ForestTree.C39
public import WowiiRefutations.ForestTree.C42
public import WowiiRefutations.ForestTree.C43
public import WowiiRefutations.ForestTree.C44
public import WowiiRefutations.ForestTree.C46
public import WowiiRefutations.ForestTree.C49
public import WowiiRefutations.ForestTree.C51
public import WowiiRefutations.ForestTree.C52
public import WowiiRefutations.ForestTree.C53
public import WowiiRefutations.ForestTree.C55
public import WowiiRefutations.ForestTree.C56
public import WowiiRefutations.ForestTree.C69
public import WowiiRefutations.ForestTree.C70
public import WowiiRefutations.ForestTree.C71
public import WowiiRefutations.ForestTree.C73
public import WowiiRefutations.ForestTree.C74
public import WowiiRefutations.ForestTree.C75
public import WowiiRefutations.ForestTree.C77
public import WowiiRefutations.ForestTree.C78
public import WowiiRefutations.ForestTree.C79
public import WowiiRefutations.ForestTree.C81
public import WowiiRefutations.ForestTree.C82
public import WowiiRefutations.ForestTree.C83

/-! The proofs of the statements in `ForestTreeChallenge`. -/

@[expose] public section

namespace WrittenOnTheWallII.GraphConjecture38

open SimpleGraph

open scoped Classical in
/-- WOWII Conjecture 38 is false; see the Challenge for the statement in words. -/
theorem conjecture38 :
    ¬ ∀ (α : Type) [Fintype α] [DecidableEq α] (G : SimpleGraph α) [DecidableRel G.Adj],
      G.Connected →
      (⌈((G.residue + G.largestInducedBipartiteSubgraphSize : ℕ) : ℝ) / 2⌉ : ℤ) ≤
        G.largestInducedForestSize :=
  WowiiRefutations.C38.conjecture38

end WrittenOnTheWallII.GraphConjecture38

namespace WrittenOnTheWallII.GraphConjecture39

open SimpleGraph

open scoped Classical in
/-- WOWII Conjecture 39 is false; see the Challenge for the statement in words. -/
theorem conjecture39 :
    ¬ ∀ (α : Type) [Fintype α] [DecidableEq α] (G : SimpleGraph α) [DecidableRel G.Adj],
      G.Connected →
      let B := Finset.univ.filter fun v => v ∈ G.maxEccentricityVertices
      let PB := (B ×ˢ Finset.univ).filter fun p => 0 < G.dist p.1 p.2
      let avgB := (∑ p ∈ PB, (G.dist p.1 p.2 : ℝ)) / PB.card
      (G.indepNum : ℤ) + ⌈avgB / 3⌉ ≤ G.largestInducedForestSize :=
  WowiiRefutations.C39.conjecture39

end WrittenOnTheWallII.GraphConjecture39

namespace WrittenOnTheWallII.GraphConjecture42

open SimpleGraph

open scoped Classical in
/-- WOWII Conjecture 42 is false; see the Challenge for the statement in words. -/
theorem conjecture42 :
    ¬ ∀ (α : Type) [Fintype α] [DecidableEq α] (G : SimpleGraph α) [DecidableRel G.Adj],
      G.Connected →
      let B := Finset.univ.filter fun v => v ∈ G.maxEccentricityVertices
      let PB := (B ×ˢ Finset.univ).filter fun p => 0 < G.dist p.1 p.2
      let avgB := (∑ p ∈ PB, (G.dist p.1 p.2 : ℝ)) / PB.card
      (⌈2 * avgB⌉ : ℤ) ≤ G.largestInducedForestSize :=
  WowiiRefutations.C42.conjecture42

end WrittenOnTheWallII.GraphConjecture42

namespace WrittenOnTheWallII.GraphConjecture43

open SimpleGraph

open scoped Classical in
/-- WOWII Conjecture 43 is false; see the Challenge for the statement in words. -/
theorem conjecture43 :
    ¬ ∀ (α : Type) [Fintype α] [DecidableEq α] (G : SimpleGraph α) [DecidableRel G.Adj],
      G.Connected →
      Nat.sqrt (path G * (G.largestInducedBipartiteSubgraphSize - 1)) ≤
        G.largestInducedForestSize :=
  WowiiRefutations.C43.conjecture43

end WrittenOnTheWallII.GraphConjecture43

namespace WrittenOnTheWallII.GraphConjecture44

open SimpleGraph

open scoped Classical in
/-- WOWII Conjecture 44 is false; see the Challenge for the statement in words. -/
theorem conjecture44 :
    ¬ ∀ (α : Type) [Fintype α] [DecidableEq α] (G : SimpleGraph α) [DecidableRel G.Adj],
      G.Connected →
      let avgecc := (∑ v, ((G.eccent v).toNat : ℝ)) / Fintype.card α
      (G.indepNum : ℤ) + ⌊avgecc / 2⌋ ≤ G.largestInducedForestSize :=
  WowiiRefutations.C44.conjecture44

end WrittenOnTheWallII.GraphConjecture44

namespace WrittenOnTheWallII.GraphConjecture46

open SimpleGraph

open scoped Classical in
/-- WOWII Conjecture 46 is false; see the Challenge for the statement in words. -/
theorem conjecture46 :
    ¬ ∀ (α : Type) [Fintype α] [DecidableEq α] [Nontrivial α]
      (G : SimpleGraph α) [DecidableRel G.Adj],
      G.Connected →
      ⌊(G.path : ℝ) - 1 + ((Fintype.card α % G.maxDegree : ℕ) : ℝ) / 3⌋ ≤
        (G.largestInducedForestSize : ℤ) :=
  WowiiRefutations.C46.conjecture46

end WrittenOnTheWallII.GraphConjecture46

namespace WrittenOnTheWallII.GraphConjecture49

open SimpleGraph

open scoped Classical in
/-- WOWII Conjecture 49 is false; see the Challenge for the statement in words. -/
theorem conjecture49 :
    ¬ ∀ (α : Type) [Fintype α] [DecidableEq α] [Nontrivial α] (G : SimpleGraph α)
      [DecidableRel G.Adj], G.Connected →
      (⌈2 + Gᶜ.degreeL2Norm / 6⌉ : ℤ) ≤ G.largestInducedForestSize :=
  WowiiRefutations.C49.conjecture49

end WrittenOnTheWallII.GraphConjecture49

namespace WrittenOnTheWallII.GraphConjecture51

open SimpleGraph

open scoped Classical in
/-- WOWII Conjecture 51 is false; see the Challenge for the statement in words. -/
theorem conjecture51 :
    ¬ ∀ (α : Type) [Fintype α] [DecidableEq α] (G : SimpleGraph α) [DecidableRel G.Adj],
      G.Connected →
      G.diam + (Finset.univ.image fun v => G.degree v).card / 3 ≤ G.largestInducedForestSize :=
  WowiiRefutations.C51.conjecture51

end WrittenOnTheWallII.GraphConjecture51

namespace WrittenOnTheWallII.GraphConjecture52

open SimpleGraph

open scoped Classical in
/-- WOWII Conjecture 52 is false; see the Challenge for the statement in words. -/
theorem conjecture52 :
    ¬ ∀ (α : Type) [Fintype α] [DecidableEq α] [Nontrivial α] (G : SimpleGraph α)
      [DecidableRel G.Adj], G.Connected →
      let dd := (Finset.univ.image fun v => G.degree v).card
      (⌈((dd + 1 + Fintype.card α % G.maxDegree : ℕ) : ℝ) / 2⌉ : ℤ) ≤
        G.largestInducedForestSize :=
  WowiiRefutations.C52.conjecture52

end WrittenOnTheWallII.GraphConjecture52

namespace WrittenOnTheWallII.GraphConjecture53

open SimpleGraph

open scoped Classical in
/-- WOWII Conjecture 53 is false; see the Challenge for the statement in words. -/
theorem conjecture53 :
    ¬ ∀ (α : Type) [Fintype α] [DecidableEq α] [Nontrivial α]
      (G : SimpleGraph α) [DecidableRel G.Adj],
      G.Connected →
      let cnt := fun d => (Finset.univ.filter fun v => Gᶜ.degree v = d).card
      let avg := (∑ v, (G.degree v : ℝ)) / Fintype.card α
      ∃ d, (∀ e, cnt e ≤ cnt d) ∧ 2 * ⌈(d : ℝ) / avg⌉ ≤ (G.largestInducedForestSize : ℤ) :=
  WowiiRefutations.C53.conjecture53

end WrittenOnTheWallII.GraphConjecture53

namespace WrittenOnTheWallII.GraphConjecture55

open SimpleGraph

open scoped Classical in
/-- WOWII Conjecture 55 is false; see the Challenge for the statement in words. -/
theorem conjecture55 :
    ¬ ∀ (α : Type) [Fintype α] [DecidableEq α] (G : SimpleGraph α) [DecidableRel G.Adj],
      G.Connected →
      let A := Finset.univ.filter fun v => G.degree v = G.minDegree
      let NA := Finset.univ.filter fun v => ∃ u ∈ A, G.Adj u v
      ∃ v, (⌈(distEven G v : ℝ) - 1 + NA.card / 3⌉ : ℤ) ≤ G.largestInducedForestSize :=
  WowiiRefutations.C55.conjecture55

end WrittenOnTheWallII.GraphConjecture55

namespace WrittenOnTheWallII.GraphConjecture56

open SimpleGraph

open scoped Classical in
/-- WOWII Conjecture 56 is false; see the Challenge for the statement in words. -/
theorem conjecture56 :
    ¬ ∀ (α : Type) [Fintype α] [DecidableEq α] (G : SimpleGraph α) [DecidableRel G.Adj],
      G.Connected →
      let A := {v | G.degree v = G.minDegree}
      let avgc := (∑ v, (Gᶜ.degree v : ℝ)) / Fintype.card α
      (⌈Real.sqrt (distMaxSet G A * (1 + avgc))⌉ : ℤ) ≤ G.largestInducedForestSize :=
  WowiiRefutations.C56.conjecture56

end WrittenOnTheWallII.GraphConjecture56

namespace WrittenOnTheWallII.GraphConjecture69

open SimpleGraph

open scoped Classical in
/-- WOWII Conjecture 69 is false; see the Challenge for the statement in words. -/
theorem conjecture69 :
    ¬ ∀ (α : Type) [Fintype α] [DecidableEq α] (G : SimpleGraph α) [DecidableRel G.Adj],
      G.Connected →
      Finset.univ.sup (fun v => indepNeighborsCard G v) + Nat.sqrt G.dominationNumber ≤
        G.largestInducedTreeSize :=
  WowiiRefutations.C69.conjecture69

end WrittenOnTheWallII.GraphConjecture69

namespace WrittenOnTheWallII.GraphConjecture70

open SimpleGraph

open scoped Classical in
/-- WOWII Conjecture 70 is false; see the Challenge for the statement in words. -/
theorem conjecture70 :
    ¬ ∀ (α : Type) [Fintype α] [DecidableEq α] (G : SimpleGraph α) [DecidableRel G.Adj],
      G.Connected →
      let C := Finset.univ.filter fun v => v ∈ G.center
      let PC := (C ×ˢ Finset.univ).filter fun p => 0 < G.dist p.1 p.2
      let avgC := (∑ p ∈ PC, (G.dist p.1 p.2 : ℝ)) / PC.card
      ∀ v, ⌊avgC⌋ + indepNeighborsCard G v ≤ (G.largestInducedTreeSize : ℤ) :=
  WowiiRefutations.C70.conjecture70

end WrittenOnTheWallII.GraphConjecture70

namespace WrittenOnTheWallII.GraphConjecture71

open SimpleGraph

open scoped Classical in
/-- WOWII Conjecture 71 is false; see the Challenge for the statement in words. -/
theorem conjecture71 :
    ¬ ∀ (α : Type) [Fintype α] [DecidableEq α] (G : SimpleGraph α) [DecidableRel G.Adj],
      G.Connected →
      let B := Finset.univ.filter fun v => v ∈ G.maxEccentricityVertices
      let PB := (B ×ˢ Finset.univ).filter fun p => 0 < G.dist p.1 p.2
      let avgB := (∑ p ∈ PB, (G.dist p.1 p.2 : ℝ)) / PB.card
      ∀ v, ⌊avgB / 3⌋ + indepNeighborsCard G v ≤ (G.largestInducedTreeSize : ℤ) :=
  WowiiRefutations.C71.conjecture71

end WrittenOnTheWallII.GraphConjecture71

namespace WrittenOnTheWallII.GraphConjecture73

open SimpleGraph

open scoped Classical in
/-- WOWII Conjecture 73 is false; see the Challenge for the statement in words. -/
theorem conjecture73 :
    ¬ ∀ (α : Type) [Fintype α] [DecidableEq α] (G : SimpleGraph α) [DecidableRel G.Adj],
      G.Connected →
      let avgecc := (∑ v, ((G.eccent v).toNat : ℝ)) / Fintype.card α
      ∀ v, ⌊avgecc / 2⌋ + indepNeighborsCard G v ≤ (G.largestInducedTreeSize : ℤ) :=
  WowiiRefutations.C73.conjecture73

end WrittenOnTheWallII.GraphConjecture73

namespace WrittenOnTheWallII.GraphConjecture74

open SimpleGraph

open scoped Classical in
/-- WOWII Conjecture 74 is false; see the Challenge for the statement in words. -/
theorem conjecture74 :
    ¬ ∀ (α : Type) [Fintype α] [DecidableEq α] (G : SimpleGraph α) [DecidableRel G.Adj],
      G.Connected →
      let B := Finset.univ.filter fun v => v ∈ G.maxEccentricityVertices
      let PB := (B ×ˢ Finset.univ).filter fun p => 0 < G.dist p.1 p.2
      let avgB := (∑ p ∈ PB, (G.dist p.1 p.2 : ℝ)) / PB.card
      (⌈2 * avgB⌉ : ℤ) ≤ G.largestInducedTreeSize :=
  WowiiRefutations.C74.conjecture74

end WrittenOnTheWallII.GraphConjecture74

namespace WrittenOnTheWallII.GraphConjecture75

open SimpleGraph

open scoped Classical in
/-- WOWII Conjecture 75 is false; see the Challenge for the statement in words. -/
theorem conjecture75 :
    ¬ ∀ (α : Type) [Fintype α] [DecidableEq α] [Nontrivial α]
      (G : SimpleGraph α) [DecidableRel G.Adj],
      G.Connected →
      let degAvg := (∑ v, (G.degree v : ℝ)) / Fintype.card α
      G.b / (⌊degAvg⌋ : ℝ) ≤ G.largestInducedTreeSize :=
  WowiiRefutations.C75.conjecture75

end WrittenOnTheWallII.GraphConjecture75

namespace WrittenOnTheWallII.GraphConjecture77

open SimpleGraph

open scoped Classical in
/-- WOWII Conjecture 77 is false; see the Challenge for the statement in words. -/
theorem conjecture77 :
    ¬ ∀ (α : Type) [Fintype α] [DecidableEq α] (G : SimpleGraph α) [DecidableRel G.Adj],
      G.Connected →
      let C := Finset.univ.filter fun v => v ∈ G.center
      let B := Finset.univ.filter fun v => v ∈ G.maxEccentricityVertices
      let PC := (C ×ˢ Finset.univ).filter fun p => 0 < G.dist p.1 p.2
      let avgC := (∑ p ∈ PC, (G.dist p.1 p.2 : ℝ)) / PC.card
      let eccB := (Finset.univ.filter fun v => v ∉ B).sup fun v =>
        sInf {d | ∃ x ∈ B, G.dist x v = d}
      avgC + eccB + 1 ≤ G.largestInducedTreeSize :=
  WowiiRefutations.C77.conjecture77

end WrittenOnTheWallII.GraphConjecture77

namespace WrittenOnTheWallII.GraphConjecture78

open SimpleGraph

open scoped Classical in
/-- WOWII Conjecture 78 is false; see the Challenge for the statement in words. -/
theorem conjecture78 :
    ¬ ∀ (α : Type) [Fintype α] [DecidableEq α] (G : SimpleGraph α) [DecidableRel G.Adj],
      G.Connected →
      ∀ v, (⌈(path G : ℝ) / 3 + indepNeighborsCard G v - 1⌉ : ℤ) ≤ G.largestInducedTreeSize :=
  WowiiRefutations.C78.conjecture78

end WrittenOnTheWallII.GraphConjecture78

namespace WrittenOnTheWallII.GraphConjecture79

open SimpleGraph

open scoped Classical in
/-- WOWII Conjecture 79 is false; see the Challenge for the statement in words. -/
theorem conjecture79 :
    ¬ ∀ (α : Type) [Fintype α] [DecidableEq α] (G : SimpleGraph α) [DecidableRel G.Adj],
      G.Connected →
      ((Fintype.card α % 2 : ℕ) : ℤ) * ⌈2 * G.averageDistance⌉ ≤ G.largestInducedTreeSize :=
  WowiiRefutations.C79.conjecture79

end WrittenOnTheWallII.GraphConjecture79

namespace WrittenOnTheWallII.GraphConjecture81

open SimpleGraph

open scoped Classical in
/-- WOWII Conjecture 81 is false; see the Challenge for the statement in words. -/
theorem conjecture81 :
    ¬ ∀ (α : Type) [Fintype α] [DecidableEq α] [Nontrivial α] (G : SimpleGraph α)
      [DecidableRel G.Adj], G.Connected →
      let A := Finset.univ.filter fun v => G.degree v = G.minDegree
      let NA := Finset.univ.filter fun v => ∃ u ∈ A, G.Adj u v
      (⌈Real.sqrt (2 * (1 + Real.sqrt NA.card))⌉ : ℤ) ≤ G.largestInducedTreeSize :=
  WowiiRefutations.C81.conjecture81

end WrittenOnTheWallII.GraphConjecture81

namespace WrittenOnTheWallII.GraphConjecture82

open SimpleGraph

open scoped Classical in
/-- WOWII Conjecture 82 is false; see the Challenge for the statement in words. -/
theorem conjecture82 :
    ¬ ∀ (α : Type) [Fintype α] [DecidableEq α] [Nontrivial α] (G : SimpleGraph α) [DecidableRel G.Adj],
      G.Connected →
      let B := Finset.univ.filter fun v => v ∈ G.maxEccentricityVertices
      let eccB := (Finset.univ.filter fun v => v ∉ B).sup fun v =>
        sInf {d | ∃ x ∈ B, G.dist x v = d}
      2 * ⌈((2 * eccB + 1 : ℕ) : ℝ) / 3⌉ ≤ (G.largestInducedTreeSize : ℤ) :=
  WowiiRefutations.C82.conjecture82

end WrittenOnTheWallII.GraphConjecture82

namespace WrittenOnTheWallII.GraphConjecture83

open SimpleGraph

open scoped Classical in
/-- WOWII Conjecture 83 is false; see the Challenge for the statement in words. -/
theorem conjecture83 :
    ¬ ∀ (α : Type) [Fintype α] [DecidableEq α] (G : SimpleGraph α) [DecidableRel G.Adj],
      G.Connected →
      let C := Finset.univ.filter fun v => v ∈ G.center
      let PC := (C ×ˢ Finset.univ).filter fun p => 0 < G.dist p.1 p.2
      let avgC := (∑ p ∈ PC, (G.dist p.1 p.2 : ℝ)) / PC.card
      ∃ v, 1 + avgC * indepNeighborsCard G v ≤ G.largestInducedTreeSize :=
  WowiiRefutations.C83.conjecture83

end WrittenOnTheWallII.GraphConjecture83
