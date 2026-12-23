/-
Copyright 2026 The Formal Conjectures Authors and Bora Berk Akdeniz.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Algebra.Order.Archimedean.Real.Basic
public import Mathlib.Algebra.Order.Floor.Ring
public import Mathlib.Analysis.RCLike.Basic
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Basic.Real.Basic
public import Mathlib.Combinatorics.SimpleGraph.Acyclic
public import Mathlib.Combinatorics.SimpleGraph.Basic
public import Mathlib.Combinatorics.SimpleGraph.Clique
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Finite
public import Mathlib.Combinatorics.SimpleGraph.Diam
public import Mathlib.Combinatorics.SimpleGraph.Finite
public import Mathlib.Combinatorics.SimpleGraph.Girth
public import Mathlib.Combinatorics.SimpleGraph.Metric
public import Mathlib.Combinatorics.SimpleGraph.Prod
public import Mathlib.Data.ENat.Lattice
public import Mathlib.Data.Finset.Sort
public import Mathlib.Data.Multiset.Sort
public import Mathlib.Data.Set.Card
public import Mathlib.Data.Set.Finite.Lemmas
public import Mathlib.Order.CompletePartialOrder
public import Mathlib.Order.Lattice.Nat
public import Mathlib.Tactic.IntervalCases

/-!
# Written on the Wall II: 24 refuted lower bounds on the forest number and the tree number

*Reference:* [E. DeLaVina, Written on the Wall II, Conjectures of Graffiti.pc](https://www.uhd.edu/academics/sciences/mathematics-statistics/wowii/index.html)

Conjectures 38, 39, 42, 43, 44, 46, 49, 51, 52, 53, 55, 56, 69, 70, 71, 73, 74, 75, 77, 78, 79,
81, 82, 83. Each theorem says that the conjecture is false. The docstring gives the conjecture,
its notation, and a finite graph that violates it. The definitions are copied from
`FormalConjecturesForMathlib/Combinatorics/SimpleGraph` and the statements from Formal Conjectures
(https://github.com/google-deepmind/formal-conjectures).
-/

@[expose] public section

namespace SimpleGraph

section Degrees

variable {α : Type*} [Fintype α] [DecidableEq α]

/-- The length of a graph: the square root of the sum of the squares of degrees. -/
noncomputable def degreeL2Norm (G : SimpleGraph α) [DecidableRel G.Adj] : ℝ :=
  Real.sqrt (∑ v, (G.degree v : ℝ) ^ 2)

end Degrees

section Residue

variable {α : Type*} [Fintype α] [DecidableEq α]

/--
Helper function: Performs one step of the Havel-Hakimi reduction on a degree sequence.
Assumes the input list `s` is sorted descending.
Removes the first element `d`, decrements the next `d` elements by 1, and re-sorts the list descending.

Note: when `s` is the list of vertices arising from a simple graph, if the first index is `s` then
the degree list always has length at least `s+1` so this makes sense.
-/
def havelHakimiStep (s : List ℕ) : List ℕ :=
  match s with
  | [] => []
  | d :: rest =>
    -- Split the rest into the part to decrement (first d elements) and the remaining part.
    let (to_decrement, remaining) := rest.splitAt d
    -- Decrement the elements
    let decremented := to_decrement.map (· - 1)
    -- Combine and re-sort descending.
    (decremented ++ remaining).mergeSort (· ≥ ·)

/--
`havelHakimiStep` drops the list length by exactly one on a nonempty list:
`(havelHakimiStep (d :: rest)).length = rest.length`. `splitAt` partitions `rest`,
and `map`, `++`, and `mergeSort` all preserve the total length while the head `d`
is dropped. This is the termination measure for the well-founded `residueAux` below.
-/
theorem havelHakimiStep_length_cons (d : ℕ) (rest : List ℕ) :
    (havelHakimiStep (d :: rest)).length = rest.length := by
  unfold havelHakimiStep
  rw [List.length_mergeSort, List.splitAt_eq, List.length_append, List.length_map, ← List.length_append,
    List.take_append_drop]

/--
Auxiliary function to calculate the residue recursively.
Applies Havel-Hakimi steps until the sequence consists only of zeros or is empty.
Defined by well-founded recursion on the list length (via `havelHakimiStep_length_cons`),
so that it admits equational and inductive reasoning.
-/
def residueAux : List ℕ → ℕ
  | [] => 0        -- Empty sequence, residue is 0.
  | 0 :: s => 1 + s.length -- If the largest degree is 0 (and the list is sorted), all are 0.
  | d :: rest => residueAux (havelHakimiStep (d :: rest)) -- Apply one reduction step and recurse.
termination_by l => l.length
decreasing_by
  simp_wf
  rw [havelHakimiStep_length_cons]

/--
Computes the residue of a graph `G`, i.e. the number of zeros remaining after iteratively
applying the Havel-Hakimi algorithm to the degree sequence until all remaining degrees are zero.
Starts with the descending degree sequence and applies the Havel-Hakimi process.
-/
noncomputable def residue (G : SimpleGraph α) [DecidableRel G.Adj] : ℕ :=
  -- Get the degree sequence sorted in descending order and apply `residueAux`.
  residueAux ((Finset.univ.val.map fun v => G.degree v).sort (· ≥ ·))

end Residue

section Domination

variable {α : Type*} {G : SimpleGraph α} [Fintype α] [DecidableEq α]

/-- A set `D` is a dominating set for `G` if every vertex of `G` is either in
`D` or adjacent to a vertex of `D`. -/
def IsDominating (G : SimpleGraph α) (D : Set α) : Prop :=
  ∀ v, v ∈ D ∨ ∃ w ∈ D, G.Adj v w

/-- An `n`-dominating set is a dominating set with `n` vertices. -/
@[mk_iff]
structure IsNDominatingSet (n : ℕ) (D : Finset α) : Prop where
  isDominating : G.IsDominating D
  card_eq : D.card = n

/-- The domination number of a graph `G` is the minimum size of a dominating
set. It is `0` if there are no vertices. -/
noncomputable def dominationNumber (G : SimpleGraph α) : ℕ :=
  sInf {n | ∃ D : Finset α, G.IsNDominatingSet n D}

end Domination

section Independence

open Finset
variable {α : Type*} [Fintype α] [DecidableEq α]

/-- Independence number of the neighbourhood of `v`. -/
noncomputable def indepNeighborsCard (G : SimpleGraph α) (v : α) : ℕ :=
  (G.induce (G.neighborSet v)).indepNum

end Independence

section LargestInducedTree

variable {α : Type*} [Fintype α] [DecidableEq α]

/-- `largestInducedTreeSize G` is the number of vertices in a largest induced subtree of `G`.
A tree is a connected acyclic graph; an induced tree is an induced subgraph that is a tree. -/
noncomputable def largestInducedTreeSize (G : SimpleGraph α) : ℕ :=
  sSup { n | ∃ s : Finset α, s.card = n ∧ (G.induce (s : Set α)).IsTree }

end LargestInducedTree

section Induced

variable {α : Type*} [Fintype α] [DecidableEq α]

/-- `largestInducedForestSize G` is the size of a largest induced forest of `G`. -/
noncomputable def largestInducedForestSize (G : SimpleGraph α) : ℕ :=
  sSup { n | ∃ s : Finset α, (G.induce s).IsAcyclic ∧ s.card = n }

/-- `largestInducedBipartiteSubgraphSize G` is the size of a largest induced
bipartite subgraph of `G`. -/
noncomputable def largestInducedBipartiteSubgraphSize (G : SimpleGraph α) : ℕ :=
  sSup { n | ∃ s : Finset α, (G.induce s).IsBipartite ∧ s.card = n }

/-- `b G` is the number of vertices of a largest induced bipartite subgraph of `G`.
Returned as a real number. -/
noncomputable def b (G : SimpleGraph α) : ℝ :=
  (largestInducedBipartiteSubgraphSize G : ℝ)

end Induced

section VertexDistance

variable {α : Type*} [Fintype α] [DecidableEq α]

/-- Average distance of `G`. -/
noncomputable def averageDistance (G : SimpleGraph α) : ℝ :=
  if Fintype.card α > 1 then
    (∑ u ∈ Finset.univ, ∑ v ∈ Finset.univ, (G.dist u v : ℝ)) /
      ((Fintype.card α : ℝ) * ((Fintype.card α : ℝ) - 1))
  else
    0

/-- Check if a list of vertices forms an induced path in `G`. -/
def isInducedPath (G : SimpleGraph α) (l : List α) : Prop :=
  l.Nodup ∧ ∀ i j : Fin l.length, G.Adj (l.get i) (l.get j) ↔ i.val + 1 = j.val ∨ j.val + 1 = i.val

/-- The path number of a graph: The number of vertices of a largest induced path of the graph. -/
noncomputable def path (G : SimpleGraph α) : ℕ :=
  open scoped Classical in
  let induced_paths := Finset.univ.filter (fun s : Finset α =>
    ∃ l : List α, l.toFinset = s ∧ isInducedPath G l)
  (induced_paths.image Finset.card).max.getD 0

/-- The maximum distance between two vertices of a set `S`:
$\operatorname{dist}_{\max}(S) = \max\{\operatorname{dist}_G(u,v) \mid u, v \in S\}$.
Returns `0` when `S` is empty or a singleton.

This is DeLaVina's `dist_max(S)` invariant ("distance between maximum degree
vertices" when `S = M`), used in WOWII conjecture 18. It is distinct from
`eccSet`, which measures distances from arbitrary vertices *to* the set. -/
noncomputable def distMaxSet (G : SimpleGraph α) (S : Set α) : ℕ :=
  open scoped Classical in
  let members := Finset.univ.filter (fun v : α => v ∈ S)
  (members ×ˢ members).sup (fun p => G.dist p.1 p.2)

/-- `distEven G v` counts the vertices at even distance from `v` in `G`. This is
DeLaVina's `dist_even(v)` invariant appearing in several WOWII conjectures.
Distance zero is even, so `v` itself is always counted. -/
noncomputable def distEven (G : SimpleGraph α) (v : α) : ℕ :=
  (Finset.univ.filter fun w => Even (G.dist v w)).card

end VertexDistance

section Eccentricity

variable {α : Type*} [Fintype α] [DecidableEq α]

/-- The set of vertices of maximum eccentricity. -/
noncomputable def maxEccentricityVertices (G : SimpleGraph α) : Set α :=
  {v : α | G.eccent v = G.ediam}

end Eccentricity

end SimpleGraph

namespace WrittenOnTheWallII.GraphConjecture38

open SimpleGraph

open scoped Classical in
/--
WOWII [Conjecture 38](https://www.uhd.edu/academics/sciences/mathematics-statistics/wowii/index.html)
claims that for a simple connected graph $G$,
$$f(G) \ge \left\lceil \tfrac{1}{2} \bigl(\mathrm{res}(G) + b(G)\bigr) \right\rceil,$$
where $f(G)$ is the order of a largest induced forest, $\mathrm{res}(G)$ is the residue, and $b(G)$
is the order of a largest induced bipartite subgraph.

The claim is false. Take the vertices $0, \dots, 9$ and the edges $05, 06, 07, 08, 09,
15, 16, 17, 18, 19, 26, 27, 28, 29, 37, 38, 39, 48, 49$. This graph is bipartite, so $b = 10$.
Here $f = 6$ and $\mathrm{res} = 3$, so the right side is $\lceil 13/2 \rceil = 7$.
-/
theorem conjecture38 :
    ¬ ∀ (α : Type) [Fintype α] [DecidableEq α] (G : SimpleGraph α) [DecidableRel G.Adj],
      G.Connected →
      (⌈((G.residue + G.largestInducedBipartiteSubgraphSize : ℕ) : ℝ) / 2⌉ : ℤ) ≤
        G.largestInducedForestSize := by
  sorry

end WrittenOnTheWallII.GraphConjecture38

namespace WrittenOnTheWallII.GraphConjecture39

open SimpleGraph

open scoped Classical in
/--
WOWII [Conjecture 39](https://www.uhd.edu/academics/sciences/mathematics-statistics/wowii/index.html)
claims that for a simple connected graph $G$,
$$f(G) \ge \alpha(G) + \left\lceil \tfrac{1}{3} \, \mathrm{dist}_{\mathrm{avg}}(B, V) \right\rceil,$$
where $f(G)$ is the order of a largest induced forest, $\alpha(G)$ is the independence number, $B$ is
the periphery (the vertices of maximum eccentricity), and $\mathrm{dist}_{\mathrm{avg}}(B, V)$ is the
average of the positive distances from a vertex of $B$ to a vertex.

The claim is false. This is the register's own counterexample ($24$ vertices). Take vertices $\ell$, $m$,
$r$, $x$ and $a, b, c, d$. Join $\ell$ to $a, b, c$, join $m$ and $x$ to $a, b, c, d$, and join $r$
to $b, c, d$. Give each of $\ell$, $m$, $r$, $x$ four leaves. Here $f = 21$, $\alpha = 20$ and
$\mathrm{dist}_{\mathrm{avg}}(B, V) = 212/69$, so the right side is $20 + \lceil 212/207 \rceil = 22$.
-/
theorem conjecture39 :
    ¬ ∀ (α : Type) [Fintype α] [DecidableEq α] (G : SimpleGraph α) [DecidableRel G.Adj],
      G.Connected →
      let B := Finset.univ.filter fun v => v ∈ G.maxEccentricityVertices
      let PB := (B ×ˢ Finset.univ).filter fun p => 0 < G.dist p.1 p.2
      let avgB := (∑ p ∈ PB, (G.dist p.1 p.2 : ℝ)) / PB.card
      (G.indepNum : ℤ) + ⌈avgB / 3⌉ ≤ G.largestInducedForestSize := by
  sorry

end WrittenOnTheWallII.GraphConjecture39

namespace WrittenOnTheWallII.GraphConjecture42

open SimpleGraph

open scoped Classical in
/--
WOWII [Conjecture 42](https://www.uhd.edu/academics/sciences/mathematics-statistics/wowii/index.html)
claims that for a simple connected graph $G$,
$$f(G) \ge \left\lceil 2 \, \mathrm{dist}_{\mathrm{avg}}(B, V) \right\rceil,$$
where $f(G)$ is the order of a largest induced forest, $B$ is the periphery (the vertices of
maximum eccentricity), and $\mathrm{dist}_{\mathrm{avg}}(B, V)$ is the average of the positive
distances from a vertex of $B$ to a vertex.

The claim is false. Take the vertices $0, \dots, 9$ and the edges $04, 07, 09, 15, 18,
26, 28, 37, 47, 49, 58, 69, 79$. Here $f = 7$, $B = \{1, 3, 5\}$ and
$\mathrm{dist}_{\mathrm{avg}}(B, V) = 95/27$, so the right side is $\lceil 190/27 \rceil = 8$.
-/
theorem conjecture42 :
    ¬ ∀ (α : Type) [Fintype α] [DecidableEq α] (G : SimpleGraph α) [DecidableRel G.Adj],
      G.Connected →
      let B := Finset.univ.filter fun v => v ∈ G.maxEccentricityVertices
      let PB := (B ×ˢ Finset.univ).filter fun p => 0 < G.dist p.1 p.2
      let avgB := (∑ p ∈ PB, (G.dist p.1 p.2 : ℝ)) / PB.card
      (⌈2 * avgB⌉ : ℤ) ≤ G.largestInducedForestSize := by
  sorry

end WrittenOnTheWallII.GraphConjecture42

namespace WrittenOnTheWallII.GraphConjecture43

open SimpleGraph

open scoped Classical in
/--
WOWII [Conjecture 43](https://www.uhd.edu/academics/sciences/mathematics-statistics/wowii/index.html)
claims that for a simple connected graph $G$,
$$f(G) \ge \left\lfloor \sqrt{\mathrm{path}(G) \, (b(G) - 1)} \right\rfloor,$$
where $f(G)$ is the order of a largest induced forest, $\mathrm{path}(G)$ is the order of a largest
induced path, and $b(G)$ is the order of a largest induced bipartite subgraph.

The claim is false. Take the vertices $0, \dots, 9$ and the edges $05, 06, 07, 08, 09,
15, 16, 17, 19, 25, 27, 28, 29, 36, 38, 39, 47, 48, 49$. This graph is bipartite, so $b = 10$.
Here $f = 6$ and $\mathrm{path} = 6$, so the right side is $\lfloor \sqrt{54} \rfloor = 7$.
-/
theorem conjecture43 :
    ¬ ∀ (α : Type) [Fintype α] [DecidableEq α] (G : SimpleGraph α) [DecidableRel G.Adj],
      G.Connected →
      Nat.sqrt (path G * (G.largestInducedBipartiteSubgraphSize - 1)) ≤
        G.largestInducedForestSize := by
  sorry

end WrittenOnTheWallII.GraphConjecture43

namespace WrittenOnTheWallII.GraphConjecture44

open SimpleGraph

open scoped Classical in
/--
WOWII [Conjecture 44](https://www.uhd.edu/academics/sciences/mathematics-statistics/wowii/index.html)
claims that for a simple connected graph $G$,
$$f(G) \ge \alpha(G) + \left\lfloor \tfrac{1}{2} \, \mathrm{ecc}_{\mathrm{avg}}(G) \right\rfloor,$$
where $f(G)$ is the order of a largest induced forest, $\alpha(G)$ is the independence number, and
$\mathrm{ecc}_{\mathrm{avg}}(G)$ is the average eccentricity.

The claim is false. Take the vertices $0, \dots, 10$ and the edges $0\text{-}7$, $0\text{-}9$,
$1\text{-}7$, $1\text{-}9$, $2\text{-}7$, $2\text{-}10$, $3\text{-}8$, $3\text{-}10$, $4\text{-}8$, $4\text{-}10$,
$5\text{-}8$, $6\text{-}9$. Here $f = 9$, $\alpha = 7$ and $\mathrm{ecc}_{\mathrm{avg}} = 68/11$, so the right
side is $7 + \lfloor 34/11 \rfloor = 10$.
-/
theorem conjecture44 :
    ¬ ∀ (α : Type) [Fintype α] [DecidableEq α] (G : SimpleGraph α) [DecidableRel G.Adj],
      G.Connected →
      let avgecc := (∑ v, ((G.eccent v).toNat : ℝ)) / Fintype.card α
      (G.indepNum : ℤ) + ⌊avgecc / 2⌋ ≤ G.largestInducedForestSize := by
  sorry

end WrittenOnTheWallII.GraphConjecture44

namespace WrittenOnTheWallII.GraphConjecture46

open SimpleGraph

open scoped Classical in
/--
WOWII [Conjecture 46](https://www.uhd.edu/academics/sciences/mathematics-statistics/wowii/index.html)
claims that for a simple connected graph $G$,
$$f(G) \ge \left\lfloor \mathrm{path}(G) - 1 + \tfrac{1}{3} \, (n \bmod \Delta(G)) \right\rfloor,$$
where $f(G)$ is the order of a largest induced forest, $\mathrm{path}(G)$ is the order of a largest
induced path, and $n \bmod \Delta(G)$ is the remainder of $n$ divided by the maximum degree. The
statement assumes at least two vertices, so that $\Delta(G) \ge 1$, as definition 32 requires.

The claim is false. Take a clique on $0, \dots, 6$ and the path $0, 7, 8, 9, 10, 11, 12$. Here
$n = 13$ and $\Delta = 7$, so $n \bmod \Delta = 6$. An induced forest has at most two vertices of
the clique, and $1, 0, 7, \dots, 12$ is an induced path, so $f = \mathrm{path} = 8$. The right side
is $\lfloor 8 - 1 + 2 \rfloor = 9$.
-/
theorem conjecture46 :
    ¬ ∀ (α : Type) [Fintype α] [DecidableEq α] [Nontrivial α]
      (G : SimpleGraph α) [DecidableRel G.Adj],
      G.Connected →
      ⌊(G.path : ℝ) - 1 + ((Fintype.card α % G.maxDegree : ℕ) : ℝ) / 3⌋ ≤
        (G.largestInducedForestSize : ℤ) := by
  sorry

end WrittenOnTheWallII.GraphConjecture46

namespace WrittenOnTheWallII.GraphConjecture49

open SimpleGraph

open scoped Classical in
/--
WOWII [Conjecture 49](https://www.uhd.edu/academics/sciences/mathematics-statistics/wowii/index.html)
claims that for a simple connected graph $G$,
$$f(G) \ge \left\lceil 2 + \tfrac{1}{6} \, \mathrm{length}(\overline{G}) \right\rceil,$$
where $f(G)$ is the order of a largest induced forest and $\mathrm{length}(\overline{G})$ is the
square root of the sum of the squared degrees of the complement.

The statement assumes at least two vertices, since for $K_1$ the right side is $2$ while $f = 1$.

The claim is false: for $K_7$ with a pendant vertex ($8$ vertices), $f = 3$, while the complement
has degrees $6, 0$ and six times $1$, so the right side is $\lceil 2 + \sqrt{42}/6 \rceil = 4$.
-/
theorem conjecture49 :
    ¬ ∀ (α : Type) [Fintype α] [DecidableEq α] [Nontrivial α] (G : SimpleGraph α)
      [DecidableRel G.Adj], G.Connected →
      (⌈2 + Gᶜ.degreeL2Norm / 6⌉ : ℤ) ≤ G.largestInducedForestSize := by
  sorry

end WrittenOnTheWallII.GraphConjecture49

namespace WrittenOnTheWallII.GraphConjecture51

open SimpleGraph

open scoped Classical in
/--
WOWII [Conjecture 51](https://www.uhd.edu/academics/sciences/mathematics-statistics/wowii/index.html)
claims that for a simple connected graph $G$,
$$f(G) \ge \mathrm{diam}(G) + \left\lfloor \tfrac{1}{3} \mathrm{dd}(G) \right\rfloor,$$
where $f(G)$ is the order of a largest induced forest and $\mathrm{dd}(G)$ is the number of distinct
degrees.

The claim is false. Take the vertices $0, \dots, 8$ and the edges $03, 05, 07, 08, 14, 16, 18, 27,
35, 37, 38, 46, 48, 57, 58, 78$. Here $f = 5$, the diameter is $4$, and there are $6$ distinct
degrees, so the right side is $6$.
-/
theorem conjecture51 :
    ¬ ∀ (α : Type) [Fintype α] [DecidableEq α] (G : SimpleGraph α) [DecidableRel G.Adj],
      G.Connected →
      G.diam + (Finset.univ.image fun v => G.degree v).card / 3 ≤ G.largestInducedForestSize := by
  sorry

end WrittenOnTheWallII.GraphConjecture51

namespace WrittenOnTheWallII.GraphConjecture52

open SimpleGraph

open scoped Classical in
/--
WOWII [Conjecture 52](https://www.uhd.edu/academics/sciences/mathematics-statistics/wowii/index.html)
claims that for a simple connected graph $G$ on $n$ vertices,
$$f(G) \ge \left\lceil \left(\mathrm{dd}(G) + 1 + (n \bmod \Delta(G))\right) / 2 \right\rceil,$$
where $f(G)$ is the order of a largest induced forest, $\mathrm{dd}(G)$ is the number of distinct
degrees, and $\Delta(G)$ is the maximum degree.

The statement assumes at least two vertices, since $\Delta(K_1) = 0$ and $n \bmod 0$ is undefined.

The claim is false. Take the vertices $0, \dots, 8$ and the edges $02, 04, 06, 07, 08, 13, 15, 17,
18, 24, 26, 27, 28, 35, 38, 46, 47, 48, 67, 68, 78$. Here $f = 4$, there are $6$ distinct degrees,
and $\Delta = 7$, so the right side is $\lceil 9/2 \rceil = 5$.
-/
theorem conjecture52 :
    ¬ ∀ (α : Type) [Fintype α] [DecidableEq α] [Nontrivial α] (G : SimpleGraph α)
      [DecidableRel G.Adj], G.Connected →
      let dd := (Finset.univ.image fun v => G.degree v).card
      (⌈((dd + 1 + Fintype.card α % G.maxDegree : ℕ) : ℝ) / 2⌉ : ℤ) ≤
        G.largestInducedForestSize := by
  sorry

end WrittenOnTheWallII.GraphConjecture52

namespace WrittenOnTheWallII.GraphConjecture53

open SimpleGraph

open scoped Classical in
/--
WOWII [Conjecture 53](https://www.uhd.edu/academics/sciences/mathematics-statistics/wowii/index.html)
claims that for a simple connected graph $G$,
$$f(G) \ge 2 \left\lceil \frac{\mathrm{mode}_{\min}(\overline{G})}{\deg_{\mathrm{avg}}(G)}
\right\rceil,$$
where $f(G)$ is the order of a largest induced forest, $\mathrm{mode}_{\min}(\overline{G})$ is the
smallest most frequent degree of the complement $\overline{G}$, and $\deg_{\mathrm{avg}}(G)$ is the
average degree. The right side grows with the mode, so the claim says that some most frequent
degree of $\overline{G}$ satisfies the bound. The statement assumes at least two vertices, so that
$\deg_{\mathrm{avg}}(G) > 0$.

The claim is false. Take the vertices $0, \dots, 9$ and the edges $05, 07, 08, 09, 16,
18, 28, 39, 49, 57, 59, 68, 79$. Here $f = 7$ and $\deg_{\mathrm{avg}}(G) = 13/5$. The only most
frequent degree of $\overline{G}$ is $8$, so the right side is $2 \lceil 40/13 \rceil = 8$.
-/
theorem conjecture53 :
    ¬ ∀ (α : Type) [Fintype α] [DecidableEq α] [Nontrivial α]
      (G : SimpleGraph α) [DecidableRel G.Adj],
      G.Connected →
      let cnt := fun d => (Finset.univ.filter fun v => Gᶜ.degree v = d).card
      let avg := (∑ v, (G.degree v : ℝ)) / Fintype.card α
      ∃ d, (∀ e, cnt e ≤ cnt d) ∧ 2 * ⌈(d : ℝ) / avg⌉ ≤ (G.largestInducedForestSize : ℤ) := by
  sorry

end WrittenOnTheWallII.GraphConjecture53

namespace WrittenOnTheWallII.GraphConjecture55

open SimpleGraph

open scoped Classical in
/--
WOWII [Conjecture 55](https://www.uhd.edu/academics/sciences/mathematics-statistics/wowii/index.html)
claims that for a simple connected graph $G$,
$$f(G) \ge \left\lceil \min_v \mathrm{even}(v) - 1 + \tfrac{1}{3} |N(A)| \right\rceil,$$
where $f(G)$ is the order of a largest induced forest, $\mathrm{even}(v)$ is the number of vertices
at even distance from $v$ (including $v$), $A$ is the set of vertices of minimum degree, and $N(A)$
is the set of vertices adjacent to a vertex of $A$. The minimum is attained, so the claim says that
some vertex $v$ satisfies the bound.

The claim is false. Take the vertices $0, \dots, 7$ and the edges $03, 04, 05, 07, 13, 15, 16, 17,
24, 25, 26, 27, 34, 36, 46, 57$. This graph is $4$-regular, so $A$ and $N(A)$ are all $8$ vertices.
Here $f = 4$ and the smallest $\mathrm{even}(v)$ is $4$, so the right side is
$\lceil 17/3 \rceil = 6$. The graph is still a counterexample if $\mathrm{even}(v)$ does not count
$v$ itself: then the right side is $\lceil 14/3 \rceil = 5$.
-/
theorem conjecture55 :
    ¬ ∀ (α : Type) [Fintype α] [DecidableEq α] (G : SimpleGraph α) [DecidableRel G.Adj],
      G.Connected →
      let A := Finset.univ.filter fun v => G.degree v = G.minDegree
      let NA := Finset.univ.filter fun v => ∃ u ∈ A, G.Adj u v
      ∃ v, (⌈(distEven G v : ℝ) - 1 + NA.card / 3⌉ : ℤ) ≤ G.largestInducedForestSize := by
  sorry

end WrittenOnTheWallII.GraphConjecture55

namespace WrittenOnTheWallII.GraphConjecture56

open SimpleGraph

open scoped Classical in
/--
WOWII [Conjecture 56](https://www.uhd.edu/academics/sciences/mathematics-statistics/wowii/index.html)
claims that for a simple connected graph $G$,
$$f(G) \ge \left\lceil \sqrt{\mathrm{dist}_{\max}(A) \, \bigl(1 + \deg_{\mathrm{avg}}(\overline{G})\bigr)}
\right\rceil,$$
where $f(G)$ is the order of a largest induced forest, $A$ is the set of vertices of minimum
degree, $\mathrm{dist}_{\max}(A)$ is the largest distance between two vertices of $A$, and
$\deg_{\mathrm{avg}}(\overline{G})$ is the average degree of the complement.

The claim is false. Take the vertices $0, \dots, 9$ and the edges $02, 04, 06, 08, 09,
13, 15, 17, 19, 24, 26, 28, 35, 37, 39, 46, 48, 57, 59, 68, 79$. Here $f = 4$,
$A = \{1, \dots, 8\}$, $\mathrm{dist}_{\max}(A) = 3$ and $\deg_{\mathrm{avg}}(\overline{G}) = 24/5$, so
the right side is $\lceil \sqrt{87/5} \rceil = 5$.
-/
theorem conjecture56 :
    ¬ ∀ (α : Type) [Fintype α] [DecidableEq α] (G : SimpleGraph α) [DecidableRel G.Adj],
      G.Connected →
      let A := {v | G.degree v = G.minDegree}
      let avgc := (∑ v, (Gᶜ.degree v : ℝ)) / Fintype.card α
      (⌈Real.sqrt (distMaxSet G A * (1 + avgc))⌉ : ℤ) ≤ G.largestInducedForestSize := by
  sorry

end WrittenOnTheWallII.GraphConjecture56

namespace WrittenOnTheWallII.GraphConjecture69

open SimpleGraph

open scoped Classical in
/--
WOWII [Conjecture 69](https://www.uhd.edu/academics/sciences/mathematics-statistics/wowii/index.html)
claims that for a simple connected graph $G$,
$$\mathrm{tree}(G) \ge \lambda_{\max}(G) + \left\lfloor \sqrt{\gamma(G)} \right\rfloor,$$
where $\mathrm{tree}(G)$ is the order of a largest induced tree, $\lambda_{\max}(G)$ is the largest
independence number of the subgraph induced by the neighbours of a vertex, and $\gamma(G)$ is the
domination number.

The claim is false. Take a triangle $abc$ with a leaf at each corner, and two more vertices, each
adjacent to $a$, $b$, $c$ and to a ninth vertex ($9$ vertices). Here $\mathrm{tree} = 4$,
$\lambda_{\max} = 3$ and $\gamma = 4$, so the right side is $5$.
-/
theorem conjecture69 :
    ¬ ∀ (α : Type) [Fintype α] [DecidableEq α] (G : SimpleGraph α) [DecidableRel G.Adj],
      G.Connected →
      Finset.univ.sup (fun v => indepNeighborsCard G v) + Nat.sqrt G.dominationNumber ≤
        G.largestInducedTreeSize := by
  sorry

end WrittenOnTheWallII.GraphConjecture69

namespace WrittenOnTheWallII.GraphConjecture70

open SimpleGraph

open scoped Classical in
/--
WOWII [Conjecture 70](https://www.uhd.edu/academics/sciences/mathematics-statistics/wowii/index.html)
claims that for a simple connected graph $G$,
$$\mathrm{tree}(G) \ge \left\lfloor \mathrm{dist}_{\mathrm{avg}}(C, V) \right\rfloor + \lambda_{\max}(G),$$
where $\mathrm{tree}(G)$ is the order of a largest induced tree, $C$ is the center,
$\mathrm{dist}_{\mathrm{avg}}(C, V)$ is the average of the positive distances from a vertex of $C$ to a
vertex, and $\lambda_{\max}(G)$ is the largest independence number of the subgraph induced by the
neighbours of a vertex. The maximum is attained, so the claim says that every vertex $v$ satisfies
the bound with $\lambda(v)$ in place of $\lambda_{\max}(G)$.

The claim is false. Take the vertices $0, \dots, 10$ and the edges $0\text{-}7$, $0\text{-}9$,
$1\text{-}8$, $2\text{-}8$, $3\text{-}9$, $4\text{-}9$, $5\text{-}9$, $6\text{-}9$ and $i\text{-}10$ for
$1 \le i \le 6$. Here $\mathrm{tree} = 7$, $C = \{3, 4, 5, 6\}$, $\mathrm{dist}_{\mathrm{avg}}(C, V) = 2$ and
$\lambda(10) = 6$, so the right side is $8$.
-/
theorem conjecture70 :
    ¬ ∀ (α : Type) [Fintype α] [DecidableEq α] (G : SimpleGraph α) [DecidableRel G.Adj],
      G.Connected →
      let C := Finset.univ.filter fun v => v ∈ G.center
      let PC := (C ×ˢ Finset.univ).filter fun p => 0 < G.dist p.1 p.2
      let avgC := (∑ p ∈ PC, (G.dist p.1 p.2 : ℝ)) / PC.card
      ∀ v, ⌊avgC⌋ + indepNeighborsCard G v ≤ (G.largestInducedTreeSize : ℤ) := by
  sorry

end WrittenOnTheWallII.GraphConjecture70

namespace WrittenOnTheWallII.GraphConjecture71

open SimpleGraph

open scoped Classical in
/--
WOWII [Conjecture 71](https://www.uhd.edu/academics/sciences/mathematics-statistics/wowii/index.html)
claims that for a simple connected graph $G$,
$$\mathrm{tree}(G) \ge \left\lfloor \tfrac{1}{3} \, \mathrm{dist}_{\mathrm{avg}}(B, V) \right\rfloor
+ \lambda_{\max}(G),$$
where $\mathrm{tree}(G)$ is the order of a largest induced tree, $B$ is the periphery,
$\mathrm{dist}_{\mathrm{avg}}(B, V)$ is the average of the positive distances from a vertex of $B$ to a
vertex, and $\lambda_{\max}(G)$ is the largest independence number of the subgraph induced by the
neighbours of a vertex. The maximum is attained, so the claim says that every vertex $v$ satisfies
the bound with $\lambda(v)$ in place of $\lambda_{\max}(G)$.

The claim is false. This is the register's own counterexample ($27$ vertices). Take two paths
$p_1 \dots p_5$ and $q_1 \dots q_5$, and a vertex $h$ adjacent to $p_5$ and $q_5$, with $p_5 q_5$ an
edge. Join $h$ and a vertex $k$ to each of seven vertices $m_1, \dots, m_7$, and give $k$ eight
leaves. Here $\mathrm{tree} = 16$, $B = \{p_1, q_1\}$, $\mathrm{dist}_{\mathrm{avg}}(B, V) = 163/26$ and
$\lambda(k) = 15$, so the right side is $\lfloor 163/78 \rfloor + 15 = 17$.
-/
theorem conjecture71 :
    ¬ ∀ (α : Type) [Fintype α] [DecidableEq α] (G : SimpleGraph α) [DecidableRel G.Adj],
      G.Connected →
      let B := Finset.univ.filter fun v => v ∈ G.maxEccentricityVertices
      let PB := (B ×ˢ Finset.univ).filter fun p => 0 < G.dist p.1 p.2
      let avgB := (∑ p ∈ PB, (G.dist p.1 p.2 : ℝ)) / PB.card
      ∀ v, ⌊avgB / 3⌋ + indepNeighborsCard G v ≤ (G.largestInducedTreeSize : ℤ) := by
  sorry

end WrittenOnTheWallII.GraphConjecture71

namespace WrittenOnTheWallII.GraphConjecture73

open SimpleGraph

open scoped Classical in
/--
WOWII [Conjecture 73](https://www.uhd.edu/academics/sciences/mathematics-statistics/wowii/index.html)
claims that for a simple connected graph $G$,
$$\mathrm{tree}(G) \ge \left\lfloor \tfrac{1}{2} \, \mathrm{ecc}_{\mathrm{avg}}(G) \right\rfloor + \lambda_{\max}(G),$$
where $\mathrm{tree}(G)$ is the order of a largest induced tree, $\mathrm{ecc}_{\mathrm{avg}}(G)$ is the
average eccentricity, and $\lambda_{\max}(G)$ is the largest independence number of the subgraph
induced by the neighbours of a vertex. The maximum is attained, so the claim says that every vertex
$v$ satisfies the bound with $\lambda(v)$ in place of $\lambda_{\max}(G)$.

The claim is false. Take the vertices $0, \dots, 10$ and the edges $0\text{-}8$, $1\text{-}8$,
$2\text{-}8$, $3\text{-}8$, $4\text{-}9$, $5\text{-}9$, $6\text{-}9$, $7\text{-}9$ and $i\text{-}10$ for
$i \in \{0, 1, 2, 4, 5, 6\}$. Here $\mathrm{tree} = 7$, $\mathrm{ecc}_{\mathrm{avg}} = 49/11$ and
$\lambda(10) = 6$, so the right side is $\lfloor 49/22 \rfloor + 6 = 8$.
-/
theorem conjecture73 :
    ¬ ∀ (α : Type) [Fintype α] [DecidableEq α] (G : SimpleGraph α) [DecidableRel G.Adj],
      G.Connected →
      let avgecc := (∑ v, ((G.eccent v).toNat : ℝ)) / Fintype.card α
      ∀ v, ⌊avgecc / 2⌋ + indepNeighborsCard G v ≤ (G.largestInducedTreeSize : ℤ) := by
  sorry

end WrittenOnTheWallII.GraphConjecture73

namespace WrittenOnTheWallII.GraphConjecture74

open SimpleGraph

open scoped Classical in
/--
WOWII [Conjecture 74](https://www.uhd.edu/academics/sciences/mathematics-statistics/wowii/index.html)
claims that for a simple connected graph $G$,
$$\mathrm{tree}(G) \ge \left\lceil 2 \, \mathrm{dist}_{\mathrm{avg}}(B, V) \right\rceil,$$
where $\mathrm{tree}(G)$ is the order of a largest induced tree, $B$ is the periphery (the vertices
of maximum eccentricity), and $\mathrm{dist}_{\mathrm{avg}}(B, V)$ is the average of the positive
distances from a vertex of $B$ to a vertex.

The claim is false: for the net (a triangle with a leaf at each corner, $6$ vertices),
$\mathrm{tree} = 4$, while $B$ is the three leaves and $\mathrm{dist}_{\mathrm{avg}}(B, V) = 11/5$,
so the right side is $5$.
-/
theorem conjecture74 :
    ¬ ∀ (α : Type) [Fintype α] [DecidableEq α] (G : SimpleGraph α) [DecidableRel G.Adj],
      G.Connected →
      let B := Finset.univ.filter fun v => v ∈ G.maxEccentricityVertices
      let PB := (B ×ˢ Finset.univ).filter fun p => 0 < G.dist p.1 p.2
      let avgB := (∑ p ∈ PB, (G.dist p.1 p.2 : ℝ)) / PB.card
      (⌈2 * avgB⌉ : ℤ) ≤ G.largestInducedTreeSize := by
  sorry

end WrittenOnTheWallII.GraphConjecture74

namespace WrittenOnTheWallII.GraphConjecture75

open SimpleGraph

open scoped Classical in
/--
WOWII [Conjecture 75](https://www.uhd.edu/academics/sciences/mathematics-statistics/wowii/index.html)
claims that for a simple connected graph $G$,
$$\mathrm{tree}(G) \ge \frac{b(G)}{\lfloor \deg_{\mathrm{avg}}(G) \rfloor},$$
where $\mathrm{tree}(G)$ is the order of a largest induced tree, $b(G)$ is the order of a largest
induced bipartite subgraph, and $\deg_{\mathrm{avg}}(G)$ is the average degree. The statement
assumes at least two vertices, so that $\lfloor \deg_{\mathrm{avg}}(G) \rfloor \ge 1$.

The claim is false. Take the vertices $0, \dots, 22$ and join each vertex $v \ge 6$ to two
consecutive vertices of $0, \dots, 5$: $6, 7$ to $0, 1$; $8, \dots, 11$ to $1, 2$; $12, \dots, 16$
to $2, 3$; $17, \dots, 20$ to $3, 4$; and $21, 22$ to $4, 5$. The graph is bipartite, so $b = 23$.
It has $34$ edges, so $\lfloor \deg_{\mathrm{avg}} \rfloor = \lfloor 68/23 \rfloor = 2$ and the
right side is $23/2$. An induced tree with no vertex among $0, \dots, 5$ is a single vertex, since
the other vertices are pairwise non-adjacent. Otherwise the vertices of $0, \dots, 5$ in the tree
form an interval $i, \dots, j$, since leaving out a vertex in between disconnects the two sides. If
both vertices of a consecutive pair are kept, at most one of their common neighbours is kept. If
only one of them is kept, all their common neighbours can be leaves. The group just before $i$ has
at most $2i$ vertices and the group just after $j$ at most $2(5 - j)$. So the tree has at most
$2(j - i) + 1 + 2i + 2(5 - j) = 11$ vertices, and the path $0, 6, 1, 8, 2, 12, 3, 17, 4, 21, 5$
attains $\mathrm{tree} = 11$.
-/
theorem conjecture75 :
    ¬ ∀ (α : Type) [Fintype α] [DecidableEq α] [Nontrivial α]
      (G : SimpleGraph α) [DecidableRel G.Adj],
      G.Connected →
      let degAvg := (∑ v, (G.degree v : ℝ)) / Fintype.card α
      G.b / (⌊degAvg⌋ : ℝ) ≤ G.largestInducedTreeSize := by
  sorry

end WrittenOnTheWallII.GraphConjecture75

namespace WrittenOnTheWallII.GraphConjecture77

open SimpleGraph

open scoped Classical in
/--
WOWII [Conjecture 77](https://www.uhd.edu/academics/sciences/mathematics-statistics/wowii/index.html)
claims that for a simple connected graph $G$,
$$\mathrm{tree}(G) \ge \mathrm{dist}_{\mathrm{avg}}(C, V) + \mathrm{ecc}(B) + 1,$$
where $\mathrm{tree}(G)$ is the order of a largest induced tree, $C$ is the center,
$\mathrm{dist}_{\mathrm{avg}}(C, V)$ is the average of the positive distances from a vertex of $C$
to a vertex, $B$ is the periphery, and $\mathrm{ecc}(B)$ is the largest distance from a vertex
outside $B$ to $B$.

The claim is false: for the bull (a triangle with a leaf at two of its corners, $5$ vertices),
$\mathrm{tree} = 4$, while $\mathrm{dist}_{\mathrm{avg}}(C, V) = 4/3$ and $\mathrm{ecc}(B) = 2$, so
the right side is $13/3$.
-/
theorem conjecture77 :
    ¬ ∀ (α : Type) [Fintype α] [DecidableEq α] (G : SimpleGraph α) [DecidableRel G.Adj],
      G.Connected →
      let C := Finset.univ.filter fun v => v ∈ G.center
      let B := Finset.univ.filter fun v => v ∈ G.maxEccentricityVertices
      let PC := (C ×ˢ Finset.univ).filter fun p => 0 < G.dist p.1 p.2
      let avgC := (∑ p ∈ PC, (G.dist p.1 p.2 : ℝ)) / PC.card
      let eccB := (Finset.univ.filter fun v => v ∉ B).sup fun v =>
        sInf {d | ∃ x ∈ B, G.dist x v = d}
      avgC + eccB + 1 ≤ G.largestInducedTreeSize := by
  sorry

end WrittenOnTheWallII.GraphConjecture77

namespace WrittenOnTheWallII.GraphConjecture78

open SimpleGraph

open scoped Classical in
/--
WOWII [Conjecture 78](https://www.uhd.edu/academics/sciences/mathematics-statistics/wowii/index.html)
claims that for a simple connected graph $G$,
$$\mathrm{tree}(G) \ge \left\lceil \frac{\mathrm{path}(G)}{3} + \lambda_{\max}(G) - 1 \right\rceil,$$
where $\mathrm{tree}(G)$ is the order of a largest induced tree, $\mathrm{path}(G)$ is the order of a
largest induced path, and $\lambda_{\max}(G)$ is the largest independence number of the subgraph
induced by the neighbours of a vertex. The maximum is attained, so the claim says that every
vertex $v$ satisfies the bound with $\lambda(v)$ in place of $\lambda_{\max}(G)$.

The claim is false. Take the vertices $0, \dots, 9$ and the edges $06, 07, 09, 16, 18,
19, 27, 29, 38, 39, 49, 59, 69, 79$. Here $\mathrm{tree} = 7$, $\mathrm{path} = 7$ and
$\lambda(9) = 6$, so the right side is $\lceil 22/3 \rceil = 8$.
-/
theorem conjecture78 :
    ¬ ∀ (α : Type) [Fintype α] [DecidableEq α] (G : SimpleGraph α) [DecidableRel G.Adj],
      G.Connected →
      ∀ v, (⌈(path G : ℝ) / 3 + indepNeighborsCard G v - 1⌉ : ℤ) ≤ G.largestInducedTreeSize := by
  sorry

end WrittenOnTheWallII.GraphConjecture78

namespace WrittenOnTheWallII.GraphConjecture79

open SimpleGraph

open scoped Classical in
/--
WOWII [Conjecture 79](https://www.uhd.edu/academics/sciences/mathematics-statistics/wowii/index.html)
claims that for a simple connected graph $G$,
$$\mathrm{tree}(G) \ge (n \bmod 2) \left\lceil 2 \, \mathrm{dist}_{\mathrm{avg}}(G) \right\rceil,$$
where $\mathrm{tree}(G)$ is the order of a largest induced tree, $n$ is the number of vertices, and
$\mathrm{dist}_{\mathrm{avg}}(G)$ is the average distance between two distinct vertices.

The claim is false. Take the vertices $0, \dots, 10$ and the edges $0\text{-}4$, $0\text{-}8$,
$1\text{-}5$, $1\text{-}8$, $1\text{-}9$, $1\text{-}10$, $2\text{-}6$, $2\text{-}9$, $3\text{-}7$, $3\text{-}10$,
$4\text{-}8$, $6\text{-}9$, $7\text{-}10$, $8\text{-}9$, $8\text{-}10$, $9\text{-}10$. Here $\mathrm{tree} = 4$ and
$\mathrm{dist}_{\mathrm{avg}} = 112/55$, so the right side is $\lceil 224/55 \rceil = 5$.
-/
theorem conjecture79 :
    ¬ ∀ (α : Type) [Fintype α] [DecidableEq α] (G : SimpleGraph α) [DecidableRel G.Adj],
      G.Connected →
      ((Fintype.card α % 2 : ℕ) : ℤ) * ⌈2 * G.averageDistance⌉ ≤ G.largestInducedTreeSize := by
  sorry

end WrittenOnTheWallII.GraphConjecture79

namespace WrittenOnTheWallII.GraphConjecture81

open SimpleGraph

open scoped Classical in
/--
WOWII [Conjecture 81](https://www.uhd.edu/academics/sciences/mathematics-statistics/wowii/index.html)
claims that for a simple connected graph $G$,
$$\mathrm{tree}(G) \ge \left\lceil \sqrt{2 \left(1 + \sqrt{|N(A)|}\right)} \right\rceil,$$
where $\mathrm{tree}(G)$ is the order of a largest induced tree, $A$ is the set of vertices of
minimum degree, and $N(A)$ is the set of vertices adjacent to a vertex of $A$.

The statement assumes at least two vertices, since for $K_1$ the right side is $2$ while
$\mathrm{tree}(K_1) = 1$.

The claim is false already for $K_2$: $\mathrm{tree}(K_2) = 2$, while $|N(A)| = 2$, so the right
side is $\lceil \sqrt{2 + 2\sqrt{2}} \rceil = 3$.
-/
theorem conjecture81 :
    ¬ ∀ (α : Type) [Fintype α] [DecidableEq α] [Nontrivial α] (G : SimpleGraph α)
      [DecidableRel G.Adj], G.Connected →
      let A := Finset.univ.filter fun v => G.degree v = G.minDegree
      let NA := Finset.univ.filter fun v => ∃ u ∈ A, G.Adj u v
      (⌈Real.sqrt (2 * (1 + Real.sqrt NA.card))⌉ : ℤ) ≤ G.largestInducedTreeSize := by
  sorry

end WrittenOnTheWallII.GraphConjecture81

namespace WrittenOnTheWallII.GraphConjecture82

open SimpleGraph

open scoped Classical in
/--
WOWII [Conjecture 82](https://www.uhd.edu/academics/sciences/mathematics-statistics/wowii/index.html)
claims that for a simple connected graph $G$,
$$\mathrm{tree}(G) \ge 2 \left\lceil \tfrac{1}{3} \bigl(2 \, \mathrm{ecc}(B) + 1\bigr) \right\rceil,$$
where $\mathrm{tree}(G)$ is the order of a largest induced tree, $B$ is the periphery (the vertices of
maximum eccentricity), and $\mathrm{ecc}(B)$ is the largest distance from a vertex outside $B$ to $B$.
The statement assumes at least two vertices, because it fails trivially for $K_1$.

The claim is false. Take the vertices $0, \dots, 10$ and the edges $0\text{-}6$, $0\text{-}7$,
$0\text{-}10$, $1\text{-}6$, $1\text{-}8$, $2\text{-}7$, $3\text{-}8$, $4\text{-}9$, $4\text{-}10$, $5\text{-}9$,
$6\text{-}10$. Here $\mathrm{tree} = 8$, $B = \{3, 5\}$ and $\mathrm{ecc}(B) = 6$, so the right side is
$2 \lceil 13/3 \rceil = 10$.
-/
theorem conjecture82 :
    ¬ ∀ (α : Type) [Fintype α] [DecidableEq α] [Nontrivial α] (G : SimpleGraph α) [DecidableRel G.Adj],
      G.Connected →
      let B := Finset.univ.filter fun v => v ∈ G.maxEccentricityVertices
      let eccB := (Finset.univ.filter fun v => v ∉ B).sup fun v =>
        sInf {d | ∃ x ∈ B, G.dist x v = d}
      2 * ⌈((2 * eccB + 1 : ℕ) : ℝ) / 3⌉ ≤ (G.largestInducedTreeSize : ℤ) := by
  sorry

end WrittenOnTheWallII.GraphConjecture82

namespace WrittenOnTheWallII.GraphConjecture83

open SimpleGraph

open scoped Classical in
/--
WOWII [Conjecture 83](https://www.uhd.edu/academics/sciences/mathematics-statistics/wowii/index.html)
claims that for a simple connected graph $G$,
$$\mathrm{tree}(G) \ge 1 + \mathrm{dist}_{\mathrm{avg}}(C, V) \cdot \lambda_{\min}(G),$$
where $\mathrm{tree}(G)$ is the order of a largest induced tree, $C$ is the center,
$\mathrm{dist}_{\mathrm{avg}}(C, V)$ is the average of the positive distances from a vertex of $C$
to a vertex, and $\lambda_{\min}(G)$ is the smallest independence number of the subgraph induced by
the neighbours of a vertex. The minimum is attained, so the claim says that some vertex $v$
satisfies the bound with $\lambda(v)$ in place of $\lambda_{\min}(G)$.

The claim is false already for the $4$-cycle: $\mathrm{tree}(C_4) = 3$, while
$\mathrm{dist}_{\mathrm{avg}}(C, V) = 4/3$ and $\lambda_{\min} = 2$, so the right side is $11/3$.
-/
theorem conjecture83 :
    ¬ ∀ (α : Type) [Fintype α] [DecidableEq α] (G : SimpleGraph α) [DecidableRel G.Adj],
      G.Connected →
      let C := Finset.univ.filter fun v => v ∈ G.center
      let PC := (C ×ˢ Finset.univ).filter fun p => 0 < G.dist p.1 p.2
      let avgC := (∑ p ∈ PC, (G.dist p.1 p.2 : ℝ)) / PC.card
      ∃ v, 1 + avgC * indepNeighborsCard G v ≤ G.largestInducedTreeSize := by
  sorry

end WrittenOnTheWallII.GraphConjecture83
