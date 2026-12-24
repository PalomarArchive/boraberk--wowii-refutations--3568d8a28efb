/-
Copyright 2026 The Formal Conjectures Authors and Bora Berk Akdeniz.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Algebra.Order.Archimedean.Real.Basic
public import Mathlib.Algebra.Order.Floor.Ring
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Basic.Real.Basic
public import Mathlib.Combinatorics.SimpleGraph.Acyclic
public import Mathlib.Combinatorics.SimpleGraph.Clique
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
public import Mathlib.Combinatorics.SimpleGraph.Diam
public import Mathlib.Combinatorics.SimpleGraph.Finite
public import Mathlib.Combinatorics.SimpleGraph.Matching
public import Mathlib.Combinatorics.SimpleGraph.Paths
public import Mathlib.Combinatorics.SimpleGraph.Prod
public import Mathlib.Data.ENat.Lattice
public import Mathlib.Data.Finset.Sort
public import Mathlib.Data.Multiset.Sort
public import Mathlib.Data.Set.Card
public import Mathlib.Order.CompletePartialOrder
public import Mathlib.Order.Lattice.Nat

/-!
# Written on the Wall II: 19 refuted bounds on the total domination number

*Reference:* [E. DeLaVina, Written on the Wall II, Conjectures of Graffiti.pc](https://www.uhd.edu/academics/sciences/mathematics-statistics/wowii/index.html)

Conjectures 283, 284, 286, 289, 292, 293, 300, 303, 311, 312, 313, 336, 339, 358, 359, 368, 374,
375, 378. Each theorem says that the conjecture is false. The docstring gives the conjecture, its
notation, and a finite graph that violates it. The definitions are copied from
`FormalConjecturesForMathlib/Combinatorics/SimpleGraph` and the statements from Formal Conjectures
(https://github.com/google-deepmind/formal-conjectures).
-/

@[expose] public section

namespace SimpleGraph

section Degrees

variable {α : Type*} [Fintype α] [DecidableEq α]

/-- The degree sequence of a graph, sorted in nondecreasing order. -/
noncomputable def degreeSequence (G : SimpleGraph α) [DecidableRel G.Adj] : List ℕ :=
  (Finset.univ.val.map fun v : α => G.degree v).sort (· ≤ ·)

/-- The number of triangles (3-cliques) of `G` incident to vertex `v`:
the number of 3-element cliques containing `v`. -/
noncomputable def numTrianglesAtVertex (G : SimpleGraph α) [DecidableRel G.Adj] (v : α) : ℕ :=
  ((G.cliqueFinset 3).filter (fun s => v ∈ s)).card

end Degrees

section Matching

open Finset List
variable {α : Type*} [Fintype α] [DecidableEq α]

open scoped Classical in
/-- `matchingNumber G` is the size of a maximum matching of `G`. -/
noncomputable def matchingNumber (G : SimpleGraph α) [DecidableRel G.Adj] : ℝ :=
  let matchings := { M : Subgraph G | M.IsMatching }
  sSup (Set.image (fun M => (M.edgeSet.toFinset.card : ℝ)) matchings)

end Matching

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

section PathCover

variable {α : Type*} [Fintype α] [DecidableEq α]

/-- A family of paths covering all vertices without overlaps. -/
def IsPathCover (G : SimpleGraph α) (P : Finset (Finset α)) : Prop :=
  (∀ s1 ∈ P, ∀ s2 ∈ P, s1 ≠ s2 → Disjoint s1 s2) ∧
  (Finset.univ ⊆ P.biUnion id) ∧
  (∀ s ∈ P, ∃ (u v : α) (p : G.Walk u v), p.IsPath ∧ s = p.support.toFinset)

/-- Minimum size of a path cover of `G`. -/
noncomputable def pathCoverNumber (G : SimpleGraph α) : ℕ :=
  sInf { k | ∃ P : Finset (Finset α), P.card = k ∧ IsPathCover G P }

end PathCover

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

/-- A set `D` is a total dominating set if every vertex is adjacent to a vertex
in `D`. -/
def IsTotalDominating (G : SimpleGraph α) (D : Set α) : Prop :=
  ∀ v, ∃ w ∈ D, G.Adj v w

/-- An `n`-total dominating set is a total dominating set with `n` vertices. -/
@[mk_iff]
structure IsTotalNDominatingSet (n : ℕ) (D : Finset α) : Prop where
  isTotalDominating : G.IsTotalDominating D
  card_eq : D.card = n

/-- The total domination number of `G`. -/
noncomputable def totalDominationNumber (G : SimpleGraph α) : ℕ :=
  sInf {n | ∃ D : Finset α, G.IsTotalNDominatingSet n D}

end Domination

section Independence

open Finset
variable {α : Type*} [Fintype α] [DecidableEq α]

/-- Independence number of the neighbourhood of `v`. -/
noncomputable def indepNeighborsCard (G : SimpleGraph α) (v : α) : ℕ :=
  (G.induce (G.neighborSet v)).indepNum

end Independence

section Induced

variable {α : Type*} [Fintype α] [DecidableEq α]

/-- `largestInducedBipartiteSubgraphSize G` is the size of a largest induced
bipartite subgraph of `G`. -/
noncomputable def largestInducedBipartiteSubgraphSize (G : SimpleGraph α) : ℕ :=
  sSup { n | ∃ s : Finset α, (G.induce s).IsBipartite ∧ s.card = n }

/-- `b G` is the number of vertices of a largest induced bipartite subgraph of `G`.
Returned as a real number. -/
noncomputable def b (G : SimpleGraph α) : ℝ :=
  (largestInducedBipartiteSubgraphSize G : ℝ)

end Induced

section Eccentricity

variable {α : Type*} [Fintype α] [DecidableEq α]

/-- The set of vertices of maximum eccentricity. -/
noncomputable def maxEccentricityVertices (G : SimpleGraph α) : Set α :=
  {v : α | G.eccent v = G.ediam}

end Eccentricity

end SimpleGraph

namespace WrittenOnTheWallII.GraphConjecture283

open SimpleGraph

/--
WOWII [Conjecture 283](https://www.uhd.edu/academics/sciences/mathematics-statistics/wowii/index.html)
claims that for a simple connected graph $G$ on $n > 2$ vertices,
$$\gamma_t(G) \le |N(A)| + \mu(G),$$
where $\gamma_t(G)$ is the total domination number, $A$ is the set of vertices of minimum degree,
$N(A)$ is the set of vertices adjacent to a vertex of $A$, and $\mu(G)$ is the matching number.

The claim is false. Take the path $p_0 \dots p_8$, join a $5$-cycle by an edge to each of $p_0$,
$p_2$, $p_4$, $p_6$ and $p_8$, and add a leaf at $p_4$ ($35$ vertices). The leaf is the only vertex
of minimum degree, so $|A| = |N(A)| = 1$. Here $\mu = 15$ and $\gamma_t = 17$, while the right side
is $16$.
-/
theorem conjecture283 :
    ¬ ∀ (α : Type) [Fintype α] [DecidableEq α] (G : SimpleGraph α) [DecidableRel G.Adj],
      G.Connected → 2 < Fintype.card α →
      let A := Finset.univ.filter fun v => G.degree v = G.minDegree
      let NA := Finset.univ.filter fun v => ∃ u ∈ A, G.Adj u v
      (G.totalDominationNumber : ℝ) ≤ NA.card + G.matchingNumber := by
  sorry

end WrittenOnTheWallII.GraphConjecture283

namespace WrittenOnTheWallII.GraphConjecture284

open SimpleGraph

/--
WOWII [Conjecture 284](https://www.uhd.edu/academics/sciences/mathematics-statistics/wowii/index.html)
claims that for a simple connected graph $G$ on $n > 2$ vertices,
$$\gamma_t(G) \le |A| + \mu(G),$$
where $\gamma_t(G)$ is the total domination number, $A$ is the set of vertices of minimum degree,
and $\mu(G)$ is the matching number.

The claim is false. Take the path $p_0 \dots p_8$, join a $5$-cycle by an edge to each of $p_0$,
$p_2$, $p_4$, $p_6$ and $p_8$, and add a leaf at $p_4$ ($35$ vertices). The leaf is the only vertex
of minimum degree, so $|A| = |N(A)| = 1$. Here $\mu = 15$ and $\gamma_t = 17$, while the right side
is $16$.
-/
theorem conjecture284 :
    ¬ ∀ (α : Type) [Fintype α] [DecidableEq α] (G : SimpleGraph α) [DecidableRel G.Adj],
      G.Connected → 2 < Fintype.card α →
      let A := Finset.univ.filter fun v => G.degree v = G.minDegree
      (G.totalDominationNumber : ℝ) ≤ A.card + G.matchingNumber := by
  sorry

end WrittenOnTheWallII.GraphConjecture284

namespace WrittenOnTheWallII.GraphConjecture286

open SimpleGraph

/--
WOWII [Conjecture 286](https://www.uhd.edu/academics/sciences/mathematics-statistics/wowii/index.html)
claims that for a simple connected graph $G$ on $n > 2$ vertices,
$$\gamma_t(G) \le \mu(G) + |\{T(w) : T(w) = T_{\max}\}|,$$
where $\gamma_t(G)$ is the total domination number, $\mu(G)$ is the matching number, $T(v)$ is the
number of triangles at $v$, and $T_{\max}$ is the largest $T(v)$. Read literally, the set has one
element. This statement uses the number of vertices $w$ with $T(w) = T_{\max}$ instead, which is at
least $1$, so it is the weaker claim.

The claim is false. Take the diamond $K_4 - e$, add a leaf at one of its two vertices of degree $3$,
and attach a pendant path with two new vertices at each of these $5$ vertices ($15$ vertices). Here
$\gamma_t = 10$ and $\mu = 7$, and exactly two vertices lie in the largest number of triangles,
namely two. So the right side is $9$.
-/
theorem conjecture286 :
    ¬ ∀ (α : Type) [Fintype α] [DecidableEq α] (G : SimpleGraph α) [DecidableRel G.Adj],
      G.Connected → 2 < Fintype.card α →
      let T := Finset.univ.sup fun v => numTrianglesAtVertex G v
      (G.totalDominationNumber : ℝ) ≤
        G.matchingNumber + (Finset.univ.filter fun v => numTrianglesAtVertex G v = T).card := by
  sorry

end WrittenOnTheWallII.GraphConjecture286

namespace WrittenOnTheWallII.GraphConjecture289

open SimpleGraph

/--
WOWII [Conjecture 289](https://www.uhd.edu/academics/sciences/mathematics-statistics/wowii/index.html)
claims that for a simple connected graph $G$ on $n > 2$ vertices,
$$\gamma_t(G) \le p(G) + \lceil b(G) / 2 \rceil,$$
where $\gamma_t(G)$ is the total domination number, $p(G)$ is the path covering number, and $b(G)$
is the order of a largest induced bipartite subgraph.

The claim is false. Take four $5$-cycles $c^i_0 \dots c^i_4$ ($i = 1, \dots, 4$) and join $c^i_3$ to
$c^{i+1}_2$ for $i = 1, 2, 3$ ($20$ vertices). The graph has a Hamiltonian path, so $p = 1$, and
$b = 16$. Here $\gamma_t = 10$, while the right side is $9$.
-/
theorem conjecture289 :
    ¬ ∀ (α : Type) [Fintype α] [DecidableEq α] (G : SimpleGraph α) [DecidableRel G.Adj],
      G.Connected → 2 < Fintype.card α →
      (G.totalDominationNumber : ℤ) ≤ G.pathCoverNumber + ⌈G.b / 2⌉ := by
  sorry

end WrittenOnTheWallII.GraphConjecture289

namespace WrittenOnTheWallII.GraphConjecture292

open SimpleGraph

/--
WOWII [Conjecture 292](https://www.uhd.edu/academics/sciences/mathematics-statistics/wowii/index.html)
claims that for a simple connected graph $G$ on $n > 2$ vertices,
$$\gamma_t(G) \le k + \mathrm{res}(G),$$
where $\gamma_t(G)$ is the total domination number, $\mathrm{res}(G)$ is the residue, and $k$ is the
first step at which a zero appears in the Havel-Hakimi process: the least $i \ge 0$ such that
applying `havelHakimiStep` $i$ times to the non-increasing degree sequence gives a list that contains
$0$ or is empty.

The claim is false. Take the star $K_{1,5}$ and attach a pendant path with two new vertices at each
of its $6$ vertices ($18$ vertices, a tree). Here $\gamma_t = 12$, while $k = 3$ and the residue is
$8$, so the right side is $11$.
-/
theorem conjecture292 :
    ¬ ∀ (α : Type) [Fintype α] [DecidableEq α] (G : SimpleGraph α) [DecidableRel G.Adj],
      G.Connected → 2 < Fintype.card α →
      let d := (Finset.univ.val.map fun v => G.degree v).sort (· ≥ ·)
      let k := sInf {i | 0 ∈ havelHakimiStep^[i] d ∨ havelHakimiStep^[i] d = []}
      G.totalDominationNumber ≤ k + G.residue := by
  sorry

end WrittenOnTheWallII.GraphConjecture292

namespace WrittenOnTheWallII.GraphConjecture293

open SimpleGraph

/--
WOWII [Conjecture 293](https://www.uhd.edu/academics/sciences/mathematics-statistics/wowii/index.html)
claims that for a simple connected graph $G$ on $n > 2$ vertices,
$$\gamma_t(G) \le 2 \, \mathrm{res}(G),$$
where $\gamma_t(G)$ is the total domination number and $\mathrm{res}(G)$ is the residue.

The claim is false. Take $K_{12}$ minus a perfect matching and attach a pendant path with two new
vertices at each of its $12$ vertices ($36$ vertices). Here $\gamma_t = 24$ and the residue is $11$,
so the right side is $22$.
-/
theorem conjecture293 :
    ¬ ∀ (α : Type) [Fintype α] [DecidableEq α] (G : SimpleGraph α) [DecidableRel G.Adj],
      G.Connected → 2 < Fintype.card α →
      G.totalDominationNumber ≤ 2 * G.residue := by
  sorry

end WrittenOnTheWallII.GraphConjecture293

namespace WrittenOnTheWallII.GraphConjecture300

open SimpleGraph

/--
WOWII [Conjecture 300](https://www.uhd.edu/academics/sciences/mathematics-statistics/wowii/index.html)
claims that for a simple connected graph $G$ on $n > 2$ vertices,
$$\gamma_t(G) \le \frac{1}{2} \left(n + |\{v : \bar\lambda(v) = \bar\lambda_{\min}\}|\right),$$
where $\gamma_t(G)$ is the total domination number, $\bar\lambda(v)$ is the independence number of
the neighbourhood of $v$ in the complement $\overline{G}$, and $\bar\lambda_{\min}$ is its smallest
value.

The claim is false. Take $K_4$ with a leaf and attach a pendant path with two new vertices at each
of its $5$ vertices ($15$ vertices). Here $\gamma_t = 10$. In the complement the smallest local
independence is $2$, attained by $4$ vertices, so the right side is $19/2$.
-/
theorem conjecture300 :
    ¬ ∀ (α : Type) [Fintype α] [DecidableEq α] (G : SimpleGraph α) [DecidableRel G.Adj],
      G.Connected → 2 < Fintype.card α →
      let M := Finset.univ.filter fun v =>
        ∀ w, indepNeighborsCard Gᶜ v ≤ indepNeighborsCard Gᶜ w
      (G.totalDominationNumber : ℝ) ≤ (Fintype.card α + M.card) / 2 := by
  sorry

end WrittenOnTheWallII.GraphConjecture300

namespace WrittenOnTheWallII.GraphConjecture303

open SimpleGraph

open scoped Classical in
/--
WOWII [Conjecture 303](https://www.uhd.edu/academics/sciences/mathematics-statistics/wowii/index.html)
claims that for a simple connected graph $G$ on $n > 2$ vertices,
$$\gamma_t(G) \le \deg_{\mathrm{avg}}(C) + |\{v : \bar\lambda(v) = \bar\lambda_{\max}\}|,$$
where $\gamma_t(G)$ is the total domination number, $C$ is the center of $G$,
$\deg_{\mathrm{avg}}(C)$ is the average degree in $G$ of the vertices of $C$, $\bar\lambda(v)$ is
the independence number of the neighbourhood of $v$ in the complement $\overline{G}$, and
$\bar\lambda_{\max}$ is its largest value.

The claim is false. Take $K_5$, join two of its vertices by a new path of length $3$, and attach a
pendant path with two new vertices at each of these $7$ vertices ($21$ vertices). Here
$\gamma_t = 14$. The center has $7$ vertices with average degree $33/7$, and in the complement the
largest local independence is $5$, attained by $9$ vertices. So the right side is $96/7$.
-/
theorem conjecture303 :
    ¬ ∀ (α : Type) [Fintype α] [DecidableEq α] (G : SimpleGraph α) [DecidableRel G.Adj],
      G.Connected → 2 < Fintype.card α →
      let C := Finset.univ.filter fun v => v ∈ G.center
      let M := Finset.univ.filter fun v =>
        ∀ w, indepNeighborsCard Gᶜ w ≤ indepNeighborsCard Gᶜ v
      (G.totalDominationNumber : ℝ) ≤ (∑ v ∈ C, (G.degree v : ℝ)) / C.card + M.card := by
  sorry

end WrittenOnTheWallII.GraphConjecture303

namespace WrittenOnTheWallII.GraphConjecture311

open SimpleGraph

/--
WOWII [Conjecture 311](https://www.uhd.edu/academics/sciences/mathematics-statistics/wowii/index.html)
claims that for a simple connected graph $G$ on $n > 2$ vertices,
$$\gamma_t(G) \le \mathrm{rad}(G) + |\{v : K(v) = K_{\min}\}|,$$
where $\gamma_t(G)$ is the total domination number, $\mathrm{rad}(G)$ is the radius, $K(v)$ is the
number of copies of $K_4$ that contain $v$, and $K_{\min}$ is the smallest $K(v)$.

The claim is false. Take a vertex $c$ and three copies of $K_4$, and join $c$ by an edge to one
vertex of each copy ($13$ vertices). Here $\gamma_t = 4$. The radius is $2$, and $c$ is the only
vertex in no $K_4$, so the right side is $3$.
-/
theorem conjecture311 :
    ¬ ∀ (α : Type) [Fintype α] [DecidableEq α] (G : SimpleGraph α) [DecidableRel G.Adj],
      G.Connected → 2 < Fintype.card α →
      let K : α → ℕ := fun v => ((G.cliqueFinset 4).filter fun s => v ∈ s).card
      let M := Finset.univ.filter fun v => ∀ w, K v ≤ K w
      (G.totalDominationNumber : ℕ∞) ≤ G.radius + M.card := by
  sorry

end WrittenOnTheWallII.GraphConjecture311

namespace WrittenOnTheWallII.GraphConjecture312

open SimpleGraph

/--
WOWII [Conjecture 312](https://www.uhd.edu/academics/sciences/mathematics-statistics/wowii/index.html)
claims that for a simple connected graph $G$ on $n > 2$ vertices with a vertex of even degree,
$$\gamma_t(G) \le \Delta_{\mathrm{even}}(G) + \alpha(G),$$
where $\gamma_t(G)$ is the total domination number, $\Delta_{\mathrm{even}}(G)$ is the largest even
degree, and $\alpha(G)$ is the independence number.

The claim is false. Take $K_5$ and attach a pendant path with two new vertices at each of its
vertices ($15$ vertices). Here $\gamma_t = 10$, the largest even degree is $2$, and $\alpha = 6$, so
the right side is $8$.
-/
theorem conjecture312 :
    ¬ ∀ (α : Type) [Fintype α] [DecidableEq α] (G : SimpleGraph α) [DecidableRel G.Adj],
      G.Connected → 2 < Fintype.card α →
      (∃ v, Even (G.degree v)) →
      G.totalDominationNumber ≤
        (Finset.univ.filter fun v => Even (G.degree v)).sup (fun v => G.degree v) + G.indepNum := by
  sorry

end WrittenOnTheWallII.GraphConjecture312

namespace WrittenOnTheWallII.GraphConjecture313

open SimpleGraph

/--
WOWII [Conjecture 313](https://www.uhd.edu/academics/sciences/mathematics-statistics/wowii/index.html)
claims that for a simple connected graph $G$ on $n > 2$ vertices,
$$\gamma_t(G) \le \mathrm{diam}(G) + |\{v : T(v) = T_{\min}\}|,$$
where $\gamma_t(G)$ is the total domination number, $T(v)$ is the number of triangles at $v$, and
$T_{\min}$ is the smallest $T(v)$.

The claim is false. Take four vertical ladders with $h_1 = 3$, $h_2 = 5$, $h_3 = 5$ and
$h_4 = 3$ squares. Ladder $t$ has vertices $a_{t,r}$ and $b_{t,r}$ for $0 \le r \le h_t$. Its edges
are $a_{t,r} a_{t,r+1}$, $b_{t,r} b_{t,r+1}$ and $a_{t,r} b_{t,r+1}$ for $r < h_t$, and
$a_{t,r} b_{t,r}$ for $r \le h_t$. Join the ladders at the bottom by the edges $b_{1,0} a_{2,0}$,
$b_{2,0} a_{3,0}$ and $b_{3,0} a_{4,0}$, and add a leaf at $a_{1,0}$ and a leaf at $b_{4,0}$.
This graph has $42$ vertices and $73$ edges. Here $\gamma_t = 15$, and the diameter is $12$,
attained between the tops of the outer ladders. The two leaves are the only vertices in no
triangle, so the right side is $14$.
-/
theorem conjecture313 :
    ¬ ∀ (α : Type) [Fintype α] [DecidableEq α] (G : SimpleGraph α) [DecidableRel G.Adj],
      G.Connected → 2 < Fintype.card α →
      let M := Finset.univ.filter fun v => ∀ w, numTrianglesAtVertex G v ≤ numTrianglesAtVertex G w
      G.totalDominationNumber ≤ G.diam + M.card := by
  sorry

end WrittenOnTheWallII.GraphConjecture313

namespace WrittenOnTheWallII.GraphConjecture336

open SimpleGraph

open scoped Classical in
/--
WOWII [Conjecture 336](https://www.uhd.edu/academics/sciences/mathematics-statistics/wowii/index.html)
claims that for a tree $T$ on $n > 2$ vertices,
$$\gamma_t(T) \le \mathrm{isolates}(\langle S \rangle) + \gamma(T) + |E_B(T)|,$$
where $\gamma_t(T)$ and $\gamma(T)$ are the total domination and domination numbers, $S$ is the set
of support vertices (the vertices adjacent to a leaf), $\mathrm{isolates}(\langle S \rangle)$ is the
number of vertices of $S$ with no neighbour in $S$, and $E_B(T)$ is the set of edges whose two ends
have the same degree.

The claim is false. Take a vertex $r$ with three neighbours $a$, $b$, $c$. Give $a$ a neighbour $x$
with two further neighbours $y_1$, $y_2$, and join each $y_i$ to a vertex $z_i$ that carries two
leaves. Give each of $b$ and $c$ a neighbour $s$ that carries a leaf and a pendant path of length
$2$ ($21$ vertices). Here $\gamma_t = 10$, while $\mathrm{isolates}(\langle S \rangle) = 2$,
$\gamma = 7$ and no edge joins two vertices of the same degree, so the right side is $9$.
-/
theorem conjecture336 :
    ¬ ∀ (α : Type) [Fintype α] [DecidableEq α] (G : SimpleGraph α) [DecidableRel G.Adj],
      G.IsTree → 2 < Fintype.card α →
      let S := Finset.univ.filter fun v => ∃ u, G.Adj v u ∧ G.degree u = 1
      let EB := G.edgeFinset.filter fun e => ∀ u ∈ e, ∀ v ∈ e, G.degree u = G.degree v
      G.totalDominationNumber ≤
        (S.filter fun v => ∀ u ∈ S, ¬ G.Adj v u).card + G.dominationNumber + EB.card := by
  sorry

end WrittenOnTheWallII.GraphConjecture336

namespace WrittenOnTheWallII.GraphConjecture339

open SimpleGraph

open scoped Classical in
/--
WOWII [Conjecture 339](https://www.uhd.edu/academics/sciences/mathematics-statistics/wowii/index.html)
claims that for a tree $T$ on $n > 2$ vertices,
$$\gamma_t(T) \le \mathrm{ecc}(B) + \mathrm{modemax}(T) \, \gamma(T),$$
where $\gamma_t(T)$ and $\gamma(T)$ are the total domination and domination numbers, $B$ is the
periphery (the vertices of maximum eccentricity), $\mathrm{ecc}(B)$ is the largest distance from a
vertex outside $B$ to $B$, and $\mathrm{modemax}(T)$ is the largest most frequent degree.

The claim is false. Take a vertex $r$ with five branches: three paths of length $3$ from $r$; a path
$r u w$ with two leaves at $w$; and a path $r x y$ with one leaf at $x$ and two leaves at $y$
($19$ vertices). Here $\gamma_t = 10$, while the right side is $9$.
-/
theorem conjecture339 :
    ¬ ∀ (α : Type) [Fintype α] [DecidableEq α] (G : SimpleGraph α) [DecidableRel G.Adj],
      G.IsTree → 2 < Fintype.card α →
      let B := Finset.univ.filter fun v => v ∈ G.maxEccentricityVertices
      let eccB := (Finset.univ.filter fun v => v ∉ B).sup fun v =>
        sInf {d | ∃ x ∈ B, G.dist x v = d}
      let f : ℕ → ℕ := fun d => (Finset.univ.filter fun v => G.degree v = d).card
      let modemax :=
        (Finset.univ.filter fun v => ∀ u, f (G.degree u) ≤ f (G.degree v)).sup fun v => G.degree v
      G.totalDominationNumber ≤ eccB + modemax * G.dominationNumber := by
  sorry

end WrittenOnTheWallII.GraphConjecture339

namespace WrittenOnTheWallII.GraphConjecture358

open SimpleGraph

open scoped Classical in
/--
WOWII [Conjecture 358](https://www.uhd.edu/academics/sciences/mathematics-statistics/wowii/index.html)
claims that for a tree $T$ on $n > 2$ vertices,
$$\gamma_t(T) \ge \frac{1}{2} \mathrm{ecc}(C) + \mathrm{isolates}(\langle S \rangle),$$
where $\gamma_t(T)$ is the total domination number, $C$ is the center, $\mathrm{ecc}(C)$ is the
largest distance from a vertex outside $C$ to $C$, $S$ is the set of support vertices (the vertices
adjacent to a leaf), and $\mathrm{isolates}(\langle S \rangle)$ is the number of vertices of $S$
with no neighbour in $S$.

The claim is false. Take the path $x_1 \dots x_{15}$ and add a leaf at each of $x_4$, $x_7$, $x_9$
and $x_{12}$ ($19$ vertices). Here $\gamma_t = 9$, the center is $\{x_8\}$, and
$\mathrm{ecc}(C) = 7$.
The support vertices $x_2, x_4, x_7, x_9, x_{12}, x_{14}$ are pairwise non-adjacent, so the
right side is $7/2 + 6 = 19/2$.
-/
theorem conjecture358 :
    ¬ ∀ (α : Type) [Fintype α] [DecidableEq α] (G : SimpleGraph α) [DecidableRel G.Adj],
      G.IsTree → 2 < Fintype.card α →
      let C := Finset.univ.filter fun v => v ∈ G.center
      let eccC := (Finset.univ.filter fun v => v ∉ C).sup fun v =>
        sInf {d | ∃ x ∈ C, G.dist x v = d}
      let S := Finset.univ.filter fun v => ∃ u, G.Adj v u ∧ G.degree u = 1
      (eccC : ℝ) / 2 + (S.filter fun v => ∀ u ∈ S, ¬ G.Adj v u).card ≤ G.totalDominationNumber := by
  sorry

end WrittenOnTheWallII.GraphConjecture358

namespace WrittenOnTheWallII.GraphConjecture359

open SimpleGraph

open scoped Classical in
/--
WOWII [Conjecture 359](https://www.uhd.edu/academics/sciences/mathematics-statistics/wowii/index.html)
claims that for a tree $T$ on $n > 2$ vertices,
$$\gamma_t(T) \ge \frac{1}{2} \mathrm{ecc}(C) + c(\langle S \cup L \rangle),$$
where $\gamma_t(T)$ is the total domination number, $C$ is the center, $\mathrm{ecc}(C)$ is the
largest distance from a vertex outside $C$ to $C$, $S$ is the set of support vertices (the vertices
adjacent to a leaf), $L$ is the set of leaves, and $c(\langle S \cup L \rangle)$ is the number of
components of the subgraph induced by $S \cup L$.

The claim is false. Take the path $x_1 \dots x_{15}$ and add a leaf at each of $x_4$, $x_7$, $x_9$
and $x_{12}$ ($19$ vertices). Here $\gamma_t = 9$, the center is $\{x_8\}$, and
$\mathrm{ecc}(C) = 7$.
The support vertices $x_2, x_4, x_7, x_9, x_{12}, x_{14}$ are pairwise non-adjacent, so
$\langle S \cup L \rangle$ has $6$ components and the right side is $7/2 + 6 = 19/2$.
-/
theorem conjecture359 :
    ¬ ∀ (α : Type) [Fintype α] [DecidableEq α] (G : SimpleGraph α) [DecidableRel G.Adj],
      G.IsTree → 2 < Fintype.card α →
      let C := Finset.univ.filter fun v => v ∈ G.center
      let eccC := (Finset.univ.filter fun v => v ∉ C).sup fun v =>
        sInf {d | ∃ x ∈ C, G.dist x v = d}
      let SL := Finset.univ.filter fun v => (∃ u, G.Adj v u ∧ G.degree u = 1) ∨ G.degree v = 1
      (eccC : ℝ) / 2 + Nat.card (G.induce (SL : Set α)).ConnectedComponent ≤
        G.totalDominationNumber := by
  sorry

end WrittenOnTheWallII.GraphConjecture359

namespace WrittenOnTheWallII.GraphConjecture368

open SimpleGraph

open scoped Classical in
/--
WOWII [Conjecture 368](https://www.uhd.edu/academics/sciences/mathematics-statistics/wowii/index.html)
claims that for a tree $T$ on $n > 2$ vertices,
$$\gamma_t(T) \ge 1 + k,$$
where $\gamma_t(T)$ is the total domination number and $k$ is the first step of the Havel–Hakimi
process at which a zero appears: start from the degree sequence in non-increasing order, and at each
step remove the largest entry $d$ and subtract one from each of the next $d$ entries.

The claim is false. Take a path $b_1 b_2 b_3$ and attach to each $b_i$ a path $b_i c_i t_i$. Give
$c_1$ two leaves, $c_2$ and $c_3$ three leaves each, and each $t_i$ four leaves ($29$ vertices).
Here $\gamma_t = 6$, attained by $\{c_1, t_1, c_2, t_2, c_3, t_3\}$, and the first zero appears at
step $k = 6$, so the right side is $7$. The register's own counterexample has the same shape.
-/
theorem conjecture368 :
    ¬ ∀ (α : Type) [Fintype α] [DecidableEq α] (G : SimpleGraph α) [DecidableRel G.Adj],
      G.IsTree → 2 < Fintype.card α →
      let s : List ℕ := (Finset.univ.val.map fun v => G.degree v).sort (· ≥ ·)
      let k := sInf {i | 0 ∈ havelHakimiStep^[i] s ∨ havelHakimiStep^[i] s = []}
      1 + k ≤ G.totalDominationNumber := by
  sorry

end WrittenOnTheWallII.GraphConjecture368

namespace WrittenOnTheWallII.GraphConjecture374

open SimpleGraph

open scoped Classical in
/--
WOWII [Conjecture 374](https://www.uhd.edu/academics/sciences/mathematics-statistics/wowii/index.html)
claims that for a tree $T$ on $n > 2$ vertices,
$$\gamma_t(T) \ge \mathrm{dist}_{\mathrm{avg}}(B) + \mathrm{median}(T),$$
where $\gamma_t(T)$ is the total domination number, $B$ is the periphery (the vertices of maximum
eccentricity), $\mathrm{dist}_{\mathrm{avg}}(B)$ is the average distance to $B$ over the vertices
outside $B$, and $\mathrm{median}(T)$ is the median of the degree sequence.

The claim is false. Take the tree on the vertices $0, \dots, 11$ with the edges $01, 12, 03, 34$
and $0i$ for $5 \le i \le 11$. Here $\gamma_t = 3$, $B = \{2, 4\}$,
$\mathrm{dist}_{\mathrm{avg}}(B) = 5/2$ and the median degree is $1$, so the right side is $7/2$.
The tree is still a counterexample if $\mathrm{dist}_{\mathrm{avg}}(B)$ averages over all vertices,
with distance $0$ on $B$: then the right side is $37/12$.
-/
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
        G.totalDominationNumber := by
  sorry

end WrittenOnTheWallII.GraphConjecture374

namespace WrittenOnTheWallII.GraphConjecture375

open SimpleGraph

open scoped Classical in
/--
WOWII [Conjecture 375](https://www.uhd.edu/academics/sciences/mathematics-statistics/wowii/index.html)
claims that for a tree $T$ on $n > 2$ vertices,
$$\gamma_t(T) \ge \mathrm{ecc}(B) + \text{lower median}(T),$$
where $\gamma_t(T)$ is the total domination number, $B$ is the periphery (the vertices of maximum
eccentricity), $\mathrm{ecc}(B)$ is the largest distance from a vertex outside $B$ to $B$, and the
lower median is the entry $d_{\lceil n/2 \rceil}$ of the degree sequence $d_1 \le \dots \le d_n$.

The claim is false already for the path $P_5$. Here $\gamma_t(P_5) = 3$, while
$\mathrm{ecc}(B) = 2$ and the lower median degree is $2$.
-/
theorem conjecture375 :
    ¬ ∀ (α : Type) [Fintype α] [DecidableEq α] (G : SimpleGraph α) [DecidableRel G.Adj],
      G.IsTree → 2 < Fintype.card α →
      let B := Finset.univ.filter fun v => v ∈ G.maxEccentricityVertices
      let eccB := (Finset.univ.filter fun v => v ∉ B).sup fun v =>
        sInf {d | ∃ x ∈ B, G.dist x v = d}
      eccB + (degreeSequence G).getD ((Fintype.card α - 1) / 2) 0 ≤ G.totalDominationNumber := by
  sorry

end WrittenOnTheWallII.GraphConjecture375

namespace WrittenOnTheWallII.GraphConjecture378

open SimpleGraph

open scoped Classical in
/--
WOWII [Conjecture 378](https://www.uhd.edu/academics/sciences/mathematics-statistics/wowii/index.html)
claims that for a tree $T$ on $n > 2$ vertices,
$$\gamma_t(T) \ge c(\langle M \rangle) + \mathrm{dist}_{\mathrm{avg}}(D_2),$$
where $\gamma_t(T)$ is the total domination number, $M$ is the set of vertices of maximum degree,
$c(\langle M \rangle)$ is the number of components of the subgraph induced by $M$, $D_2$ is the set
of vertices of degree $2$, and $\mathrm{dist}_{\mathrm{avg}}(D_2)$ is the average distance to $D_2$
over the vertices outside $D_2$.

Some trees, such as the star on four vertices, have no vertex of degree $2$, and the average
distance to $D_2$ is then undefined. The statement below takes
$\mathrm{dist}_{\mathrm{avg}}(D_2) = 0$ in that case. This is a choice made in the formalization. It
does not affect the refutation, because the tree below has a vertex of degree $2$.

The claim is false. Take a vertex of degree $3$ with two leaves and a path of length $2$ attached
($5$ vertices). Here $\gamma_t = 2$, while $c(\langle M \rangle) = 1$ and
$\mathrm{dist}_{\mathrm{avg}}(D_2) = 3/2$.
-/
theorem conjecture378 :
    ¬ ∀ (α : Type) [Fintype α] [DecidableEq α] (G : SimpleGraph α) [DecidableRel G.Adj],
      G.IsTree → 2 < Fintype.card α →
      let M := Finset.univ.filter fun v => G.degree v = G.maxDegree
      let D2 := Finset.univ.filter fun v => G.degree v = 2
      let O := Finset.univ.filter fun v => v ∉ D2
      Nat.card (G.induce (M : Set α)).ConnectedComponent +
          (∑ v ∈ O, (sInf {d | ∃ x ∈ D2, G.dist x v = d} : ℝ)) / O.card ≤
        G.totalDominationNumber := by
  sorry

end WrittenOnTheWallII.GraphConjecture378
