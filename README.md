# Written on the Wall II: refuted conjectures on induced forests, induced trees and total domination

Lean 4.36.0 proofs that 43 conjectures from E. DeLaVina's list
[*Written on the Wall II, Conjectures of Graffiti.pc*](https://www.uhd.edu/academics/sciences/mathematics-statistics/wowii/index.html) are false.
The register lists each of them as closed by a counterexample. Every proof exhibits a finite graph on `Fin n` that violates
the conjectured bound.

The repository has two parts, each with its own Challenge, Solution and Comparator configuration.

| part | conjectures | Challenge | configuration | metadata |
|---|---:|---|---|---|
| forest number and tree number | 24 | `ForestTreeChallenge.lean` | `comparator-forest-tree.json` | `metadata/forest-tree/formalization.yaml` |
| total domination number | 19 | `TotalDominationChallenge.lean` | `comparator-total-domination.json` | `metadata/total-domination/formalization.yaml` |

The statements and the definitions are those of [Formal Conjectures](https://github.com/google-deepmind/formal-conjectures)
(`FormalConjectures/WrittenOnTheWallII` and `FormalConjecturesForMathlib/Combinatorics/SimpleGraph`). The docstring of each
statement gives the conjecture, its notation and a counterexample.

## Lower bounds on the forest number f and the tree number

`f` is the order of a largest induced forest, `tree` the order of a largest induced tree. Each conjecture says that the left
side is at least the bound.

| WOWII | graph in the docstring | order | left side | bound |
|---|---|---:|---|---|
| 38 | explicit bipartite graph | 10 | $f = 6$ | $\lceil (3 + 10)/2 \rceil = 7$ |
| 39 | the register's picture (see the file) | 24 | $f = 21$ | $20 + \lceil 212/207 \rceil = 22$ |
| 42 | explicit graph | 10 | $f = 7$ | $\lceil 190/27 \rceil = 8$ |
| 43 | explicit bipartite graph | 10 | $f = 6$ | $\lfloor \sqrt{6 \cdot 9} \rfloor = 7$ |
| 44 | explicit graph | 11 | $f = 9$ | $7 + \lfloor 34/11 \rfloor = 10$ |
| 46 | $K_7$ with a path of six vertices at one vertex | 13 | $f = 8$ | $\lfloor 8 - 1 + 6/3 \rfloor = 9$ |
| 49 | $K_7$ with a pendant vertex | 8 | $f = 3$ | $\lceil 2 + \sqrt{42}/6 \rceil = 4$ |
| 51 | explicit graph (edge list in the file) | 9 | $f = 5$ | $4 + \lfloor 6/3 \rfloor = 6$ |
| 52 | explicit graph | 9 | $f = 4$ | $\lceil 9/2 \rceil = 5$ |
| 53 | explicit graph | 10 | $f = 7$ | $2 \lceil 8 / (13/5) \rceil = 8$ |
| 55 | explicit 4-regular graph | 8 | $f = 4$ | $\lceil 17/3 \rceil = 6$ |
| 56 | explicit graph | 10 | $f = 4$ | $\lceil \sqrt{3 \cdot 29/5} \rceil = 5$ |
| 69 | triangle with leaves, plus two vertices joined to the triangle and a ninth vertex | 9 | $\mathrm{tree} = 4$ | $3 + \lfloor \sqrt{4} \rfloor = 5$ |
| 70 | explicit graph | 11 | $\mathrm{tree} = 7$ | $\lfloor 2 \rfloor + 6 = 8$ |
| 71 | the register's picture (see the file) | 27 | $\mathrm{tree} = 16$ | $\lfloor 163/78 \rfloor + 15 = 17$ |
| 73 | explicit graph | 11 | $\mathrm{tree} = 7$ | $\lfloor 49/22 \rfloor + 6 = 8$ |
| 74 | the net | 6 | $\mathrm{tree} = 4$ | $\lceil 22/5 \rceil = 5$ |
| 75 | six centres joined through groups of common neighbours | 23 | $\mathrm{tree} = 11$ | $23 / \lfloor 68/23 \rfloor = 23/2$ |
| 77 | the bull | 5 | $\mathrm{tree} = 4$ | $4/3 + 2 + 1$ |
| 78 | explicit graph | 10 | $\mathrm{tree} = 7$ | $\lceil 7/3 + 6 - 1 \rceil = 8$ |
| 79 | explicit graph | 11 | $\mathrm{tree} = 4$ | $\lceil 224/55 \rceil = 5$ |
| 81 | $K_2$ | 2 | $\mathrm{tree} = 2$ | $\lceil \sqrt{2 + 2\sqrt 2} \rceil = 3$ |
| 82 | explicit graph | 11 | $\mathrm{tree} = 8$ | $2 \lceil 13/3 \rceil = 10$ |
| 83 | $C_4$ | 4 | $\mathrm{tree} = 3$ | $1 + (4/3) \cdot 2$ |

## Total domination number

Each conjecture says that the total domination number is at most the bound (connected graphs with more than two vertices):

| WOWII | graph in the docstring | order | total domination number | bound |
|---|---|---:|---|---|
| 283 | path $p_0 \dots p_8$, a $C_5$ joined to each even $p_i$, a leaf at $p_4$ | 35 | 17 | $\lvert N(A) \rvert + \mu = 1 + 15$ |
| 284 | same graph | 35 | 17 | $\lvert A \rvert + \mu = 1 + 15$ |
| 286 | diamond with a leaf, a pendant $P_2$ at each vertex | 15 | 10 | $\mu + 2 = 9$ |
| 289 | four $C_5$ in a row joined by single edges | 20 | 10 | $p + \lceil b/2 \rceil = 1 + 8$ |
| 292 | $K_{1,5}$ with a pendant $P_2$ at each vertex (a tree) | 18 | 12 | $k + \mathrm{res} = 3 + 8$ |
| 293 | $K_{12}$ minus a perfect matching, a pendant $P_2$ at each vertex | 36 | 24 | $2 \cdot 11$ |
| 300 | $K_4$ with a leaf, a pendant $P_2$ at each vertex | 15 | 10 | $(15 + 4)/2$ |
| 303 | $K_5$ plus a path of length 3 between two vertices, a pendant $P_2$ at each vertex | 21 | 14 | $33/7 + 9$ |
| 311 | a vertex joined by an edge to one vertex of each of three copies of $K_4$ | 13 | 4 | $\mathrm{rad} + 1 = 2 + 1$ |
| 312 | $K_5$ with a pendant $P_2$ at each vertex | 15 | 10 | $2 + 6$ |
| 313 | four vertical triangulated ladders (3, 5, 5, 3 squares) standing on a common base path, a leaf at each end | 42 | 15 | $12 + 2$ |

The next conjectures are about trees with more than two vertices. 336 and 339 are upper bounds; the others are lower bounds.

| WOWII | graph in the docstring | order | total domination number | bound |
|---|---|---:|---|---|
| 336 | 21-vertex tree (see the file); no edge joins vertices of equal degree | 21 | 10 | $2 + 7 + 0$ |
| 339 | 19-vertex tree: a vertex with five branches (see the file) | 19 | 10 | $3 + 1 \cdot 6$ |
| 358 | path $x_1 \dots x_{15}$ with leaves at $x_4, x_7, x_9, x_{12}$ | 19 | 9 | $7/2 + 6$ |
| 359 | same tree | 19 | 9 | $7/2 + 6$ |
| 368 | path $b_1 b_2 b_3$, paths $b_i c_i t_i$, leaves at each $c_i$ and $t_i$ (29 vertices) | 29 | 6 | $1 + 6$ |
| 374 | 12-vertex spider: legs $0\text{-}1\text{-}2$, $0\text{-}3\text{-}4$ and seven leaves at $0$ | 12 | 3 | $5/2 + 1$ |
| 375 | $P_5$ | 5 | 3 | $2 + 2$ |
| 378 | a degree-3 vertex with two leaves and a path of length 2 | 5 | 2 | $1 + 3/2$ |

## The Lean proofs

For 55 and 374 the Lean proof uses a smaller graph than the docstring: a 7-vertex graph for 55 (largest induced forest 4, bound 5) and the path on 4 vertices for 374.

Each graph is given by an edge list. The proofs use short certificates that the kernel checks with `decide`:

- Upper bounds on the forest number: a list of cycles such that every large enough vertex set contains one of them, or a clique.
- Upper bounds on the tree number: such cycles together with cuts. For 71 and 75 the cuts leave a small counting problem for `omega`.
- Lower bounds on the total domination number: sets of vertices with pairwise disjoint neighbourhoods, integer weights with a bounded
  sum on every neighbourhood, or, for 283, 284 and 313, one inequality per vertex and `omega`.
- Upper bounds on the matching number: a vertex cover together with odd sets.
- Distances: a table that changes by at most one along every edge and strictly decreases toward the source.

`WowiiRefutations/FC` contains the modules of `FormalConjecturesForMathlib` that the proofs use, with their import paths changed.
One supporting lemma, `havelHakimiStep_length_cons` (used only for the termination of `residueAux`), has a different proof, because
Comparator needs the same proof term in Challenge and Solution.
All proofs use only the axioms `propext`, `Classical.choice` and `Quot.sound`.

## Scope

The results are refutations of the statements as formalised. They do not claim that the graphs are smallest, and they do not
claim novelty: the register already lists the conjectures as closed.

## How this was made

The counterexamples were found by computer searches (Python, C, nauty, Wolfram Language) run by AI agents under the author's direction: Claude (Anthropic, in Claude Code), and Codex (OpenAI) for conjectures 46 and 75. Claude wrote the Lean proofs. The graphs in 39 and 71 are the register's own; the tree in 368 has the shape of the register's own.

The Lean statements were reviewed in Formal Conjectures pull requests 10159, 10160 and 10162 (reviewers bocowgill and codrut3, and automated review). The Lean proofs have been checked by Lean, not by an independent human reader.

## Build

```
lake exe cache get
lake build
```

## Licence

Apache-2.0. The definitions, the statements and `WowiiRefutations/FC` are copied from Formal Conjectures
(Copyright The Formal Conjectures Authors, Apache-2.0).
