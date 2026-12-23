/-
Copyright 2026 Bora Berk Akdeniz.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import WowiiRefutations.FC.AnnihilationNumber
public import WowiiRefutations.FC.Degrees
public import WowiiRefutations.FC.Domination
public import WowiiRefutations.FC.Eccentricity
public import WowiiRefutations.FC.Independence
public import WowiiRefutations.FC.Induced
public import WowiiRefutations.FC.LargestInducedTree
public import WowiiRefutations.FC.Matching
public import WowiiRefutations.FC.PathCover
public import WowiiRefutations.FC.Residue
public import WowiiRefutations.FC.VertexDistance
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Combinatorics.SimpleGraph.Acyclic
public import Mathlib.Combinatorics.SimpleGraph.Coloring.Constructions
public import Mathlib.Combinatorics.SimpleGraph.CycleGraph
public import Mathlib.Combinatorics.SimpleGraph.Hamiltonian
public import Mathlib.Tactic

/-!
Helpers for the refutations of WOWII conjectures.
Upper bounds on the largest induced forest or tree come from explicit cycles and cuts that `decide`
checks; the graphs are given by edge lists on `Fin n`.
-/

@[expose] public section

open SimpleGraph

namespace WOWIIRefute

/-- The graph on `Fin n` with the given edge list. -/
def edgeGraph (n : ℕ) (E : List (ℕ × ℕ)) : SimpleGraph (Fin n) :=
  SimpleGraph.fromRel fun i j => (i.val, j.val) ∈ E

instance (n : ℕ) (E : List (ℕ × ℕ)) : DecidableRel (edgeGraph n E).Adj := fun i j =>
  inferInstanceAs (Decidable (i ≠ j ∧ ((i.val, j.val) ∈ E ∨ (j.val, i.val) ∈ E)))

variable {α : Type*} [Fintype α] [DecidableEq α]

/-- A graph is connected if every vertex other than a root has a neighbour of smaller depth. -/
lemma connected_of_parent {V : Type*} [Nonempty V] {G : SimpleGraph V} (r : V) (par : V → V)
    (dep : V → ℕ) (h : ∀ v, v ≠ r → dep (par v) < dep v ∧ G.Adj (par v) v) : G.Connected := by
  have key : ∀ m, ∀ v, dep v = m → G.Reachable r v := by
    intro m
    induction m using Nat.strong_induction_on with
    | _ m ih =>
      intro v hv
      by_cases hvr : v = r
      · subst hvr; rfl
      · obtain ⟨h1, h2⟩ := h v hvr
        exact (ih _ (hv ▸ h1) _ rfl).trans h2.reachable
  exact ⟨fun u v => (key _ u rfl).symm.trans (key _ v rfl)⟩

omit [Fintype α] [DecidableEq α] in
/-- A cycle, given as a list of vertices of `s`, shows that `G.induce s` is not acyclic. -/
lemma not_isAcyclic_induce_of_cycle {G : SimpleGraph α} {s : Set α} (c : List α)
    (hl : 3 ≤ c.length) (hnd : c.Nodup) (hs : ∀ x ∈ c, x ∈ s)
    (hadj : ∀ i j : Fin c.length, (i - j).val = 1 → G.Adj (c.get i) (c.get j)) :
    ¬ (G.induce s).IsAcyclic := by
  rw [isAcyclic_iff_free_cycleGraph]
  intro h
  refine h c.length hl ⟨Hom.toCopy ⟨fun i => ⟨c.get i, hs _ (List.get_mem c i)⟩, ?_⟩ ?_⟩
  · intro i j hij
    rcases cycleGraph_adj'.mp hij with h1 | h1
    · simpa using hadj i j h1
    · simpa using (hadj j i h1).symm
  · intro i j hij
    exact (List.Nodup.get_inj_iff hnd).mp (congrArg Subtype.val hij)

omit [Fintype α] [DecidableEq α] in
/-- A cut of `s` with no edge across shows that `G.induce s` is not connected. -/
lemma not_connected_induce_of_cut {G : SimpleGraph α} {s : Finset α} (t : Finset α)
    (ht : ∃ x ∈ t, x ∈ s) (hst : ∃ y ∈ s, y ∉ t)
    (hcut : ∀ a ∈ t, ∀ b ∈ s, b ∉ t → ¬ G.Adj a b) :
    ¬ (G.induce (s : Set α)).Connected := by
  intro hc
  obtain ⟨x, hxt, hxs⟩ := ht
  obtain ⟨y, hys, hyt⟩ := hst
  obtain ⟨p⟩ := hc.preconnected ⟨x, hxs⟩ ⟨y, hys⟩
  obtain ⟨d, -, hd1, hd2⟩ := p.exists_boundary_dart {v | v.1 ∈ t} hxt hyt
  exact hcut _ hd1 _ d.snd.2 hd2 d.adj

/-- The conditions on a list of vertex lists that make each of them a cycle of `G`. -/
def IsCycleList (G : SimpleGraph α) (L : List (List α)) : Prop :=
  ∀ c ∈ L, 3 ≤ c.length ∧ c.Nodup ∧
    ∀ i j : Fin c.length, (i - j).val = 1 → G.Adj (c.get i) (c.get j)

instance (G : SimpleGraph α) [DecidableRel G.Adj] (L : List (List α)) :
    Decidable (IsCycleList G L) := by
  unfold IsCycleList; infer_instance

omit [DecidableEq α] in
/-- The largest induced forest has at most `k` vertices if every `k + 1` vertices contain one of
the listed cycles. -/
lemma largestInducedForestSize_le {G : SimpleGraph α} (k : ℕ) (L : List (List α))
    (hL : IsCycleList G L)
    (hcov : ∀ s ∈ (Finset.univ : Finset α).powersetCard (k + 1), ∃ c ∈ L, ∀ x ∈ c, x ∈ s) :
    G.largestInducedForestSize ≤ k := by
  unfold largestInducedForestSize
  apply csSup_le'
  rintro n ⟨s, hs, rfl⟩
  by_contra hlt
  push Not at hlt
  obtain ⟨t, hts, htc⟩ := Finset.exists_subset_card_eq (show k + 1 ≤ s.card by omega)
  obtain ⟨c, hcL, hct⟩ := hcov t (Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, htc⟩)
  obtain ⟨h3, hnd, hadj⟩ := hL c hcL
  exact not_isAcyclic_induce_of_cycle (s := (t : Set α)) c h3 hnd (fun x hx => hct x hx) hadj
    (hs.embedding (G.induceHomOfLE (Finset.coe_subset.mpr hts)))

/-- Every set of more than `k` vertices contains one of the listed cycles or has a cut with no edge
across. -/
def IsTreeCover (G : SimpleGraph α) (k : ℕ) (L : List (List α)) : Prop :=
  ∀ s : Finset α, k + 1 ≤ s.card → (∃ c ∈ L, ∀ x ∈ c, x ∈ s) ∨
    ∃ t ∈ s.powerset, (∃ x ∈ t, x ∈ s) ∧ (∃ y ∈ s, y ∉ t) ∧ ∀ a ∈ t, ∀ b ∈ s, b ∉ t → ¬ G.Adj a b

set_option synthInstance.maxHeartbeats 400000 in
-- the nested bounded quantifiers need a longer instance search
set_option synthInstance.maxSize 2000 in
instance (G : SimpleGraph α) [DecidableRel G.Adj] (k : ℕ) (L : List (List α)) :
    Decidable (IsTreeCover G k L) := by
  unfold IsTreeCover; infer_instance

/-- The largest induced tree has at most `k` vertices if every set of more than `k` vertices
contains one of the listed cycles or has a cut with no edge across. -/
lemma largestInducedTreeSize_le {G : SimpleGraph α} [DecidableRel G.Adj] (k : ℕ)
    (L : List (List α)) (hL : IsCycleList G L)
    (hcov : IsTreeCover G k L) : G.largestInducedTreeSize ≤ k := by
  unfold largestInducedTreeSize
  apply csSup_le'
  rintro n ⟨s, rfl, hT⟩
  by_contra hlt
  push Not at hlt
  rcases hcov s hlt with ⟨c, hcL, hcs⟩ | ⟨t, -, ht, hst, hcut⟩
  · obtain ⟨h3, hnd, hadj⟩ := hL c hcL
    exact not_isAcyclic_induce_of_cycle (s := (s : Set α)) c h3 hnd (fun x hx => hcs x hx) hadj
      hT.isAcyclic
  · exact not_connected_induce_of_cut t ht hst hcut hT.connected

omit [DecidableEq α] in
/-- A largest induced tree has at most as many vertices as the graph. -/
lemma largestInducedTreeSize_le_card (G : SimpleGraph α) :
    G.largestInducedTreeSize ≤ Fintype.card α := by
  unfold largestInducedTreeSize
  apply csSup_le'
  rintro n ⟨s, rfl, -⟩
  exact Finset.card_le_univ s

omit [DecidableEq α] in
/-- A set of pairwise non-adjacent neighbours of `v` bounds `indepNeighborsCard G v` from below. -/
lemma le_indepNeighborsCard {G : SimpleGraph α} (v : α) (t : Finset α)
    (ht : ∀ x ∈ t, G.Adj v x) (hind : ∀ x ∈ t, ∀ y ∈ t, ¬ G.Adj x y) :
    t.card ≤ indepNeighborsCard G v := by
  classical
  unfold indepNeighborsCard
  let t' : Finset (G.neighborSet v) := t.subtype (· ∈ G.neighborSet v)
  have hcard : t'.card = t.card := by
    rw [Finset.card_subtype, Finset.filter_true_of_mem]
    exact fun x hx => ht x hx
  rw [← hcard]
  apply IsIndepSet.card_le_indepNum
  intro x hx y hy _
  have hx' := Finset.mem_subtype.mp (Finset.mem_coe.mp hx)
  have hy' := Finset.mem_subtype.mp (Finset.mem_coe.mp hy)
  simpa using hind x.1 hx' y.1 hy'

omit [DecidableEq α] in
/-- If every `k + 1` neighbours of `v` contain an edge, then `indepNeighborsCard G v ≤ k`. -/
lemma indepNeighborsCard_le {G : SimpleGraph α} [DecidableRel G.Adj] (v : α) (k : ℕ)
    (h : ∀ t ∈ (Finset.univ.filter (G.Adj v)).powersetCard (k + 1),
      ∃ x ∈ t, ∃ y ∈ t, G.Adj x y) :
    indepNeighborsCard G v ≤ k := by
  unfold indepNeighborsCard indepNum
  apply csSup_le'
  rintro n ⟨s, hs⟩
  by_contra hlt
  push Not at hlt
  obtain ⟨t', hts, htc⟩ :=
    Finset.exists_subset_card_eq (show k + 1 ≤ s.card by rw [hs.card_eq]; omega)
  obtain ⟨x, hx, y, hy, hxy⟩ := h (t'.map (Function.Embedding.subtype _)) <|
    Finset.mem_powersetCard.mpr ⟨fun z hz => by
      obtain ⟨z', -, rfl⟩ := Finset.mem_map.mp hz
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, z'.2⟩, by simp [htc]⟩
  obtain ⟨x', hx', rfl⟩ := Finset.mem_map.mp hx
  obtain ⟨y', hy', rfl⟩ := Finset.mem_map.mp hy
  exact hs.isIndepSet (Finset.mem_coe.mpr (hts hx')) (Finset.mem_coe.mpr (hts hy'))
    (fun h => hxy.ne (congrArg Subtype.val h)) (by simpa using hxy)

omit [Fintype α] [DecidableEq α] in
/-- An odd cycle, given as a list of vertices of `s`, shows that `G.induce s` is not bipartite. -/
lemma not_isBipartite_induce_of_odd_cycle {G : SimpleGraph α} {s : Set α} (c : List α)
    (hl : 3 ≤ c.length) (hodd : Odd c.length) (hs : ∀ x ∈ c, x ∈ s)
    (hadj : ∀ i j : Fin c.length, (i - j).val = 1 → G.Adj (c.get i) (c.get j)) :
    ¬ (G.induce s).IsBipartite := by
  intro hb
  let f : cycleGraph c.length →g G.induce s :=
    ⟨fun i => ⟨c.get i, hs _ (List.get_mem c i)⟩, fun {i j} hij => by
      rcases cycleGraph_adj'.mp hij with h1 | h1
      · simpa using hadj i j h1
      · simpa using (hadj j i h1).symm⟩
  have h2 := (Colorable.of_hom f hb).chromaticNumber_le
  rw [chromaticNumber_cycleGraph_of_odd _ (by omega) hodd] at h2
  exact absurd h2 (by decide)

/-- The conditions on a list of vertex lists that make each of them an odd cycle of `G`. -/
def IsOddCycleList (G : SimpleGraph α) (L : List (List α)) : Prop :=
  IsCycleList G L ∧ ∀ c ∈ L, Odd c.length

instance (G : SimpleGraph α) [DecidableRel G.Adj] (L : List (List α)) :
    Decidable (IsOddCycleList G L) := by
  unfold IsOddCycleList; infer_instance

omit [DecidableEq α] in
/-- The largest induced bipartite subgraph has at most `k` vertices if every `k + 1` vertices
contain one of the listed odd cycles. -/
lemma largestInducedBipartiteSubgraphSize_le {G : SimpleGraph α} (k : ℕ) (L : List (List α))
    (hL : IsOddCycleList G L)
    (hcov : ∀ s ∈ (Finset.univ : Finset α).powersetCard (k + 1), ∃ c ∈ L, ∀ x ∈ c, x ∈ s) :
    G.largestInducedBipartiteSubgraphSize ≤ k := by
  unfold largestInducedBipartiteSubgraphSize
  apply csSup_le'
  rintro n ⟨s, hs, rfl⟩
  by_contra hlt
  push Not at hlt
  obtain ⟨t, hts, htc⟩ := Finset.exists_subset_card_eq (show k + 1 ≤ s.card by omega)
  obtain ⟨c, hcL, hct⟩ := hcov t (Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, htc⟩)
  obtain ⟨h3, -, hadj⟩ := hL.1 c hcL
  exact not_isBipartite_induce_of_odd_cycle (s := (t : Set α)) c h3 (hL.2 c hcL)
    (fun x hx => hct x hx) hadj
    (Colorable.of_hom (G.induceHomOfLE (Finset.coe_subset.mpr hts)).toHom hs)

/-- A set with a proper `2`-colouring bounds the largest induced bipartite subgraph from below. -/
lemma le_largestInducedBipartiteSubgraphSize {G : SimpleGraph α} (s : Finset α) (c : α → Fin 2)
    (hc : ∀ u ∈ s, ∀ v ∈ s, G.Adj u v → c u ≠ c v) :
    s.card ≤ G.largestInducedBipartiteSubgraphSize := by
  unfold largestInducedBipartiteSubgraphSize
  refine le_csSup ⟨Fintype.card α, ?_⟩
    ⟨s, (induce_isBipartite_iff_exists_coloring G s).mpr ⟨c, hc⟩, rfl⟩
  rintro n ⟨t, -, rfl⟩
  exact Finset.card_le_univ t

/-- A graph is a tree if it is connected through a parent array and has one edge fewer than
vertices. -/
lemma isTree_of_parent {V : Type*} [Fintype V] [DecidableEq V] [Nonempty V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (r : V) (par : V → V) (dep : V → ℕ)
    (h : ∀ v, v ≠ r → dep (par v) < dep v ∧ G.Adj (par v) v)
    (hcard : G.edgeFinset.card + 1 = Fintype.card V) : G.IsTree :=
  isTree_iff_connected_and_card.mpr ⟨connected_of_parent r par dep h, by
    rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, ← edgeFinset_card]; exact hcard⟩

/-- On a connected graph, the periphery in terms of the computable eccentricity and diameter. -/
lemma mem_maxEccentricityVertices_iff {G : SimpleGraph α} [DecidableRel G.Adj] [Nonempty α]
    (hc : G.Connected) (v : α) :
    v ∈ G.maxEccentricityVertices ↔ computable_eccent G v = computable_ediam G := by
  simp only [maxEccentricityVertices, Set.mem_ofPred_eq, eccent_eq_computable _ hc,
    ediam_eq_computable _ hc, Nat.cast_inj]

/-- On a connected graph, the center in terms of the computable eccentricity and radius. -/
lemma mem_center_iff_computable {G : SimpleGraph α} [DecidableRel G.Adj] [Nonempty α]
    (hc : G.Connected) (v : α) :
    v ∈ G.center ↔ computable_eccent G v = computable_radius G := by
  rw [mem_center_iff, eccent_eq_computable _ hc, radius_eq_computable _ hc, Nat.cast_inj]

omit [Fintype α] [DecidableEq α] in
/-- A total dominating set bounds the total domination number from above. -/
lemma totalDominationNumber_le {G : SimpleGraph α} (D : Finset α)
    (hD : ∀ v, ∃ w ∈ D, G.Adj v w) : G.totalDominationNumber ≤ D.card :=
  Nat.sInf_le ⟨D, ⟨fun v => hD v, rfl⟩⟩

omit [Fintype α] [DecidableEq α] in
/-- A dominating set bounds the domination number from above. -/
lemma dominationNumber_le {G : SimpleGraph α} (D : Finset α)
    (hD : ∀ v, v ∈ D ∨ ∃ w ∈ D, G.Adj v w) : G.dominationNumber ≤ D.card :=
  Nat.sInf_le ⟨D, ⟨fun v => hD v, rfl⟩⟩

omit [Fintype α] in
/-- An open packing (vertices with pairwise disjoint open neighbourhoods) bounds the total
domination number from below, provided some total dominating set exists. -/
lemma le_totalDominationNumber {G : SimpleGraph α} (P D0 : Finset α)
    (hD0 : ∀ v, ∃ w ∈ D0, G.Adj v w)
    (hP : ∀ u ∈ P, ∀ v ∈ P, u ≠ v → ∀ w, ¬ (G.Adj u w ∧ G.Adj v w)) :
    P.card ≤ G.totalDominationNumber := by
  apply le_csInf (show ({n | ∃ D : Finset α, G.IsTotalNDominatingSet n D} : Set ℕ).Nonempty from
    ⟨D0.card, D0, ⟨fun v => hD0 v, rfl⟩⟩)
  rintro n ⟨D, hD⟩
  rw [← hD.card_eq]
  choose f hfD hfA using hD.isTotalDominating
  refine Finset.card_le_card_of_injOn f (fun v _ => hfD v) ?_
  intro u hu v hv huv
  by_contra hne
  exact hP u hu v hv hne (f u) ⟨hfA u, huv ▸ hfA v⟩

/-- An upper bound on the largest distance from a vertex outside `B` to `B`, from a table of
nearby vertices of `B`. -/
lemma sup_sInf_dist_le {G : SimpleGraph α} (B : Finset α) (k : ℕ) (near : α → α)
    (h : ∀ v, v ∉ B → near v ∈ B ∧ G.dist (near v) v ≤ k) :
    ((Finset.univ.filter fun v => v ∉ B).sup fun v => sInf {d | ∃ x ∈ B, G.dist x v = d}) ≤ k := by
  apply Finset.sup_le
  intro v hv
  have hv' : v ∉ B := (Finset.mem_filter.mp hv).2
  have hm : G.dist (near v) v ∈ {d | ∃ x ∈ B, G.dist x v = d} := ⟨near v, (h v hv').1, rfl⟩
  exact (Nat.sInf_le hm).trans (h v hv').2

/-- A lower bound on the largest distance from a vertex outside `B` to `B`, from one vertex. -/
lemma le_sup_sInf_dist {G : SimpleGraph α} (B : Finset α) (k : ℕ) (v : α) (hv : v ∉ B)
    (hB : B.Nonempty) (h : ∀ x ∈ B, k ≤ G.dist x v) :
    k ≤ (Finset.univ.filter fun v => v ∉ B).sup fun v => sInf {d | ∃ x ∈ B, G.dist x v = d} := by
  obtain ⟨x0, hx0⟩ := hB
  refine le_trans ?_ (Finset.le_sup (f := fun v => sInf {d | ∃ x ∈ B, G.dist x v = d})
    (Finset.mem_filter.mpr ⟨Finset.mem_univ v, hv⟩))
  refine le_csInf (show ({d | ∃ x ∈ B, G.dist x v = d} : Set ℕ).Nonempty from
    ⟨G.dist x0 v, x0, hx0, rfl⟩) ?_
  rintro d ⟨x, hx, rfl⟩
  exact h x hx

/-- A lower bound on the average distance to `B` over the vertices outside `B`. -/
lemma avg_sInf_dist_ge {G : SimpleGraph α} (B : Finset α) (hB : B.Nonempty) (lb : α → ℕ)
    (h : ∀ v, v ∉ B → ∀ x ∈ B, lb v ≤ G.dist x v) :
    (∑ v ∈ Finset.univ.filter (fun v => v ∉ B), (lb v : ℝ)) /
        (Finset.univ.filter fun v => v ∉ B).card ≤
      (∑ v ∈ Finset.univ.filter (fun v => v ∉ B), (sInf {d | ∃ x ∈ B, G.dist x v = d} : ℝ)) /
        (Finset.univ.filter fun v => v ∉ B).card := by
  obtain ⟨x0, hx0⟩ := hB
  apply div_le_div_of_nonneg_right _ (by positivity)
  apply Finset.sum_le_sum
  intro v hv
  have hv' : v ∉ B := (Finset.mem_filter.mp hv).2
  refine le_csInf (show ({d : ℝ | ∃ x ∈ B, (G.dist x v : ℝ) = d}).Nonempty from
    ⟨G.dist x0 v, x0, hx0, rfl⟩) ?_
  rintro d ⟨x, hx, rfl⟩
  exact_mod_cast h v hv' x hx

omit [DecidableEq α] in
/-- A labelling that is constant along the edges inside `s` and takes `k` values on vertices of
`s` bounds the number of components of the subgraph induced by `s` from below. -/
lemma le_card_connectedComponent_induce {G : SimpleGraph α} (s : Finset α) (k : ℕ)
    (lab : α → Fin k) (reps : Fin k → α) (hrep : ∀ i, reps i ∈ s ∧ lab (reps i) = i)
    (hlab : ∀ u ∈ s, ∀ v ∈ s, G.Adj u v → lab u = lab v) :
    k ≤ Nat.card (G.induce (s : Set α)).ConnectedComponent := by
  have hw : ∀ {a b : (s : Set α)} (p : (G.induce (s : Set α)).Walk a b), lab a.1 = lab b.1 := by
    intro a b p
    induction p with
    | nil => rfl
    | cons h p ih => exact (hlab _ (Subtype.prop _) _ (Subtype.prop _) h).trans ih
  let f : Fin k → (G.induce (s : Set α)).ConnectedComponent := fun i =>
    (G.induce (s : Set α)).connectedComponentMk ⟨reps i, (hrep i).1⟩
  have hf : Function.Injective f := by
    intro i j hij
    obtain ⟨p⟩ := ConnectedComponent.exact hij
    have := hw p
    simpa [(hrep i).2, (hrep j).2] using this
  simpa using Nat.card_le_card_of_injective f hf

omit [DecidableEq α] in
/-- The degree sequence is the sorted list with the multiset of degrees. -/
lemma degreeSequence_eq {G : SimpleGraph α} [DecidableRel G.Adj] (l : List ℕ)
    (hs : l.Pairwise (· ≤ ·)) (hm : (l : Multiset ℕ) = Finset.univ.val.map fun v => G.degree v) :
    degreeSequence G = l := by
  unfold degreeSequence
  refine List.Perm.eq_of_sortedLE (Multiset.pairwise_sort _ _).sortedLE hs.sortedLE ?_
  rw [← Multiset.coe_eq_coe, Multiset.sort_eq, hm]

/-- Depth-first search on `Fin N` with neighbour lists `nb`: can the simple path `v :: rest` (most
recent vertex first) be extended by `k` more vertices? -/
def hamDFS {N : ℕ} (nb : Fin N → List (Fin N)) : ℕ → List (Fin N) → Bool
  | 0, _ => true
  | _ + 1, [] => false
  | k + 1, v :: rest =>
    (nb v).any fun w => !((v :: rest).contains w) && hamDFS nb k (w :: v :: rest)

/-- The search finds every extension of a simple path along a chain of edges. -/
lemma hamDFS_of_isChain {N : ℕ} {G : SimpleGraph (Fin N)} (nb : Fin N → List (Fin N))
    (hnb : ∀ v w, G.Adj v w → w ∈ nb v) :
    ∀ (post : List (Fin N)) (v : Fin N) (rest : List (Fin N)),
      List.IsChain G.Adj (v :: post) → (∀ x ∈ post, x ∉ v :: rest) → post.Nodup →
      hamDFS nb post.length (v :: rest) = true
  | [], _, _, _, _, _ => by simp [hamDFS]
  | w :: post, v, rest, hc, hn, hnd => by
    rw [List.isChain_cons_cons] at hc
    have hw : w ∉ v :: rest := hn w List.mem_cons_self
    have ih := hamDFS_of_isChain nb hnb post w (v :: rest) hc.2 (fun x hx hx' => by
      rcases List.mem_cons.mp hx' with rfl | hx'
      · exact (List.nodup_cons.mp hnd).1 hx
      · exact hn x (List.mem_cons_of_mem _ hx) hx') (List.nodup_cons.mp hnd).2
    simp only [List.length_cons, hamDFS, List.any_eq_true, Bool.and_eq_true, Bool.not_eq_true']
    exact ⟨w, hnb v w hc.1, by simpa using hw, ih⟩

/-- If the search fails from every start, there is no Hamiltonian path. -/
lemma not_exists_isHamiltonian_of_hamDFS {N : ℕ} {G : SimpleGraph (Fin N)}
    (nb : Fin N → List (Fin N)) (hnb : ∀ v w, G.Adj v w → w ∈ nb v)
    (h : ∀ a : Fin N, hamDFS nb (N - 1) [a] = false) :
    ¬ ∃ a b : Fin N, ∃ p : G.Walk a b, p.IsHamiltonian := by
  rintro ⟨a, b, p, hp⟩
  have hc := p.isChain_adj_support
  have hnd := hp.isPath.support_nodup
  have hl := hp.length_support
  rw [← p.cons_tail_support] at hc hnd hl
  have key := hamDFS_of_isChain nb hnb p.support.tail a [] hc
    (fun x hx hx' => (List.nodup_cons.mp hnd).1 (by simp at hx'; exact hx' ▸ hx))
    (List.nodup_cons.mp hnd).2
  simp only [List.length_cons, Fintype.card_fin] at hl
  rw [show p.support.tail.length = N - 1 by omega, h a] at key
  exact absurd key (by decide)

/-- Tables of two non-adjacent neighbours give `2 ≤ indepNeighborsCard G v` for every `v`. -/
lemma two_le_indepNeighborsCard {G : SimpleGraph α} (a b : α → α)
    (h : ∀ v, G.Adj v (a v) ∧ G.Adj v (b v) ∧ a v ≠ b v ∧ ¬ G.Adj (a v) (b v)) (v : α) :
    2 ≤ indepNeighborsCard G v := by
  obtain ⟨ha, hb, hab, hn⟩ := h v
  have := le_indepNeighborsCard (G := G) v {a v, b v}
    (by simp only [Finset.mem_insert, Finset.mem_singleton]; rintro x (rfl | rfl) <;> assumption)
    (by
      simp only [Finset.mem_insert, Finset.mem_singleton]
      rintro x (rfl | rfl) y (rfl | rfl)
      · exact G.irrefl
      · exact hn
      · exact fun h' => hn h'.symm
      · exact G.irrefl)
  rwa [Finset.card_pair hab] at this

omit [Fintype α] in
/-- An induced subgraph is connected if every vertex of `s` other than a root has a neighbour in
`s` of smaller depth. -/
lemma induce_connected_of_parent {G : SimpleGraph α} (s : Set α) (r : α) (hr : r ∈ s)
    (par : α → α) (dep : α → ℕ)
    (h : ∀ v ∈ s, v ≠ r → par v ∈ s ∧ dep (par v) < dep v ∧ G.Adj (par v) v) :
    (G.induce s).Connected := by
  have : Nonempty s := ⟨⟨r, hr⟩⟩
  have key : ∀ m, ∀ v (hv : v ∈ s), dep v = m → (G.induce s).Reachable ⟨r, hr⟩ ⟨v, hv⟩ := by
    intro m
    induction m using Nat.strong_induction_on with
    | _ m ih =>
      intro v hv hdv
      by_cases hvr : v = r
      · subst hvr; rfl
      · obtain ⟨hp, h1, h2⟩ := h v hv hvr
        exact (ih _ (hdv ▸ h1) _ hp rfl).trans (Adj.reachable (by simpa using h2))
  exact ⟨fun u v => (key _ u.1 u.2 rfl).symm.trans (key _ v.1 v.2 rfl)⟩

omit [DecidableEq α] in
/-- Vertex connectivity at least `2`, from a connected graph that stays connected after removing
any one vertex `x` (certified by a root and parent arrays for each `x`). -/
lemma two_le_vertexConnectivity {G : SimpleGraph α} (h3 : 2 < Fintype.card α)
    (hc : G.Connected) (r : α → α) (par : α → α → α) (dep : α → α → ℕ) (hr : ∀ x, r x ≠ x)
    (h : ∀ x v, v ≠ x → v ≠ r x → par x v ≠ x ∧ dep x (par x v) < dep x v ∧ G.Adj (par x v) v) :
    2 ≤ G.vertexConnectivity := by
  classical
  unfold vertexConnectivity
  rw [if_neg (by omega)]
  have hne : Nonempty α := Fintype.card_pos_iff.mp (by omega)
  have x0 : α := Classical.choice hne
  refine le_csInf ⟨(Finset.univ.erase x0).card, Finset.univ.erase x0, rfl, Or.inr (by
    rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ])⟩ ?_
  rintro k ⟨S, rfl, hS⟩
  by_contra hlt
  push Not at hlt
  rcases hS with hS | hS
  · apply hS
    rcases Finset.card_le_one_iff_subset_singleton.mp (by omega : S.card ≤ 1) with ⟨x, hx⟩
    rcases Finset.subset_singleton_iff.mp hx with rfl | rfl
    · rw [show ((∅ : Finset α) : Set α)ᶜ = Set.univ by simp]
      exact (induceUnivIso G).symm.connected_iff.mp hc
    · rw [Finset.coe_singleton]
      exact induce_connected_of_parent _ (r x) (hr x) (par x) (dep x)
        (fun v hv hvr => ⟨fun h' => (h x v hv hvr).1 h', (h x v hv hvr).2⟩)
  · omega

/-- Tables of two non-adjacent neighbours give `2 ≤ indepNeighborsCard G v` for every `v ∈ T`. -/
lemma two_le_indepNeighborsCard_of_mem {G : SimpleGraph α} (T : Finset α) (a b : α → α)
    (h : ∀ v ∈ T, G.Adj v (a v) ∧ G.Adj v (b v) ∧ a v ≠ b v ∧ ¬ G.Adj (a v) (b v)) (v : α)
    (hv : v ∈ T) : 2 ≤ indepNeighborsCard G v := by
  obtain ⟨ha, hb, hab, hn⟩ := h v hv
  have := le_indepNeighborsCard (G := G) v {a v, b v}
    (by simp only [Finset.mem_insert, Finset.mem_singleton]; rintro x (rfl | rfl) <;> assumption)
    (by
      simp only [Finset.mem_insert, Finset.mem_singleton]
      rintro x (rfl | rfl) y (rfl | rfl)
      · exact G.irrefl
      · exact hn
      · exact fun h' => hn h'.symm
      · exact G.irrefl)
  rwa [Finset.card_pair hab] at this

omit [DecidableEq α] in
/-- A vertex cover `C` bounds the size of every matching, so `matchingNumber G ≤ |C|`. -/
lemma matchingNumber_le_of_cover {G : SimpleGraph α} [DecidableRel G.Adj] (C : Finset α)
    (hC : ∀ u v, G.Adj u v → u ∈ C ∨ v ∈ C) : G.matchingNumber ≤ C.card := by
  classical
  unfold matchingNumber
  refine csSup_le ⟨_, ⊥, fun v hv => (by simp at hv), rfl⟩ ?_
  rintro _ ⟨M, hM, rfl⟩
  have hex : ∀ e ∈ M.edgeSet.toFinset, ∃ c ∈ C, c ∈ e := by
    intro e he
    rw [Set.mem_toFinset] at he
    induction e using Sym2.ind with
    | h u v =>
      rcases hC u v (M.adj_sub ((Subgraph.mem_edgeSet).mp he)) with hu | hv
      · exact ⟨u, hu, Sym2.mem_mk_left u v⟩
      · exact ⟨v, hv, Sym2.mem_mk_right u v⟩
  let c : Sym2 α → α := fun e => if h : ∃ x ∈ C, x ∈ e then h.choose else (Quot.out e).1
  have hcC : ∀ e ∈ M.edgeSet.toFinset, c e ∈ C := fun e he => by
    simp only [c, dif_pos (hex e he)]; exact (hex e he).choose_spec.1
  have hce : ∀ e ∈ M.edgeSet.toFinset, c e ∈ e := fun e he => by
    simp only [c, dif_pos (hex e he)]; exact (hex e he).choose_spec.2
  have hinj : Set.InjOn c (M.edgeSet.toFinset : Set (Sym2 α)) := by
    intro e he f hf hcf
    rw [Finset.mem_coe] at he hf
    have hv1 := hce e he
    have hv2 := hce f hf
    obtain ⟨o1, ho1⟩ : ∃ o, s(c e, o) = e := ⟨_, Sym2.other_spec hv1⟩
    obtain ⟨o2, ho2⟩ : ∃ o, s(c f, o) = f := ⟨_, Sym2.other_spec hv2⟩
    have a1 : M.Adj (c e) o1 := (Subgraph.mem_edgeSet).mp (by rw [ho1]; exact Set.mem_toFinset.mp he)
    have a2 : M.Adj (c f) o2 := (Subgraph.mem_edgeSet).mp (by rw [ho2]; exact Set.mem_toFinset.mp hf)
    rw [hcf] at a1 ho1
    calc e = s(c f, o1) := ho1.symm
      _ = s(c f, o2) := by rw [hM.eq_of_adj_left a1 a2]
      _ = f := ho2
  have key := Finset.card_le_card_of_injOn c (fun e he => hcC e he) hinj
  have hk : (M.edgeSet.toFinset.card : ℝ) ≤ C.card := by exact_mod_cast key
  convert hk using 3

/-- One Havel–Hakimi step, from a sorted permutation of its result. -/
lemma havelHakimiStep_eq (d : ℕ) (rest l : List ℕ) (hs : l.Pairwise (· ≥ ·))
    (hp : ((rest.take d).map (· - 1) ++ rest.drop d).Perm l) :
    havelHakimiStep (d :: rest) = l := by
  unfold havelHakimiStep
  simp only [List.splitAt_eq]
  refine List.Perm.eq_of_sortedGE ?_ hs.sortedGE ((List.mergeSort_perm _ _).trans hp)
  refine List.Pairwise.sortedGE ?_
  have := List.pairwise_mergeSort (le := fun a b : ℕ => decide (a ≥ b))
    (fun a b c h1 h2 => by simp only [decide_eq_true_eq] at *; omega)
    (fun a b => by simp only [Bool.or_eq_true, decide_eq_true_eq]; omega)
    ((rest.take d).map (· - 1) ++ rest.drop d)
  simpa using this

omit [DecidableEq α] in
/-- `λ(v) ≤ 2` from a complete neighbour list: any three distinct neighbours contain an edge. -/
lemma indepNeighborsCard_le_two_of_nb {G : SimpleGraph α} [DecidableRel G.Adj] (nb : α → List α)
    (hnb : ∀ v w, G.Adj v w → w ∈ nb v) (v : α)
    (h : ∀ x ∈ nb v, ∀ y ∈ nb v, ∀ z ∈ nb v, x ≠ y → y ≠ z → x ≠ z →
      G.Adj x y ∨ G.Adj y z ∨ G.Adj x z) :
    indepNeighborsCard G v ≤ 2 := by
  classical
  apply indepNeighborsCard_le v 2
  intro t ht
  rw [Finset.mem_powersetCard] at ht
  obtain ⟨x, y, z, hxy, hxz, hyz, rfl⟩ := Finset.card_eq_three.mp ht.2
  have hv : ∀ w ∈ ({x, y, z} : Finset α), w ∈ nb v := fun w hw =>
    hnb v w (Finset.mem_filter.mp (ht.1 hw)).2
  rcases h x (hv x (by simp)) y (hv y (by simp)) z (hv z (by simp)) hxy hyz hxz with h1 | h1 | h1
  · exact ⟨x, by simp, y, by simp, h1⟩
  · exact ⟨y, by simp, z, by simp, h1⟩
  · exact ⟨x, by simp, z, by simp, h1⟩

omit [DecidableEq α] in
/-- An explicit set of pairwise non-adjacent vertices bounds the independence number from below. -/
lemma le_indepNum_of {G : SimpleGraph α} (t : Finset α)
    (h : ∀ x ∈ t, ∀ y ∈ t, ¬ G.Adj x y) : t.card ≤ G.indepNum := by
  apply IsIndepSet.card_le_indepNum
  intro x hx y hy _
  exact h x (Finset.mem_coe.mp hx) y (Finset.mem_coe.mp hy)

omit [Fintype α] [DecidableEq α] in
/-- A partition of the vertices into `k` cliques bounds the independence number from above. -/
lemma indepNum_le_of_cover {G : SimpleGraph α} (k : ℕ) (col : α → Fin k)
    (h : ∀ u v, u ≠ v → col u = col v → G.Adj u v) : G.indepNum ≤ k := by
  unfold indepNum
  apply csSup_le'
  rintro n ⟨s, hs⟩
  rw [← hs.card_eq, ← Fintype.card_fin k]
  refine Finset.card_le_card_of_injOn col (fun _ _ => Finset.mem_univ _) ?_
  intro u hu v hv huv
  by_contra hne
  exact hs.isIndepSet hu hv hne (h u v hne huv)

omit [Fintype α] [DecidableEq α] in
/-- A partition of the neighbours of `v` into `k` cliques bounds `indepNeighborsCard G v`. -/
lemma indepNeighborsCard_le_of_cover {G : SimpleGraph α} (v : α) (k : ℕ) (col : α → Fin k)
    (h : ∀ x y, G.Adj v x → G.Adj v y → x ≠ y → col x = col y → G.Adj x y) :
    indepNeighborsCard G v ≤ k := by
  unfold indepNeighborsCard indepNum
  apply csSup_le'
  rintro n ⟨s, hs⟩
  rw [← hs.card_eq, ← Fintype.card_fin k]
  refine Finset.card_le_card_of_injOn (fun x => col x.1) (fun _ _ => Finset.mem_univ _) ?_
  intro x hx y hy hxy
  by_contra hne
  exact hs.isIndepSet hx hy hne
    (by simpa using h x.1 y.1 x.2 y.2 (fun h' => hne (Subtype.ext h')) hxy)

omit [DecidableEq α] in
/-- If no set of `k` vertices is total dominating, then the total domination number is more than
`k`. -/
lemma lt_totalDominationNumber {G : SimpleGraph α} (k : ℕ) (hk : k ≤ Fintype.card α)
    (D0 : Finset α) (hD0 : ∀ v, ∃ w ∈ D0, G.Adj v w)
    (h : ∀ s ∈ (Finset.univ : Finset α).powersetCard k, ∃ v, ∀ w ∈ s, ¬ G.Adj v w) :
    k < G.totalDominationNumber := by
  apply Nat.lt_of_succ_le
  apply le_csInf (show ({n | ∃ D : Finset α, G.IsTotalNDominatingSet n D} : Set ℕ).Nonempty from
    ⟨D0.card, D0, ⟨fun v => hD0 v, rfl⟩⟩)
  rintro n ⟨D, hD⟩
  rw [← hD.card_eq]
  by_contra hlt
  obtain ⟨s, hDs, hs⟩ := Finset.exists_superset_card_eq (show D.card ≤ k by omega) hk
  obtain ⟨v, hv⟩ := h s (Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, hs⟩)
  obtain ⟨w, hw, hvw⟩ := hD.isTotalDominating v
  exact hv w (hDs hw) hvw

/-- The number of triangles at `v`, counted through pairs of adjacent neighbours. -/
lemma numTrianglesAtVertex_eq (G : SimpleGraph α) [DecidableRel G.Adj] (v : α) :
    numTrianglesAtVertex G v = ((Finset.univ.filter fun p : α × α =>
      G.Adj v p.1 ∧ G.Adj v p.2 ∧ G.Adj p.1 p.2).image fun p => ({v, p.1, p.2} : Finset α)).card := by
  unfold numTrianglesAtVertex
  congr 1
  ext s
  simp only [Finset.mem_filter, mem_cliqueFinset_iff, is3Clique_iff, Finset.mem_image,
    Finset.mem_univ, true_and, Prod.exists]
  constructor
  · rintro ⟨⟨a, b, c, hab, hac, hbc, rfl⟩, hv⟩
    simp only [Finset.mem_insert, Finset.mem_singleton] at hv
    rcases hv with rfl | rfl | rfl
    · exact ⟨b, c, ⟨hab, hac, hbc⟩, rfl⟩
    · exact ⟨a, c, ⟨hab.symm, hbc, hac⟩, by ext x; simp; tauto⟩
    · exact ⟨a, b, ⟨hac.symm, hbc.symm, hab⟩, by ext x; simp; tauto⟩
  · rintro ⟨a, b, ⟨h1, h2, h3⟩, rfl⟩
    exact ⟨⟨v, a, b, h1, h2, h3, rfl⟩, by simp⟩

/-- The forest bound checked on the complements: every set of `d` deleted vertices misses one of the
listed cycles. Faster to decide than `largestInducedForestSize_le` when `d` is small. -/
lemma largestInducedForestSize_le_of_deleted {G : SimpleGraph α} (k d : ℕ)
    (hd : k + 1 + d = Fintype.card α) (L : List (List α)) (hL : IsCycleList G L)
    (hcov : ∀ t ∈ (Finset.univ : Finset α).powersetCard d, ∃ c ∈ L, ∀ x ∈ c, x ∉ t) :
    G.largestInducedForestSize ≤ k := by
  refine largestInducedForestSize_le k L hL fun s hs => ?_
  have hs' := (Finset.mem_powersetCard.mp hs).2
  obtain ⟨c, hc, h⟩ := hcov sᶜ (Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, by
    rw [Finset.card_compl]; omega⟩)
  exact ⟨c, hc, fun x hx => by simpa using h x hx⟩

/-- A clique `K` bounds the largest induced forest: at most two of its vertices can be kept. -/
lemma largestInducedForestSize_le_of_clique {G : SimpleGraph α} (K : Finset α)
    (hK : ∀ a ∈ K, ∀ b ∈ K, a ≠ b → G.Adj a b) :
    G.largestInducedForestSize ≤ Kᶜ.card + 2 := by
  unfold largestInducedForestSize
  apply csSup_le'
  rintro n ⟨s, hs, rfl⟩
  by_contra hlt
  push Not at hlt
  have hsplit : s.card ≤ (s ∩ K).card + Kᶜ.card := by
    rw [← Finset.card_inter_add_card_sdiff s K]
    refine Nat.add_le_add_left (Finset.card_le_card fun x hx => ?_) _
    exact Finset.mem_compl.mpr (Finset.mem_sdiff.mp hx).2
  obtain ⟨a, b, c, ha, hb, hc, hab, hac, hbc⟩ :=
    Finset.two_lt_card_iff.mp (show 2 < (s ∩ K).card by omega)
  rw [Finset.mem_inter] at ha hb hc
  have h1 := hK a ha.2 b hb.2 hab
  have h2 := hK a ha.2 c hc.2 hac
  have h3 := hK b hb.2 c hc.2 hbc
  refine not_isAcyclic_induce_of_cycle (s := (s : Set α)) [a, b, c] (by simp)
    (by simp [hab, hac, hbc]) (by simp [ha.1, hb.1, hc.1]) ?_ hs
  have key : ∀ i j : Fin 3, (i - j).val = 1 → (i = 1 ∧ j = 0) ∨ (i = 2 ∧ j = 1) ∨ (i = 0 ∧ j = 2) := by
    decide
  intro i j hij
  rcases key i j hij with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact h1.symm
  · exact h3.symm
  · exact h2

omit [Fintype α] [DecidableEq α] in
/-- A table `d` with `d u u = 0` that changes by at most one along edges and strictly decreases to
some neighbour is the distance function. -/
lemma dist_eq_of_table {G : SimpleGraph α} (d : α → α → ℕ) (h0 : ∀ u, d u u = 0)
    (h1 : ∀ u x y, G.Adj x y → d u y ≤ d u x + 1)
    (h2 : ∀ u v, v ≠ u → ∃ w, G.Adj w v ∧ d u v = d u w + 1) (u v : α) :
    G.dist u v = d u v := by
  have low : ∀ {x y : α} (p : G.Walk x y), d u y ≤ d u x + p.length := by
    intro x y p
    induction p with
    | nil => simp
    | cons hxy p ih =>
      have := h1 u _ _ hxy
      rw [Walk.length_cons]
      omega
  have up : ∀ m v, d u v = m → ∃ p : G.Walk u v, p.length = m := by
    intro m
    induction m with
    | zero =>
      intro v hv
      by_cases hvu : v = u
      · subst hvu; exact ⟨Walk.nil, rfl⟩
      · obtain ⟨w, -, hw⟩ := h2 u v hvu
        omega
    | succ m ih =>
      intro v hv
      have hvu : v ≠ u := by rintro rfl; rw [h0] at hv; omega
      obtain ⟨w, hwv, hw⟩ := h2 u v hvu
      obtain ⟨p, hp⟩ := ih w (by omega)
      exact ⟨p.concat hwv, by rw [Walk.length_concat, hp]⟩
  obtain ⟨p, hp⟩ := up _ v rfl
  apply le_antisymm
  · exact hp ▸ dist_le p
  · obtain ⟨q, hq⟩ := p.reachable.exists_walk_length_eq_dist
    have := low q
    rw [h0] at this
    omega

/-- The periphery from a distance table: `D` is the largest entry. -/
lemma mem_maxEccentricityVertices_iff_table {G : SimpleGraph α} [DecidableRel G.Adj] [Nonempty α]
    (hc : G.Connected) (d : α → α → ℕ) (hd : ∀ u v, G.dist u v = d u v) (D : ℕ)
    (hD : (Finset.univ.sup fun u => Finset.univ.sup fun v => d u v) = D) (v : α) :
    v ∈ G.maxEccentricityVertices ↔ Finset.univ.sup (d v) = D := by
  rw [mem_maxEccentricityVertices_iff hc]
  have h1 : computable_eccent G v = Finset.univ.sup (d v) := by
    unfold computable_eccent
    exact Finset.sup_congr rfl fun w _ => by rw [← dist_eq_computable, hd]
  have h2 : computable_ediam G = D := by
    rw [← hD]
    unfold computable_ediam
    rw [← Finset.univ_product_univ, Finset.sup_product_left]
    exact Finset.sup_congr rfl fun u _ => Finset.sup_congr rfl fun w _ => by
      rw [← dist_eq_computable, hd]
  rw [h1, h2]

omit [DecidableEq α] in
/-- A fractional open packing with integer weights `w` and bound `c` on every open neighbourhood
gives `∑ w ≤ c * γₜ`. -/
lemma sum_le_mul_totalDominationNumber {G : SimpleGraph α} [DecidableRel G.Adj] (w : α → ℕ) (c : ℕ)
    (D0 : Finset α) (hD0 : ∀ v, ∃ u ∈ D0, G.Adj v u)
    (h : ∀ u, ∑ v ∈ Finset.univ.filter (G.Adj u), w v ≤ c) :
    ∑ v, w v ≤ c * G.totalDominationNumber := by
  obtain ⟨D, hD⟩ := Nat.sInf_mem (show ({n | ∃ D : Finset α, G.IsTotalNDominatingSet n D} :
    Set ℕ).Nonempty from ⟨D0.card, D0, ⟨fun v => hD0 v, rfl⟩⟩)
  have hcard : D.card = G.totalDominationNumber := hD.card_eq
  rw [← hcard, mul_comm, ← smul_eq_mul]
  calc ∑ v, w v ≤ ∑ v, ∑ u ∈ D, if G.Adj u v then w v else 0 := by
        refine Finset.sum_le_sum fun v _ => ?_
        obtain ⟨u, hu, hvu⟩ := hD.isTotalDominating v
        refine le_trans (by rw [if_pos hvu.symm]) (Finset.single_le_sum
          (f := fun u => if G.Adj u v then w v else 0) (fun _ _ => Nat.zero_le _) hu)
    _ = ∑ u ∈ D, ∑ v, if G.Adj u v then w v else 0 := Finset.sum_comm
    _ ≤ D.card • c := Finset.sum_le_card_nsmul _ _ _ fun u _ => by
        rw [← Finset.sum_filter]; exact h u

omit [Fintype α] [DecidableEq α] in
/-- A `4`-cycle `a b c d` inside `s` shows that `G.induce s` is not acyclic. -/
lemma not_isAcyclic_induce_of_square {G : SimpleGraph α} {s : Set α} (a b c d : α) (ha : a ∈ s)
    (hb : b ∈ s) (hc : c ∈ s) (hd : d ∈ s) (hac : a ≠ c) (hbd : b ≠ d) (hab : G.Adj a b)
    (hbc : G.Adj b c) (hcd : G.Adj c d) (hda : G.Adj d a) : ¬ (G.induce s).IsAcyclic := by
  refine not_isAcyclic_induce_of_cycle (s := s) [a, b, c, d] (by simp)
    (by simp [hab.ne, hac, hda.ne.symm, hbc.ne, hbd, hcd.ne]) (by simp [ha, hb, hc, hd]) ?_
  have key : ∀ i j : Fin 4, (i - j).val = 1 → (i = 1 ∧ j = 0) ∨ (i = 2 ∧ j = 1) ∨
      (i = 3 ∧ j = 2) ∨ (i = 0 ∧ j = 3) := by decide
  intro i j hij
  rcases key i j hij with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact hab.symm
  · exact hbc.symm
  · exact hcd.symm
  · exact hda.symm

/-- The center from a distance table: `R` is the smallest row maximum. -/
lemma mem_center_iff_table {G : SimpleGraph α} [DecidableRel G.Adj] [Nonempty α]
    (hc : G.Connected) (d : α → α → ℕ) (hd : ∀ u v, G.dist u v = d u v) (R : ℕ)
    (hR : (Finset.univ.inf' Finset.univ_nonempty fun u => Finset.univ.sup fun v => d u v) = R)
    (v : α) : v ∈ G.center ↔ Finset.univ.sup (d v) = R := by
  rw [mem_center_iff_computable hc]
  have h1 : ∀ u, computable_eccent G u = Finset.univ.sup (d u) := fun u => by
    unfold computable_eccent
    exact Finset.sup_congr rfl fun w _ => by rw [← dist_eq_computable, hd]
  have h2 : computable_radius G = R := by
    rw [← hR]
    unfold computable_radius
    exact Finset.inf'_congr _ rfl fun u _ => h1 u
  rw [h1, h2]

omit [DecidableEq α] in
/-- An upper bound on the matching number with odd sets: every edge meets `C` or lies in one of the
blocks `blk b`, and the block `blk b` holds at most half as many matching edges as vertices. -/
lemma matchingNumber_le_of_blocks {G : SimpleGraph α} [DecidableRel G.Adj] (C : Finset α) (m k : ℕ)
    (blk : Fin m → Finset α) (hblk : ∀ b, (blk b).card ≤ 2 * k + 1)
    (hC : ∀ u v, G.Adj u v → (u ∈ C ∨ v ∈ C) ∨ ∃ b, u ∈ blk b ∧ v ∈ blk b) :
    G.matchingNumber ≤ (C.card + m * k : ℕ) := by
  classical
  unfold matchingNumber
  refine csSup_le ⟨_, ⊥, fun v hv => (by simp at hv), rfl⟩ ?_
  rintro _ ⟨M, hM, rfl⟩
  have huniq : ∀ e ∈ M.edgeSet, ∀ f ∈ M.edgeSet, ∀ c, c ∈ e → c ∈ f → e = f := by
    intro e he f hf c hce hcf
    obtain ⟨o1, ho1⟩ : ∃ o, s(c, o) = e := ⟨_, Sym2.other_spec hce⟩
    obtain ⟨o2, ho2⟩ : ∃ o, s(c, o) = f := ⟨_, Sym2.other_spec hcf⟩
    have a1 : M.Adj c o1 := (Subgraph.mem_edgeSet).mp (by rw [ho1]; exact he)
    have a2 : M.Adj c o2 := (Subgraph.mem_edgeSet).mp (by rw [ho2]; exact hf)
    rw [← ho1, ← ho2, hM.eq_of_adj_left a1 a2]
  let E := M.edgeSet.toFinset
  have hE : ∀ e ∈ E, e ∈ M.edgeSet := fun e he => Set.mem_toFinset.mp he
  let EC := E.filter fun e => ∃ c ∈ C, c ∈ e
  let EB : Fin m → Finset (Sym2 α) := fun b => E.filter fun e => ∀ x ∈ e, x ∈ blk b
  have h1 : EC.card ≤ C.card := by
    let g : Sym2 α → α := fun e => if h : ∃ c ∈ C, c ∈ e then h.choose else (Quot.out e).1
    have hg : ∀ e ∈ EC, g e ∈ C ∧ g e ∈ e := fun e he => by
      have hex := (Finset.mem_filter.mp he).2
      simp only [g, dif_pos hex]
      exact hex.choose_spec
    refine Finset.card_le_card_of_injOn g (fun e he => (hg e he).1) ?_
    intro e he f hf hgf
    exact huniq e (hE e (Finset.mem_filter.mp he).1) f (hE f (Finset.mem_filter.mp hf).1) (g e)
      (hg e he).2 (hgf ▸ (hg f hf).2)
  have h2 : ∀ b, (EB b).card ≤ k := by
    intro b
    have hU : (EB b).biUnion (fun e => e.toFinset) ⊆ blk b := by
      intro x hx
      obtain ⟨e, he, hxe⟩ := Finset.mem_biUnion.mp hx
      exact (Finset.mem_filter.mp he).2 x (Sym2.mem_toFinset.mp hxe)
    have hcard : ((EB b).biUnion (fun e => e.toFinset)).card = ∑ e ∈ EB b, e.toFinset.card := by
      refine Finset.card_biUnion fun e he f hf hne => ?_
      refine Finset.disjoint_left.mpr fun x hx hx' => ?_
      exact hne (huniq e (hE e (Finset.mem_filter.mp he).1) f (hE f (Finset.mem_filter.mp hf).1) x
        (Sym2.mem_toFinset.mp hx) (Sym2.mem_toFinset.mp hx'))
    have htwo : ∑ e ∈ EB b, e.toFinset.card = (EB b).card * 2 := by
      refine Finset.sum_const_nat fun e he => ?_
      refine Sym2.card_toFinset_of_not_isDiag e ?_
      exact G.not_isDiag_of_mem_edgeSet (M.edgeSet_subset (hE e (Finset.mem_filter.mp he).1))
    have := Finset.card_le_card hU
    have := hblk b
    omega
  have hsub : E ⊆ EC ∪ Finset.univ.biUnion EB := by
    intro e he
    have he' := hE e he
    induction e using Sym2.ind with
    | h u v =>
      rcases hC u v (M.adj_sub ((Subgraph.mem_edgeSet).mp he')) with (hu | hv) | ⟨b, hu, hv⟩
      · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨he, u, hu, Sym2.mem_mk_left u v⟩)
      · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨he, v, hv, Sym2.mem_mk_right u v⟩)
      · refine Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨b, Finset.mem_univ _,
          Finset.mem_filter.mpr ⟨he, ?_⟩⟩)
        intro x hx
        rcases Sym2.mem_iff.mp hx with rfl | rfl <;> assumption
  have h3 : (Finset.univ.biUnion EB).card ≤ m * k := by
    refine Finset.card_biUnion_le.trans ((Finset.sum_le_card_nsmul _ _ k fun b _ => h2 b).trans ?_)
    simp
  have key : E.card ≤ C.card + m * k :=
    (Finset.card_le_card hsub).trans ((Finset.card_union_le _ _).trans (Nat.add_le_add h1 h3))
  have hk : (E.card : ℝ) ≤ (C.card + m * k : ℕ) := by exact_mod_cast key
  convert hk using 3

/-- `0`/`1` counts of a set `D` of vertices of `Fin N`, indexed by natural numbers. -/
def ind {N : ℕ} (D : Finset (Fin N)) (k : ℕ) : ℕ :=
  if h : k < N then (if (⟨k, h⟩ : Fin N) ∈ D then 1 else 0) else 0

lemma card_eq_sum_ind {N : ℕ} (D : Finset (Fin N)) : D.card = ∑ k ∈ Finset.range N, ind D k := by
  rw [← Fin.sum_univ_eq_sum_range (fun k => ind D k) N]
  simp [ind]

/-- If every neighbour of `v` is in the list `L`, then a total dominating set has a member in `L`. -/
lemma one_le_sum_ind {N : ℕ} {G : SimpleGraph (Fin N)} (D : Finset (Fin N))
    (hD : ∀ v, ∃ w ∈ D, G.Adj v w) (nb : Fin N → List ℕ) (hnb : ∀ v w, G.Adj v w → w.val ∈ nb v)
    (v : Fin N) : 1 ≤ ((nb v).map (ind D)).sum := by
  obtain ⟨w, hw, hvw⟩ := hD v
  have h1 : ind D w.val = 1 := by simp [ind, hw]
  rw [← h1]
  exact List.single_le_sum (fun _ _ => Nat.zero_le _) _ (List.mem_map_of_mem (hnb v w hvw))

/-- A lower bound for the total domination number from linear arithmetic over the `0`/`1` counts. -/
lemma le_totalDominationNumber_of_ind {N : ℕ} {G : SimpleGraph (Fin N)} (k : ℕ)
    (hD0 : ∀ v, ∃ w, G.Adj v w) (nb : Fin N → List ℕ) (hnb : ∀ v w, G.Adj v w → w.val ∈ nb v)
    (h : ∀ F : ℕ → ℕ, (∀ v, 1 ≤ ((nb v).map F).sum) → k ≤ ∑ i ∈ Finset.range N, F i) :
    k ≤ G.totalDominationNumber := by
  apply le_csInf (show ({n | ∃ D : Finset (Fin N), G.IsTotalNDominatingSet n D} : Set ℕ).Nonempty
    from ⟨_, Finset.univ, ⟨fun v => (hD0 v).imp fun w hw => ⟨Finset.mem_univ w, hw⟩, rfl⟩⟩)
  rintro n ⟨D, hD⟩
  rw [← hD.card_eq, card_eq_sum_ind]
  exact h _ (one_le_sum_ind D (fun v => hD.isTotalDominating v) nb hnb)

end WOWIIRefute
