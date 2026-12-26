module

public import FaithfulUnitDistance.Anchors.Defs
public import Mathlib.Combinatorics.SimpleGraph.Acyclic
public import Mathlib.Combinatorics.SimpleGraph.DegreeSum
public import Mathlib.Data.Set.Card

@[expose] public section

/-!
# Linear forests

A reusable API for finite acyclic graphs of maximum degree at most two (linear forests), and for
the graphs `forestGraph G B` ("`G - B` kept on `V`").

## Finsets

* `four_le_card_of_mem`, `three_le_card_of_mem`: distinct members bound the cardinality below.

## General acyclic graphs (`H : SimpleGraph V`)

* `eq_of_reachable_of_degree_eq_zero`: a vertex of degree `0` reaches only itself.
* `sum_degree_component`: in an acyclic graph, the degrees in a component `C` sum to
  `2|C| - 2` (stated additively).
* `card_degree_one_component`: if moreover all degrees are at most two, a component with
  a vertex of positive degree has exactly two vertices of degree one (its two ends).
* `existsUnique_other_end`: a vertex of degree one has a unique other vertex of degree one
  in its component.

## The graphs `forestGraph G B`

* `forestGraph_adj`, `forestGraph_le`, `forestGraph_anti`, `neighborFinset_forestGraph`,
  `degree_forestGraph_of_mem`, `degree_forestGraph_of_not_mem`, `eq_of_reachable_forestGraph`,
  `forestGraph_erase_adj`.
* `forestGraph_erase_isAcyclic`: deleting `v` from `B` keeps `G - B` acyclic if `v` has at most one
  neighbour outside `B` (adding a leaf to a forest).
-/

namespace FaithfulUnitDistance

open SimpleGraph Finset

section Card

variable {V : Type*}

/-- Four distinct elements of a finset. -/
theorem four_le_card_of_mem [DecidableEq V] {s : Finset V} {a b c d : V} (ha : a ∈ s) (hb : b ∈ s) (hc : c ∈ s)
    (hd : d ∈ s) (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d) (hbc : b ≠ c) (hbd : b ≠ d)
    (hcd : c ≠ d) : 4 ≤ #s := by
  have hsub : ({a, b, c, d} : Finset V) ⊆ s := by
    intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl | rfl | rfl <;> assumption
  have h4 : #({a, b, c, d} : Finset V) = 4 := by
    rw [Finset.card_insert_of_notMem (by simp [hab, hac, had]),
      Finset.card_insert_of_notMem (by simp [hbc, hbd]), Finset.card_pair hcd]
  exact h4 ▸ Finset.card_le_card hsub

/-- Three distinct elements of a finset. -/
theorem three_le_card_of_mem {s : Finset V} {a b c : V} (ha : a ∈ s) (hb : b ∈ s) (hc : c ∈ s)
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) : 3 ≤ #s :=
  Finset.two_lt_card_iff.2 ⟨a, b, c, ha, hb, hc, hab, hac, hbc⟩

end Card

section General

variable {V : Type*} [Fintype V] {H : SimpleGraph V} [DecidableRel H.Adj]

/-- A vertex of degree zero is reachable only from itself. -/
theorem eq_of_reachable_of_degree_eq_zero {v w : V} (hv : H.degree v = 0) (h : H.Reachable v w) :
    v = w := by
  obtain ⟨p⟩ := h
  cases p with
  | nil => rfl
  | cons hadj _ =>
    exfalso
    have hmem := (H.mem_neighborFinset _ _).2 hadj
    rw [← H.card_neighborFinset_eq_degree, Finset.card_eq_zero] at hv
    simp [hv] at hmem

/-- The degree of a vertex in the graph of its connected component. -/
theorem degree_toSimpleGraph (C : H.ConnectedComponent) (v : C.supp)
    [Fintype (C.toSimpleGraph.neighborSet v)] :
    C.toSimpleGraph.degree v = H.degree v.1 := by
  rw [← card_neighborSet_eq_degree, ← card_neighborSet_eq_degree]
  refine Fintype.card_congr
    { toFun := fun w => ⟨w.1.1, w.2⟩
      invFun := fun w => ⟨⟨w.1, C.mem_supp_of_adj_mem_supp v.2 w.2⟩, w.2⟩
      left_inv := fun w => rfl
      right_inv := fun w => rfl }

/-- In an acyclic graph the degrees of the vertices of a component `C` sum to `2|C| - 2`. -/
theorem sum_degree_component [DecidableEq H.ConnectedComponent] (hH : H.IsAcyclic)
    (C : H.ConnectedComponent) :
    ∑ v ∈ univ.filter (fun v => H.connectedComponentMk v = C), H.degree v + 2 =
      2 * #(univ.filter (fun v => H.connectedComponentMk v = C)) := by
  set S := univ.filter (fun v => H.connectedComponentMk v = C) with hSdef
  classical
  have hT := hH.isTree_connectedComponent C
  have h1 := hT.ncard_edgeSet_add_one
  have h2 := C.toSimpleGraph.sum_degrees_eq_twice_card_edges
  have h3 : ∑ v, C.toSimpleGraph.degree v = ∑ v : C.supp, H.degree v.1 :=
    Finset.sum_congr rfl fun v _ => degree_toSimpleGraph C v
  have h4 : ∑ v : C.supp, H.degree v.1 = ∑ v ∈ S, H.degree v := by
    rw [Finset.sum_subtype S (p := fun v => v ∈ C.supp) (fun v => by
      simp [hSdef, ConnectedComponent.mem_supp_iff])]
  have h5 : Nat.card C = #S := by
    rw [← Nat.card_eq_finsetCard]
    exact Nat.card_congr (Equiv.subtypeEquivRight (fun v => by
      rw [hSdef, Finset.mem_filter]
      exact ⟨fun h => ⟨Finset.mem_univ _, h⟩, fun h => h.2⟩))
  have h6 : C.toSimpleGraph.edgeSet.ncard = #C.toSimpleGraph.edgeFinset := by
    rw [← Set.ncard_coe_finset, coe_edgeFinset]
  omega

/-- In an acyclic graph of maximum degree at most two, a component containing a vertex of
positive degree has exactly two vertices of degree one. -/
theorem card_degree_one_component [DecidableEq H.ConnectedComponent] (hH : H.IsAcyclic)
    (hdeg : ∀ v, H.degree v ≤ 2)
    (C : H.ConnectedComponent) (hC : ∃ v, H.connectedComponentMk v = C ∧ 0 < H.degree v) :
    #(univ.filter (fun v => H.connectedComponentMk v = C ∧ H.degree v = 1)) = 2 := by
  obtain ⟨u, hu, hu0⟩ := hC
  set S := univ.filter (fun v => H.connectedComponentMk v = C) with hSdef
  have hpos : ∀ v ∈ S, 0 < H.degree v := by
    intro v hv
    rw [Finset.mem_filter] at hv
    by_contra h0
    have h0' : H.degree v = 0 := by omega
    have hr : H.Reachable v u := ConnectedComponent.exact (hv.2.trans hu.symm)
    have := eq_of_reachable_of_degree_eq_zero h0' hr
    subst this
    omega
  have hsum : ∑ v ∈ S, H.degree v + 2 = 2 * #S := sum_degree_component hH C
  have hpt : ∀ v ∈ S, H.degree v + (if H.degree v = 1 then 1 else 0) = 2 := by
    intro v hv
    have := hpos v hv
    have := hdeg v
    split_ifs <;> omega
  have hS : ∑ v ∈ S, (H.degree v + (if H.degree v = 1 then 1 else 0)) = 2 * #S := by
    rw [Finset.sum_congr rfl hpt]
    simp [mul_comm]
  rw [Finset.sum_add_distrib, ← Finset.card_filter] at hS
  have hfilt : univ.filter (fun v => H.connectedComponentMk v = C ∧ H.degree v = 1) =
      S.filter (fun v => H.degree v = 1) := by
    ext v; simp [S]
  rw [hfilt]
  omega

/-- In an acyclic graph of maximum degree at most two, a vertex `t` of degree one has exactly one
other vertex of degree one in its component. -/
theorem existsUnique_other_end (hH : H.IsAcyclic) (hdeg : ∀ v, H.degree v ≤ 2) {t : V}
    (ht : H.degree t = 1) :
    ∃! t', t' ≠ t ∧ H.degree t' = 1 ∧ H.connectedComponentMk t' = H.connectedComponentMk t := by
  classical
  have h2 := card_degree_one_component hH hdeg (H.connectedComponentMk t) ⟨t, rfl, by omega⟩
  obtain ⟨a, b, hab, hS⟩ := Finset.card_eq_two.1 h2
  have hmem : ∀ v, v ∈ ({a, b} : Finset V) ↔
      H.connectedComponentMk v = H.connectedComponentMk t ∧ H.degree v = 1 := by
    intro v; rw [← hS]; simp
  have ht' := (hmem t).2 ⟨rfl, ht⟩
  simp only [Finset.mem_insert, Finset.mem_singleton] at ht'
  rcases ht' with rfl | rfl
  · refine ⟨b, ⟨hab.symm, ((hmem b).1 (by simp)).2, ((hmem b).1 (by simp)).1⟩, ?_⟩
    rintro y ⟨hyt, hy1, hyc⟩
    have := (hmem y).2 ⟨hyc, hy1⟩
    simp only [Finset.mem_insert, Finset.mem_singleton] at this
    tauto
  · refine ⟨a, ⟨hab, ((hmem a).1 (by simp)).2, ((hmem a).1 (by simp)).1⟩, ?_⟩
    rintro y ⟨hyt, hy1, hyc⟩
    have := (hmem y).2 ⟨hyc, hy1⟩
    simp only [Finset.mem_insert, Finset.mem_singleton] at this
    tauto

end General

section ForestGraph

variable {V : Type*} (G : SimpleGraph V)

@[simp] theorem forestGraph_adj {B : Finset V} {u v : V} :
    (forestGraph G B).Adj u v ↔ G.Adj u v ∧ u ∉ B ∧ v ∉ B := Iff.rfl

theorem forestGraph_le (B : Finset V) : forestGraph G B ≤ G := fun _ _ h => h.1

theorem forestGraph_anti {B B' : Finset V} (h : B ⊆ B') : forestGraph G B' ≤ forestGraph G B :=
  fun _ _ hu => ⟨hu.1, fun hm => hu.2.1 (h hm), fun hm => hu.2.2 (h hm)⟩

variable [Fintype V] [DecidableEq V] [DecidableRel G.Adj]

variable {G}

theorem neighborFinset_forestGraph {B : Finset V} {v : V} (hv : v ∉ B) :
    (forestGraph G B).neighborFinset v = (G.neighborFinset v).filter (· ∉ B) := by
  ext w; simp [hv]

theorem degree_forestGraph_of_mem {B : Finset V} {v : V} (hv : v ∈ B) :
    (forestGraph G B).degree v = 0 := by
  rw [← card_neighborFinset_eq_degree, Finset.card_eq_zero]
  ext w; simp [hv]

theorem degree_forestGraph_of_not_mem {B : Finset V} {v : V} (hv : v ∉ B) :
    (forestGraph G B).degree v = #((G.neighborFinset v).filter (· ∉ B)) := by
  rw [← card_neighborFinset_eq_degree, neighborFinset_forestGraph hv]

/-- A vertex of `B` is isolated in `G - B`. -/
theorem eq_of_reachable_forestGraph {B : Finset V} {v w : V} (hv : v ∈ B)
    (h : (forestGraph G B).Reachable v w) : v = w :=
  eq_of_reachable_of_degree_eq_zero (degree_forestGraph_of_mem hv) h

omit [Fintype V] [DecidableRel G.Adj] in
theorem forestGraph_erase_adj {B : Finset V} {v a b : V} (hv : v ∈ B) :
    (forestGraph G (B.erase v)).Adj a b ↔
      (forestGraph G B).Adj a b ∨ (G.Adj a b ∧ ((a = v ∧ b ∉ B) ∨ (b = v ∧ a ∉ B))) := by
  by_cases ha : a = v <;> by_cases hb : b = v
  · subst ha; subst hb; simp
  · subst ha; simp [Finset.mem_erase, hb, hv]
  · subst hb; simp [Finset.mem_erase, ha, hv]
  · simp [Finset.mem_erase, ha, hb]

/-- Adding a leaf to a forest: if `v ∈ B` has at most one neighbour outside `B`, then
`G - (B - v)` is acyclic as soon as `G - B` is. -/
theorem forestGraph_erase_isAcyclic {B : Finset V} {v : V} (hB : (forestGraph G B).IsAcyclic)
    (hv : v ∈ B) (h1 : ∀ w w', G.Adj v w → G.Adj v w' → w ∉ B → w' ∉ B → w = w') :
    (forestGraph G (B.erase v)).IsAcyclic := by
  by_cases hex : ∃ w, G.Adj v w ∧ w ∉ B
  · obtain ⟨w, hvw, hwB⟩ := hex
    have hne : v ≠ w := G.ne_of_adj hvw
    have heq : forestGraph G (B.erase v) = forestGraph G B ⊔ edge v w := by
      ext a b
      rw [forestGraph_erase_adj hv, sup_adj, edge_adj]
      constructor
      · rintro (h | ⟨hab, ⟨rfl, hb⟩ | ⟨rfl, ha⟩⟩)
        · exact Or.inl h
        · exact Or.inr ⟨Or.inl ⟨rfl, h1 _ _ hab hvw hb hwB⟩, G.ne_of_adj hab⟩
        · exact Or.inr ⟨Or.inr ⟨h1 _ _ hab.symm hvw ha hwB, rfl⟩, G.ne_of_adj hab⟩
      · rintro (h | ⟨⟨rfl, rfl⟩ | ⟨rfl, rfl⟩, -⟩)
        · exact Or.inl h
        · exact Or.inr ⟨hvw, Or.inl ⟨rfl, hwB⟩⟩
        · exact Or.inr ⟨hvw.symm, Or.inr ⟨rfl, hwB⟩⟩
    rw [heq]
    exact hB.sup_edge_of_not_reachable (fun hr => hne (eq_of_reachable_forestGraph hv hr))
  · push Not at hex
    have heq : forestGraph G (B.erase v) = forestGraph G B := by
      ext a b
      rw [forestGraph_erase_adj hv]
      constructor
      · rintro (h | ⟨hab, ⟨rfl, hb⟩ | ⟨rfl, ha⟩⟩)
        · exact h
        · exact absurd (hex b hab) hb
        · exact absurd (hex a hab.symm) ha
      · exact Or.inl
    rw [heq]; exact hB

end ForestGraph

end FaithfulUnitDistance
