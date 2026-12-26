module

public import FaithfulUnitDistance.Examples.Attach
public import Mathlib.Combinatorics.SimpleGraph.DegreeSum

@[expose] public section

/-!
# The graph `K'` of Proposition 10.3

`K` is the cubic graph of girth five on `0, …, 11` with the edges
`01, 02, 03, 14, 15, 26, 27, 38, 39, 46, 48, 57, 59, 6 10, 7 11, 8 11, 9 10, 10 11`, and `K'` is
obtained from `K` by subdividing the edge `01` by a new vertex `k`. We take the vertex set
`Fin 13` with `k = 12`.

A set `B` of vertices of `K'` is *admissible* if it is an anchor set of `K'`
(`IsAnchorSet KP B`: independent with `K' - B` a linear forest). We prove, following the paper:

* `KP.card_le_of_isAnchorSet`: an admissible set has at least four elements, and at least five if
  it contains `k`.

The counting argument of the paper is formalized as it stands: `B` meets at most
`∑_{b ∈ B} deg b` of the `19` edges, and the forest `K' - B` has at most `13 - (|B| + 1)` edges
(`forest_edges_bound`, with a labelling separating the vertices of `B` from the rest). For an
admissible set `{k, x, y, z}` the forest `K' - B` then has `8` edges and at most `5` components;
the finite check over the triples `x, y, z` (by `decide +kernel`, i.e. kernel reduction,
with no additional axioms) shows that `K' - B` has a vertex of
degree three or a set of sites closed under adjacency that separates it, which gives a sixth
component. The six separated cases are exactly the six disconnected cases of the paper.

* `KP_B₀_isAnchorSet`: `B₀ = {0, 4, 5, 10}` is admissible; `K' - B₀` is the union of the paths
  `(k, 1)` and `(6, 2, 7, 11, 8, 3, 9)`, which we check by mapping it into a path graph.
-/

namespace FaithfulUnitDistance.Examples

open SimpleGraph Finset

/-! ## Labellings and forests -/

/-- A labelling constant along the edges takes at most as many values as there are
components. -/
theorem card_image_le_card_connectedComponent {V β : Type*} [Fintype V] [DecidableEq β]
    {G : SimpleGraph V} (f : V → β) (hf : ∀ u v, G.Adj u v → f u = f v) :
    (univ.image f).card ≤ Nat.card G.ConnectedComponent := by
  classical
  have := Fintype.ofFinite G.ConnectedComponent
  let g : G.ConnectedComponent → β :=
    ConnectedComponent.lift f (fun v w p _ => eq_of_reachable_of_const f hf ⟨p⟩)
  rw [Nat.card_eq_fintype_card]
  calc (univ.image f).card ≤ (univ.image g).card := card_le_card (by
        intro b hb
        simp only [mem_image, mem_univ, true_and] at hb ⊢
        obtain ⟨v, rfl⟩ := hb
        exact ⟨G.connectedComponentMk v, rfl⟩)
    _ ≤ (univ : Finset G.ConnectedComponent).card := card_image_le
    _ = Fintype.card _ := card_univ

/-- A forest with a labelling constant along the edges: the number of edges plus the number of
labels is at most the number of vertices. -/
theorem forest_edges_bound {V β : Type*} [Fintype V] [DecidableEq V] [DecidableEq β]
    {F : SimpleGraph V} [DecidableRel F.Adj] (hF : F.IsAcyclic) (f : V → β)
    (hf : ∀ u v, F.Adj u v → f u = f v) :
    F.edgeFinset.card + (univ.image f).card ≤ Fintype.card V := by
  have h := hF.ncard_edgeSet_add_card_connectedComponent
  rw [Nat.card_eq_fintype_card (α := V)] at h
  have h2 := card_image_le_card_connectedComponent f hf
  have h3 : F.edgeSet.ncard = F.edgeFinset.card := by
    rw [Set.ncard_eq_toFinset_card']
    rfl
  omega

/-- In a graph `G`, the edges not meeting `B` are edges of `G - B`. -/
theorem card_edgeFinset_le_forest {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (B : Finset V) :
    G.edgeFinset.card ≤ (forestGraph G B).edgeFinset.card + ∑ b ∈ B, G.degree b := by
  have hsub : G.edgeFinset ⊆
      (forestGraph G B).edgeFinset ∪ B.biUnion fun b => G.incidenceFinset b := by
    intro e he
    induction e using Sym2.ind with
    | _ u v =>
    rw [mem_edgeFinset, mem_edgeSet] at he
    rw [mem_union, mem_biUnion]
    by_cases hu : u ∈ B
    · exact Or.inr ⟨u, hu, by rw [mem_incidenceFinset, mem_incidenceSet]; exact he⟩
    by_cases hv : v ∈ B
    · refine Or.inr ⟨v, hv, ?_⟩
      rw [mem_incidenceFinset, Sym2.eq_swap, mem_incidenceSet]
      exact he.symm
    · exact Or.inl (by rw [mem_edgeFinset, mem_edgeSet]; exact ⟨he, hu, hv⟩)
  calc G.edgeFinset.card ≤ _ := card_le_card hsub
    _ ≤ _ := card_union_le _ _
    _ ≤ _ := by
      gcongr
      refine card_biUnion_le.trans (le_of_eq ?_)
      exact sum_congr rfl fun b _ => card_incidenceFinset_eq_degree _ _

/-! ## The graph `K'` -/

/-- Adjacency lists of `K'`; the vertex `k` is `12`. -/
def kpNbrs : Fin 13 → List (Fin 13)
  | 0 => [12, 2, 3]
  | 1 => [12, 4, 5]
  | 2 => [0, 6, 7]
  | 3 => [0, 8, 9]
  | 4 => [1, 6, 8]
  | 5 => [1, 7, 9]
  | 6 => [2, 4, 10]
  | 7 => [2, 5, 11]
  | 8 => [3, 4, 11]
  | 9 => [3, 5, 10]
  | 10 => [6, 9, 11]
  | 11 => [7, 8, 10]
  | 12 => [0, 1]

/-- The graph `K'`. -/
def KP : SimpleGraph (Fin 13) where
  Adj a b := b ∈ kpNbrs a
  symm := ⟨by decide⟩
  loopless := ⟨by decide⟩

instance : DecidableRel KP.Adj := fun a b => inferInstanceAs (Decidable (b ∈ kpNbrs a))

theorem KP_degree : ∀ x, KP.degree x = if x = 12 then 2 else 3 := by decide

theorem KP_card_edgeFinset : KP.edgeFinset.card = 19 := by
  have h := KP.sum_degrees_eq_twice_card_edges
  have h2 : ∑ v, KP.degree v = 38 := by
    simp only [KP_degree]
    decide
  omega

theorem KP_noTriangle : NoTriangle KP := by unfold NoTriangle; decide

theorem KP_noQuadrilateral : NoQuadrilateral KP := by unfold NoQuadrilateral; decide

theorem KP_connected : KP.Connected := by
  have : Nonempty (Fin 13) := ⟨0⟩
  have h : ∀ x, KP.Reachable 0 x := by
    have a : ∀ {u v : Fin 13}, v ∈ kpNbrs u → KP.Reachable u v := fun h => Adj.reachable h
    intro x
    fin_cases x
    · rfl
    · exact (a (v := 12) (by decide)).trans (a (by decide))
    · exact a (by decide)
    · exact a (by decide)
    · exact (a (v := 12) (by decide)).trans ((a (v := 1) (by decide)).trans (a (by decide)))
    · exact (a (v := 12) (by decide)).trans ((a (v := 1) (by decide)).trans (a (by decide)))
    · exact (a (v := 2) (by decide)).trans (a (by decide))
    · exact (a (v := 2) (by decide)).trans (a (by decide))
    · exact (a (v := 3) (by decide)).trans (a (by decide))
    · exact (a (v := 3) (by decide)).trans (a (by decide))
    · exact (a (v := 2) (by decide)).trans ((a (v := 6) (by decide)).trans (a (by decide)))
    · exact (a (v := 2) (by decide)).trans ((a (v := 7) (by decide)).trans (a (by decide)))
    · exact a (by decide)
  exact Connected.mk fun u v => (h u).symm.trans (h v)

/-- The `5`-cycle `(2, 6, 10, 11, 7)` of `K'`. -/
def KP_fiveCycle : KP.Walk 2 2 :=
  .cons (v := 6) (by decide) <| .cons (v := 10) (by decide) <| .cons (v := 11) (by decide) <|
    .cons (v := 7) (by decide) <| .cons (v := 2) (by decide) .nil

theorem KP_fiveCycle_isCycle : KP_fiveCycle.IsCycle := by
  rw [KP_fiveCycle, Walk.cons_isCycle_iff, Walk.isPath_def]
  simp only [Walk.support_cons, Walk.support_nil, Walk.edges_cons, Walk.edges_nil]
  refine ⟨by decide, ?_⟩
  simp

theorem KP_fiveCycle_length : KP_fiveCycle.length = 5 := rfl

/-! ## Admissible sets of `K'` -/

/-- The admissible set `B₀ = {0, 4, 5, 10}`. -/
def B₀ : Finset (Fin 13) := {0, 4, 5, 10}

/-- The positions of the vertices of `K' - B₀` on a path with `13` vertices: the path `(k, 1)`,
then `0`, then the path `(6, 2, 7, 11, 8, 3, 9)`, then `4, 5, 10`. -/
def B₀pos : Fin 13 → Fin 13 := ![2, 1, 4, 8, 10, 11, 3, 5, 7, 9, 12, 6, 0]

theorem B₀pos_injective : Function.Injective B₀pos := by decide

theorem B₀pos_adj : ∀ u v, (forestGraph KP B₀).Adj u v → (pathGraph 13).Adj (B₀pos u) (B₀pos v) := by
  simp only [pathGraph_adj]
  decide

theorem KP_B₀_isAnchorSet : IsAnchorSet KP B₀ := by
  refine ⟨by decide, ?_, by decide⟩
  exact (isAcyclic_pathGraph 13).comap ⟨B₀pos, fun h => B₀pos_adj _ _ h⟩ B₀pos_injective

theorem twelve_not_mem_B₀ : (12 : Fin 13) ∉ B₀ := by decide

theorem KP_B₀_forest_degree_twelve : (forestGraph KP B₀).degree 12 = 1 := by decide

theorem card_B₀ : B₀.card = 4 := rfl

/-- The six vertex sets that separate `K' - {k, x, y, z}` in the six disconnected cases. -/
def kpSides : List (Finset (Fin 13)) := [{0, 3}, {0, 2}, {1, 5}, {1, 4}, {10}, {11}]

/-- The finite check: for an independent set `B = {k} ∪ B'` of four vertices, `K' - B` has a
vertex of degree three, or a set of sites closed under adjacency separates it. -/
theorem KP_check : ∀ B' ∈ (univ.erase (12 : Fin 13)).powersetCard 3,
    (∀ a ∈ insert 12 B', ∀ b ∈ insert 12 B', ¬ KP.Adj a b) →
    (∃ v, 3 ≤ (forestGraph KP (insert 12 B')).degree v) ∨
    (∃ S ∈ kpSides, (∀ u v, (forestGraph KP (insert 12 B')).Adj u v → (u ∈ S ↔ v ∈ S)) ∧
      (∃ u, u ∉ insert 12 B' ∧ u ∈ S) ∧ (∃ u, u ∉ insert 12 B' ∧ u ∉ S)) := by
  decide +kernel

/-- **The counting argument.** An admissible set of `K'` has at least four elements, and at least
five if it contains `k`. -/
theorem KP.card_le_of_isAnchorSet {B : Finset (Fin 13)} (hB : IsAnchorSet KP B) :
    4 ≤ B.card ∧ ((12 : Fin 13) ∈ B → 5 ≤ B.card) := by
  obtain ⟨hind, hac, hdeg⟩ := hB
  -- the degrees of the vertices of `B`
  have hsum : ∑ b ∈ B, KP.degree b + (if (12 : Fin 13) ∈ B then 1 else 0) = 3 * B.card := by
    simp only [KP_degree]
    rw [sum_ite, sum_const, sum_const, smul_eq_mul, smul_eq_mul]
    have h1 := card_filter_add_card_filter_not (s := B) (fun x => x = 12)
    have h2 : (B.filter fun x => x = 12).card = if (12 : Fin 13) ∈ B then 1 else 0 := by
      rw [filter_eq']
      split_ifs <;> simp
    rw [h2] at h1 ⊢
    split_ifs at h1 ⊢ <;> omega
  -- the edges of `K' - B`
  have hedges := card_edgeFinset_le_forest KP B
  rw [KP_card_edgeFinset] at hedges
  -- the forest `K' - B` has at least `|B| + 1` components
  have hcomp : B.card < 13 → (forestGraph KP B).edgeFinset.card + (B.card + 1) ≤ 13 := by
    intro hlt
    obtain ⟨u, -, hu⟩ := exists_mem_notMem_of_card_lt_card (s := B) (t := univ)
      (by simpa using hlt)
    have h := forest_edges_bound hac (fun v => if v ∈ B then some v else none) (by
      rintro a b ⟨-, ha, hb⟩
      simp [ha, hb])
    refine le_trans ?_ (h.trans (by simp))
    gcongr
    have : insert none (B.map Function.Embedding.some) ⊆
        univ.image (fun v => if v ∈ B then some v else none) := by
      intro o ho
      simp only [mem_insert, mem_map, Function.Embedding.some_apply] at ho
      simp only [mem_image, mem_univ, true_and]
      rcases ho with rfl | ⟨b, hb, rfl⟩
      · exact ⟨u, by simp [hu]⟩
      · exact ⟨b, by simp [hb]⟩
    refine le_trans (le_of_eq ?_) (card_le_card this)
    rw [card_insert_of_notMem (by simp), card_map]
  by_cases h4 : B.card ≤ 3
  · have := hcomp (by omega)
    split_ifs at hsum <;> omega
  refine ⟨by omega, fun h12 => ?_⟩
  by_contra h5
  have hB4 : B.card = 4 := by omega
  have hc := hcomp (by omega)
  simp only [h12, ite_true] at hsum
  -- `B = {k} ∪ B'`
  have he : (B.erase 12).card = 3 := by rw [card_erase_of_mem h12]; omega
  have hmem : B.erase 12 ∈ (univ.erase (12 : Fin 13)).powersetCard 3 :=
    mem_powersetCard.mpr ⟨erase_subset_erase _ (subset_univ _), he⟩
  have hcheck := KP_check _ hmem
  rw [insert_erase h12] at hcheck
  rcases hcheck hind with ⟨v, hv⟩ | ⟨S, -, hS, ⟨u₁, hu₁, hu₁S⟩, ⟨u₂, hu₂, hu₂S⟩⟩
  · exact absurd (hdeg v) (by omega)
  · -- a sixth component
    have h := forest_edges_bound hac
      (fun v => if v ∈ B then some (some v) else if v ∈ S then some none else none) (by
        intro a b hab
        have := hS a b hab
        obtain ⟨-, ha, hb⟩ := hab
        simp only [ha, hb, ite_false]
        by_cases haS : a ∈ S
        · simp [haS, this.mp haS]
        · simp [haS, this.not.mp haS])
    have : insert none (insert (some none) (B.map (Function.Embedding.some.trans
        Function.Embedding.some))) ⊆
        univ.image (fun v => if v ∈ B then some (some v) else if v ∈ S then some none else none) := by
      intro o ho
      simp only [mem_insert, mem_map, Function.Embedding.trans_apply,
        Function.Embedding.some_apply] at ho
      simp only [mem_image, mem_univ, true_and]
      rcases ho with rfl | rfl | ⟨b, hb, rfl⟩
      · exact ⟨u₂, by simp [hu₂, hu₂S]⟩
      · exact ⟨u₁, by simp [hu₁, hu₁S]⟩
      · exact ⟨b, by simp [hb]⟩
    have hcard := card_le_card this
    rw [card_insert_of_notMem (by simp), card_insert_of_notMem (by simp), card_map] at hcard
    simp only [Fintype.card_fin] at h
    omega

end FaithfulUnitDistance.Examples
