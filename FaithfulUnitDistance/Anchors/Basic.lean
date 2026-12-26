module

public import FaithfulUnitDistance.Anchors.Defs
public import FaithfulUnitDistance.Anchors.Forest
public import Mathlib.Data.Set.Card

@[expose] public section

/-!
# Basic facts on anchors and sites (Section 3.1 of the paper)

The girth condition (`IsCubicGirthFive.not_triangle`, `common_neighbour_unique`), the counts of
`N_t` (`card_N_add_degree`: `|N_s| + deg_{G-A} s = 3` for a site `s`, and `card_N_of_isTerminal`
etc.), (3.1) `|N_t ∩ N_t'| ≤ 1` (`card_N_inter_le_one`), the count `4|A| = |V| + 2c`
(`four_card_eq`), unique mates (`existsUnique_mate`) and the existence of minimum sets
(`exists_isMinimumSet`).

`four_card_eq` is the paper's edge count, done with degrees: every vertex `v` satisfies
`deg_{G-A} v + |N_v| + 3·[v ∈ A] = 3`; summing gives `2|E(G-A)| + 6|A| = 3|V|`, and
`|E(G-A)| = |V| - (|A| + c)` since `forestGraph G A` is a forest whose components are the `|A|`
isolated anchors and the `c` components containing sites (in Lean the anchors stay in the
vertex type as isolated vertices).

At the end: an API for mates (`mate`, `areMates_mate`, `mate_mate`, `AreMates.unique`, ...)
and for the types of sites (`InT.isTerminal_or_isIsolate`, `isInner_or_inT`, ...).
-/

namespace FaithfulUnitDistance

open SimpleGraph Finset

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]

omit [DecidableEq V] in
/-- No triangles. -/
theorem IsCubicGirthFive.not_triangle (hG : IsCubicGirthFive G) {u v w : V} (huv : G.Adj u v)
    (hvw : G.Adj v w) (hwu : G.Adj w u) : False := by
  have huv' := G.ne_of_adj huv
  have hvw' := G.ne_of_adj hvw
  have hwu' := G.ne_of_adj hwu
  let c : G.Walk u u := .cons huv (.cons hvw (.cons hwu .nil))
  have hc : c.IsCycle := by
    simp only [c, Walk.cons_isCycle_iff, Walk.cons_isPath_iff, Walk.support_cons,
      Walk.support_nil, Walk.edges_cons, Walk.edges_nil, List.mem_cons,
      Sym2.eq_iff, List.not_mem_nil, Walk.IsPath.nil]
    refine ⟨⟨⟨trivial, ?_⟩, ?_⟩, ?_⟩ <;> grind
  exact (hG.noShortCycles u c hc).1 rfl

/-- **The girth condition**: two distinct vertices have at most one common neighbour. -/
theorem IsCubicGirthFive.common_neighbour_unique (hG : IsCubicGirthFive G) {u v w w' : V}
    (huv : u ≠ v) (huw : G.Adj u w) (hvw : G.Adj v w) (huw' : G.Adj u w') (hvw' : G.Adj v w') :
    w = w' := by
  by_contra hne
  have h1 := G.ne_of_adj huw
  have h2 := G.ne_of_adj hvw
  have h3 := G.ne_of_adj huw'
  have h4 := G.ne_of_adj hvw'
  let c : G.Walk u u := .cons huw (.cons hvw.symm (.cons hvw' (.cons huw'.symm .nil)))
  have hc : c.IsCycle := by
    simp only [c, Walk.cons_isCycle_iff, Walk.cons_isPath_iff, Walk.support_cons,
      Walk.support_nil, Walk.edges_cons, Walk.edges_nil, List.mem_cons,
      Sym2.eq_iff, List.not_mem_nil, Walk.IsPath.nil]
    refine ⟨⟨⟨⟨trivial, ?_⟩, ?_⟩, ?_⟩, ?_⟩ <;> grind
  exact (hG.noShortCycles u c hc).2 rfl

variable {A : Finset V}

/-- Neighbours of an anchor are sites. -/
theorem IsAnchorSet.not_mem_of_adj (hA : IsAnchorSet G A) {a w : V} (ha : a ∈ A) (h : G.Adj a w) :
    w ∉ A := fun hw => hA.1 a ha w hw h

/-- A site has `3 - deg` anchor neighbours. -/
theorem card_N_add_degree (hG : IsCubicGirthFive G) {s : V} (hs : s ∉ A) :
    (N G A s).card + (forestGraph G A).degree s = 3 := by
  rw [degree_forestGraph_of_not_mem hs, N]
  have : #((G.neighborFinset s).filter (· ∈ A)) + #((G.neighborFinset s).filter (· ∉ A)) =
      #(G.neighborFinset s) := Finset.card_filter_add_card_filter_not _
  rw [this, card_neighborFinset_eq_degree, hG.cubic s]

/-- Every site of an anchor set has an anchor neighbour. -/
theorem IsAnchorSet.N_nonempty (hG : IsCubicGirthFive G) (hA : IsAnchorSet G A) {s : V}
    (hs : s ∉ A) : (N G A s).Nonempty := by
  have h := card_N_add_degree hG hs (A := A)
  have h2 := hA.2.2 s
  rw [← Finset.card_pos]
  omega

theorem card_N_of_isTerminal (hG : IsCubicGirthFive G) {t : V} (ht : IsTerminal G A t) :
    (N G A t).card = 2 := by
  have := card_N_add_degree hG ht.1 (A := A)
  have := ht.2
  omega

theorem card_N_of_isIsolate (hG : IsCubicGirthFive G) {t : V} (ht : IsIsolate G A t) :
    (N G A t).card = 3 := by
  have := card_N_add_degree hG ht.1 (A := A)
  have := ht.2
  omega

theorem card_N_of_isInner (hG : IsCubicGirthFive G) {t : V} (ht : IsInner G A t) :
    (N G A t).card = 1 := by
  have := card_N_add_degree hG ht.1 (A := A)
  have := ht.2
  omega

/-- **(3.1)** `|N_t ∩ N_{t'}| ≤ 1` for distinct `t, t'`. -/
theorem card_N_inter_le_one (hG : IsCubicGirthFive G) {t t' : V} (h : t ≠ t') :
    (N G A t ∩ N G A t').card ≤ 1 := by
  rw [Finset.card_le_one]
  intro a ha b hb
  simp only [N, Finset.mem_inter, Finset.mem_filter, mem_neighborFinset] at ha hb
  exact hG.common_neighbour_unique h ha.1.1 ha.2.1 hb.1.1 hb.2.1

/-- **The count** `4|A| = |V| + 2c`, `c` the number of components of `G - A` (anchors are not
counted as components). -/
theorem four_card_eq (hG : IsCubicGirthFive G) (hA : IsAnchorSet G A) :
    4 * A.card = Fintype.card V +
      2 * {C : (forestGraph G A).ConnectedComponent | ∃ s ∉ A, comp G A s = C}.ncard := by
  classical
  set H := forestGraph G A with hHdef
  have hacyc : H.IsAcyclic := hA.2.1
  -- the edge count of the forest
  have hE := hacyc.ncard_edgeSet_add_card_connectedComponent
  -- the components: anchors are singletons
  set S1 : Set H.ConnectedComponent := {C | ∃ s ∉ A, comp G A s = C}
  set S2 : Set H.ConnectedComponent := {C | ∃ a ∈ A, comp G A a = C}
  have hiso : ∀ {a s : V}, a ∈ A → comp G A a = comp G A s → a = s := fun ha h =>
    eq_of_reachable_forestGraph ha (ConnectedComponent.exact h)
  have hunion : S1 ∪ S2 = Set.univ := by
    ext C
    simp only [Set.mem_union, Set.mem_univ, iff_true]
    induction C using ConnectedComponent.ind with
    | h v =>
      by_cases hv : v ∈ A
      · exact Or.inr ⟨v, hv, rfl⟩
      · exact Or.inl ⟨v, hv, rfl⟩
  have hdisj : Disjoint S1 S2 := by
    rw [Set.disjoint_left]
    rintro C ⟨s, hs, rfl⟩ ⟨a, ha, hC⟩
    exact hs (hiso ha hC ▸ ha)
  have hS2 : S2.ncard = A.card := by
    have : S2 = (fun a => comp G A a) '' (A : Set V) := by
      ext C; simp [S2]
    rw [this, Set.InjOn.ncard_image (fun a ha b _ hab => hiso ha hab), Set.ncard_coe_finset]
  have hcomp : Nat.card H.ConnectedComponent = A.card + S1.ncard := by
    rw [← Set.ncard_univ, ← hunion, Set.ncard_union_eq hdisj (Set.toFinite _) (Set.toFinite _),
      hS2, add_comm]
  -- the degree count
  have hdeg := H.sum_degrees_eq_twice_card_edges
  have hEF : H.edgeSet.ncard = #H.edgeFinset := by
    rw [← Set.ncard_coe_finset, coe_edgeFinset]
  have hpt : ∀ v, H.degree v + (N G A v).card + (if v ∈ A then 3 else 0) = 3 := by
    intro v
    by_cases hv : v ∈ A
    · have h0 : (N G A v).card = 0 := by
        rw [Finset.card_eq_zero, N, Finset.filter_eq_empty_iff]
        intro w hw hwA
        exact hA.1 v hv w hwA ((mem_neighborFinset _ _ _).1 hw)
      rw [degree_forestGraph_of_mem hv, h0, ite_eq_left hv]
    · rw [ite_eq_right hv, add_zero, add_comm]
      exact card_N_add_degree hG hv
  have hsum : ∑ v, (H.degree v + (N G A v).card + (if v ∈ A then 3 else 0)) =
      3 * Fintype.card V := by
    rw [Finset.sum_congr rfl (fun v _ => hpt v)]
    simp [mul_comm]
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib] at hsum
  have hA3 : ∑ v, (if v ∈ A then 3 else 0) = 3 * A.card := by
    rw [Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_const, smul_eq_mul, mul_comm]
  have hN : ∑ v, (N G A v).card = 3 * A.card := by
    have h1 : ∀ v, (N G A v).card = ∑ a ∈ A, if G.Adj v a then 1 else 0 := by
      intro v
      rw [← Finset.card_filter]
      congr 1
      ext a
      simp [N, and_comm]
    rw [Finset.sum_congr rfl (fun v _ => h1 v), Finset.sum_comm]
    have h2 : ∀ a ∈ A, (∑ v, if G.Adj v a then 1 else 0) = 3 := by
      intro a _
      rw [← Finset.card_filter, ← hG.cubic a, ← card_neighborFinset_eq_degree]
      congr 1
      ext v
      simp [G.adj_comm]
    rw [Finset.sum_congr rfl h2, Finset.sum_const, smul_eq_mul, mul_comm]
  rw [hA3, hN, hdeg] at hsum
  rw [hcomp, hEF, Nat.card_eq_fintype_card] at hE
  show 4 * A.card = Fintype.card V + 2 * S1.ncard
  omega

/-- A terminal has exactly one mate. -/
theorem existsUnique_mate (hG : IsCubicGirthFive G) (hA : IsAnchorSet G A) {t : V}
    (ht : IsTerminal G A t) : ∃! t', AreMates G A t t' := by
  have h := existsUnique_other_end hA.2.1 hA.2.2 ht.2
  obtain ⟨t', ⟨h1, h2, h3⟩, h4⟩ := h
  have hnotA : ∀ {s : V}, (forestGraph G A).degree s = 1 → s ∉ A := fun hs hsA => by
    rw [degree_forestGraph_of_mem hsA] at hs; exact absurd hs (by norm_num)
  refine ⟨t', ⟨ht, ⟨hnotA h2, h2⟩, h1.symm, h3.symm⟩, ?_⟩
  rintro y ⟨-, hy, hyt, hyc⟩
  exact h4 y ⟨Ne.symm hyt, hy.2, hyc.symm⟩

theorem AreMates.symm {t t' : V} (h : AreMates G A t t') : AreMates G A t' t :=
  ⟨h.2.1, h.1, h.2.2.1.symm, h.2.2.2.symm⟩

/-- Minimum sets exist as soon as anchor sets exist. -/
theorem exists_isMinimumSet (h : ∃ A, IsAnchorSet G A) : ∃ A, IsMinimumSet G A := by
  classical
  obtain ⟨A₀, hA₀⟩ := h
  obtain ⟨A, hA, hmin⟩ := Finset.exists_min_image ((univ : Finset (Finset V)).filter
    (IsAnchorSet G)) Finset.card ⟨A₀, by simpa using hA₀⟩
  refine ⟨A, by simpa using hA, fun B hB => hmin B (by simpa using hB)⟩


/-! ### Further API: membership in `N`, mates, components -/

theorem mem_N {t a : V} : a ∈ N G A t ↔ G.Adj t a ∧ a ∈ A := by
  simp [N]

theorem N_subset (t : V) : N G A t ⊆ A := fun _ h => (mem_N.1 h).2

theorem IsAnchorSet.not_mem_of_mem_N (hA : IsAnchorSet G A) {t a : V} (ha : a ∈ N G A t) :
    t ∉ A := fun htA => hA.1 a (mem_N.1 ha).2 t htA (mem_N.1 ha).1.symm

theorem not_mem_of_degree_eq_one {s : V} (h : (forestGraph G A).degree s = 1) : s ∉ A :=
  fun hs => by rw [degree_forestGraph_of_mem hs] at h; exact absurd h (by norm_num)

theorem IsTerminal.inT {s : V} (h : IsTerminal G A s) : InT G A s := ⟨h.1, h.2.le⟩

theorem IsIsolate.inT {s : V} (h : IsIsolate G A s) : InT G A s := ⟨h.1, by rw [h.2]; omega⟩

theorem InT.isTerminal_or_isIsolate {s : V} (h : InT G A s) : IsTerminal G A s ∨ IsIsolate G A s := by
  rcases Nat.le_one_iff_eq_zero_or_eq_one.1 h.2 with h0 | h1
  · exact Or.inr ⟨h.1, h0⟩
  · exact Or.inl ⟨h.1, h1⟩

theorem IsTerminal.not_isIsolate {s : V} (h : IsTerminal G A s) : ¬ IsIsolate G A s :=
  fun h' => by have := h.2; rw [h'.2] at this; exact absurd this (by norm_num)

theorem IsInner.not_inT {s : V} (h : IsInner G A s) : ¬ InT G A s :=
  fun h' => by have := h'.2; rw [h.2] at this; exact absurd this (by norm_num)

/-- A site is inner, a terminal or an isolate. -/
theorem isInner_or_inT (hA : IsAnchorSet G A) {s : V} (hs : s ∉ A) : IsInner G A s ∨ InT G A s := by
  have := hA.2.2 s
  rcases Nat.lt_or_ge ((forestGraph G A).degree s) 2 with h | h
  · exact Or.inr ⟨hs, by omega⟩
  · exact Or.inl ⟨hs, by omega⟩

theorem AreMates.comp_eq {t t' : V} (h : AreMates G A t t') : comp G A t = comp G A t' := h.2.2.2

theorem AreMates.ne {t t' : V} (h : AreMates G A t t') : t ≠ t' := h.2.2.1

/-- Mates are unique. -/
theorem AreMates.unique (hG : IsCubicGirthFive G) (hA : IsAnchorSet G A) {t t' t'' : V}
    (h' : AreMates G A t t') (h'' : AreMates G A t t'') : t' = t'' :=
  (existsUnique_mate hG hA h'.1).unique h' h''

/-- A terminal in the component of a terminal `t` is `t` or its mate. -/
theorem eq_or_areMates_of_comp_eq {t t' : V} (ht : IsTerminal G A t) (ht' : IsTerminal G A t')
    (h : comp G A t = comp G A t') : t = t' ∨ AreMates G A t t' := by
  by_cases htt : t = t'
  · exact Or.inl htt
  · exact Or.inr ⟨ht, ht', htt, h⟩

/-- The mate of a terminal (an arbitrary vertex otherwise). -/
noncomputable def mate (G : SimpleGraph V) [DecidableRel G.Adj] (A : Finset V) (t : V) : V :=
  @Classical.epsilon V ⟨t⟩ (AreMates G A t)

theorem areMates_mate (hG : IsCubicGirthFive G) (hA : IsAnchorSet G A) {t : V}
    (ht : IsTerminal G A t) : AreMates G A t (mate G A t) :=
  @Classical.epsilon_spec V (AreMates G A t) (existsUnique_mate hG hA ht).exists

theorem AreMates.eq_mate (hG : IsCubicGirthFive G) (hA : IsAnchorSet G A) {t t' : V}
    (h : AreMates G A t t') : t' = mate G A t :=
  h.unique hG hA (areMates_mate hG hA h.1)

theorem mate_mate (hG : IsCubicGirthFive G) (hA : IsAnchorSet G A) {t : V}
    (ht : IsTerminal G A t) : mate G A (mate G A t) = t :=
  ((areMates_mate hG hA ht).symm.eq_mate hG hA).symm

theorem isTerminal_mate (hG : IsCubicGirthFive G) (hA : IsAnchorSet G A) {t : V}
    (ht : IsTerminal G A t) : IsTerminal G A (mate G A t) :=
  (areMates_mate hG hA ht).2.1

omit [Fintype V] [DecidableEq V] [DecidableRel G.Adj] in
/-- Adjacent vertices of `G - A` lie in the same path component. -/
theorem comp_eq_of_adj {u v : V} (h : (forestGraph G A).Adj u v) : comp G A u = comp G A v :=
  ConnectedComponent.connectedComponentMk_eq_of_adj h

/-- The anchors of a site that are in `N t` for another `t ∈ T`: at most one. -/
theorem eq_of_mem_N_inter (hG : IsCubicGirthFive G) {t s a b : V} (hts : t ≠ s)
    (ha : a ∈ N G A t) (ha' : a ∈ N G A s) (hb : b ∈ N G A t) (hb' : b ∈ N G A s) : a = b :=
  hG.common_neighbour_unique hts (mem_N.1 ha).1 (mem_N.1 ha').1 (mem_N.1 hb).1 (mem_N.1 hb').1

end FaithfulUnitDistance
