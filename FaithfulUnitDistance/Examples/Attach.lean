module

public import FaithfulUnitDistance.Packets.Defs

@[expose] public section

/-!
# Attaching copies of a rooted graph

This file contains the graph-theoretic tools for the examples of Section 10 of the paper
(Proposition 10.3 and the variant with a marker).

`attach C ι H x₀` is the graph on `Y ⊕ (I × X)` consisting of the graph `C` on `Y` and, for every
`i : I`, a copy `{i} × X` of the graph `H`, the vertex `(i, x₀)` of the copy being joined to the
vertex `ι i` of `C`. Every graph of the examples is obtained from small graphs by this
construction. The attaching edges are bridges, so the construction preserves acyclicity, and
cycles of length three or four of `attach C ι H x₀` lie in `C` or in one copy of `H`.

We also record
* `NoShortCycles` in terms of triangles and quadrilaterals given by their vertices;
* counting of a finite set of vertices of `attach C ι H x₀` block by block;
* restriction of anchor sets to induced copies (`IsAnchorSet.restr`).
-/

namespace FaithfulUnitDistance.Examples

open SimpleGraph Finset

/-! ## Short cycles via vertices -/

section ShortCycles

variable {V : Type*} (G : SimpleGraph V)

/-- `G` has no triangle. -/
def NoTriangle : Prop := ∀ a b c, G.Adj a b → G.Adj b c → G.Adj c a → False

/-- `G` has no cycle of length four, given by its four distinct vertices. -/
def NoQuadrilateral : Prop :=
  ∀ a b c d, G.Adj a b → G.Adj b c → G.Adj c d → G.Adj d a → a ≠ c → b ≠ d → False

variable {G}

theorem noShortCycles_of (h₃ : NoTriangle G) (h₄ : NoQuadrilateral G) : NoShortCycles G := by
  intro v c hc
  constructor
  · intro hl
    match c, hl with
    | .cons h₁ (.cons h₂ (.cons h₃' .nil)), _ => exact h₃ _ _ _ h₁ h₂ h₃'
  · intro hl
    match c, hl with
    | .cons (v := a) h₁ (.cons (v := b) h₂ (.cons (v := d) h₃' (.cons h₄' .nil))), _ =>
      have hn := hc.support_nodup
      simp only [Walk.support_cons, Walk.support_nil, List.tail_cons, List.nodup_cons,
        List.mem_cons, List.not_mem_nil, or_false, not_or] at hn
      exact h₄ _ _ _ _ h₁ h₂ h₃' h₄' (fun h => hn.2.1.2 h.symm) hn.1.2.1
end ShortCycles

/-! ## The construction -/

variable {Y I X : Type*}

/-- The adjacency relation of `attach C ι H x₀`. -/
def attachAdj (C : SimpleGraph Y) (ι : I → Y) (H : SimpleGraph X) (x₀ : X) :
    Y ⊕ (I × X) → Y ⊕ (I × X) → Prop
  | .inl y, .inl y' => C.Adj y y'
  | .inl y, .inr (i, x) => ι i = y ∧ x = x₀
  | .inr (i, x), .inl y => ι i = y ∧ x = x₀
  | .inr (i, x), .inr (j, x') => i = j ∧ H.Adj x x'

/-- The graph `C` with a copy of `H` for every `i : I`, the copy of `x₀` joined to `ι i`. -/
def attach (C : SimpleGraph Y) (ι : I → Y) (H : SimpleGraph X) (x₀ : X) :
    SimpleGraph (Y ⊕ (I × X)) where
  Adj := attachAdj C ι H x₀
  symm := ⟨by
    rintro (y | ⟨i, x⟩) (y' | ⟨j, x'⟩) h <;> simp only [attachAdj] at h ⊢
    · exact h.symm
    · exact h
    · exact h
    · exact ⟨h.1.symm, h.2.symm⟩⟩
  loopless := ⟨by
    rintro (y | ⟨i, x⟩) h <;> simp only [attachAdj] at h
    · exact C.irrefl h
    · exact H.irrefl h.2⟩

variable (C : SimpleGraph Y) (ι : I → Y) (H : SimpleGraph X) (x₀ : X)

@[simp] theorem attach_adj_inl_inl {y y' : Y} :
    (attach C ι H x₀).Adj (.inl y) (.inl y') ↔ C.Adj y y' := Iff.rfl

@[simp] theorem attach_adj_inl_inr {y : Y} {i : I} {x : X} :
    (attach C ι H x₀).Adj (.inl y) (.inr (i, x)) ↔ ι i = y ∧ x = x₀ := Iff.rfl

@[simp] theorem attach_adj_inr_inl {y : Y} {i : I} {x : X} :
    (attach C ι H x₀).Adj (.inr (i, x)) (.inl y) ↔ ι i = y ∧ x = x₀ := Iff.rfl

@[simp] theorem attach_adj_inr_inr {i j : I} {x x' : X} :
    (attach C ι H x₀).Adj (.inr (i, x)) (.inr (j, x')) ↔ i = j ∧ H.Adj x x' := Iff.rfl

instance [DecidableEq Y] [DecidableEq I] [DecidableEq X] [DecidableRel C.Adj]
    [DecidableRel H.Adj] : DecidableRel (attach C ι H x₀).Adj
  | .inl y, .inl y' => inferInstanceAs (Decidable (C.Adj y y'))
  | .inl y, .inr (i, x) => inferInstanceAs (Decidable (ι i = y ∧ x = x₀))
  | .inr (i, x), .inl y => inferInstanceAs (Decidable (ι i = y ∧ x = x₀))
  | .inr (i, x), .inr (j, x') => inferInstanceAs (Decidable (i = j ∧ H.Adj x x'))

/-- The inclusion of `C`. -/
def inlHom : C →g attach C ι H x₀ := ⟨Sum.inl, fun h => h⟩

/-- The inclusion of the copy `i` of `H`. -/
def blockHom (i : I) : H →g attach C ι H x₀ := ⟨fun x => Sum.inr (i, x), fun h => ⟨rfl, h⟩⟩

theorem blockHom_injective (i : I) : Function.Injective (blockHom C ι H x₀ i) := by
  intro x x' h
  have h' : (Sum.inr (i, x) : Y ⊕ (I × X)) = Sum.inr (i, x') := h
  simpa using h'

/-! ## Reachability and acyclicity -/

/-- Reachability is transported by a map sending adjacent vertices to reachable ones. -/
theorem reachable_transport {V W : Type*} {G : SimpleGraph V} {G' : SimpleGraph W} (f : V → W)
    (hf : ∀ u v, G.Adj u v → G'.Reachable (f u) (f v)) {a b : V} (h : G.Reachable a b) :
    G'.Reachable (f a) (f b) := by
  obtain ⟨p⟩ := h
  induction p with
  | nil => rfl
  | cons hadj _ ih => exact (hf _ _ hadj).trans ih

/-- A map constant along the edges is constant along walks. -/
theorem eq_of_reachable_of_const {V W : Type*} {G : SimpleGraph V} (f : V → W)
    (hf : ∀ u v, G.Adj u v → f u = f v) {a b : V} (h : G.Reachable a b) : f a = f b := by
  have := reachable_transport (G' := (⊥ : SimpleGraph W)) f
    (fun u v huv => by rw [hf u v huv]) h
  exact reachable_bot.mp this

theorem isAcyclic_attach (hC : C.IsAcyclic) (hH : H.IsAcyclic) :
    (attach C ι H x₀).IsAcyclic := by
  classical
  rw [isAcyclic_iff_forall_adj_isBridge] at hC hH ⊢
  -- the attaching edges are bridges
  have hatt : ∀ i : I, (attach C ι H x₀).IsBridge s(.inl (ι i), .inr (i, x₀)) := by
    intro i
    rw [isBridge_iff]
    intro hr
    have := eq_of_reachable_of_const
      (fun v : Y ⊕ (I × X) => Sum.elim (fun _ => False) (fun p => p.1 = i) v) ?_ hr
    · simp at this
    · intro u v huv
      rw [deleteEdges_adj, Set.mem_singleton_iff] at huv
      obtain ⟨hadj, hne⟩ := huv
      rcases u with u | ⟨k, w⟩ <;> rcases v with v | ⟨l, w'⟩
      · rfl
      · obtain ⟨rfl, rfl⟩ := hadj
        simp only [Sum.elim_inl, Sum.elim_inr, eq_iff_iff, false_iff]
        rintro rfl
        exact hne rfl
      · obtain ⟨rfl, rfl⟩ := hadj
        simp only [Sum.elim_inl, Sum.elim_inr, eq_iff_iff, iff_false]
        rintro rfl
        exact hne Sym2.eq_swap
      · obtain ⟨rfl, -⟩ := hadj
        rfl
  rintro (y | ⟨i, x⟩) (y' | ⟨j, x'⟩) h
  · -- an edge of `C`
    have hb := hC h
    rw [isBridge_iff] at hb ⊢
    intro hr
    apply hb
    have := reachable_transport (G' := C.deleteEdges {s(y, y')})
      (fun v : Y ⊕ (I × X) => Sum.elim id (fun p => ι p.1) v) ?_ hr
    · exact this
    · intro u v huv
      rw [deleteEdges_adj, Set.mem_singleton_iff] at huv
      obtain ⟨hadj, hne⟩ := huv
      rcases u with u | ⟨k, w⟩ <;> rcases v with v | ⟨l, w'⟩
      · refine Adj.reachable (deleteEdges_adj.mpr ⟨hadj, fun he => hne ?_⟩)
        have := congrArg (Sym2.map (Sum.inl : Y → Y ⊕ (I × X))) (Set.mem_singleton_iff.mp he)
        simpa using this
      · obtain ⟨rfl, -⟩ := hadj
        exact Reachable.refl _
      · obtain ⟨rfl, -⟩ := hadj
        exact Reachable.refl _
      · obtain ⟨rfl, -⟩ := hadj
        exact Reachable.refl _
  · obtain ⟨rfl, rfl⟩ := h
    exact hatt j
  · obtain ⟨rfl, rfl⟩ := h
    rw [Sym2.eq_swap]
    exact hatt i
  · -- an edge of a copy of `H`
    obtain ⟨rfl, h⟩ := h
    have hb := hH h
    rw [isBridge_iff] at hb ⊢
    intro hr
    apply hb
    have := reachable_transport (G' := H.deleteEdges {s(x, x')})
      (fun v : Y ⊕ (I × X) => Sum.elim (fun _ => x₀) (fun p => if p.1 = i then p.2 else x₀) v)
      ?_ hr
    · simpa using this
    · intro u v huv
      rw [deleteEdges_adj, Set.mem_singleton_iff] at huv
      obtain ⟨hadj, hne⟩ := huv
      rcases u with u | ⟨k, w⟩ <;> rcases v with v | ⟨l, w'⟩
      · exact Reachable.refl _
      · obtain ⟨-, rfl⟩ := hadj
        simp only [Sum.elim_inl, Sum.elim_inr, ite_self]
        exact Reachable.refl _
      · obtain ⟨-, rfl⟩ := hadj
        simp only [Sum.elim_inl, Sum.elim_inr, ite_self]
        exact Reachable.refl _
      · obtain ⟨rfl, hadj⟩ := hadj
        by_cases hk : k = i
        · subst hk
          simp only [Sum.elim_inr, ite_true]
          refine Adj.reachable (deleteEdges_adj.mpr ⟨hadj, fun he => hne ?_⟩)
          have := congrArg (Sym2.map fun z => (Sum.inr (k, z) : Y ⊕ (I × X)))
            (Set.mem_singleton_iff.mp he)
          simpa using this
        · simp only [Sum.elim_inr, hk, ite_false]
          exact Reachable.refl _

/-! ## Connectivity -/

theorem connected_attach (hC : C.Connected) (hH : H.Connected) :
    (attach C ι H x₀).Connected := by
  obtain ⟨y₀⟩ := hC.nonempty
  have hl : ∀ y, (attach C ι H x₀).Reachable (.inl y₀) (.inl y) := fun y =>
    (hC.preconnected y₀ y).map (inlHom C ι H x₀)
  have hr : ∀ i x, (attach C ι H x₀).Reachable (.inl y₀) (.inr (i, x)) := fun i x =>
    (hl (ι i)).trans <| (Adj.reachable (show (attach C ι H x₀).Adj (.inl (ι i)) (.inr (i, x₀))
      from ⟨rfl, rfl⟩)).trans <| (hH.preconnected x₀ x).map (blockHom C ι H x₀ i)
  have : Nonempty (Y ⊕ (I × X)) := ⟨.inl y₀⟩
  refine Connected.mk fun u v => ?_
  have h : ∀ w, (attach C ι H x₀).Reachable (.inl y₀) w := by
    rintro (y | ⟨i, x⟩)
    · exact hl y
    · exact hr i x
  exact (h u).symm.trans (h v)

theorem connected_bot_unit : (⊥ : SimpleGraph Unit).Connected := by
  have : Nonempty Unit := ⟨()⟩
  exact Connected.mk fun u v => by rw [Subsingleton.elim u v]

/-! ## Short cycles -/

theorem noTriangle_attach (hC : NoTriangle C) (hH : NoTriangle H) :
    NoTriangle (attach C ι H x₀) := by
  rintro (a | ⟨i, a⟩) (b | ⟨j, b⟩) (c | ⟨k, c⟩) h₁ h₂ h₃ <;>
    simp only [attach_adj_inl_inl, attach_adj_inl_inr, attach_adj_inr_inl,
      attach_adj_inr_inr] at h₁ h₂ h₃
  · exact hC _ _ _ h₁ h₂ h₃
  all_goals first
    | (obtain ⟨rfl, h₁⟩ := h₁; obtain ⟨rfl, h₂⟩ := h₂; exact hH _ _ _ h₁ h₂ h₃.2)
    | simp_all

theorem noQuadrilateral_attach (hC : NoQuadrilateral C) (hH : NoQuadrilateral H) :
    NoQuadrilateral (attach C ι H x₀) := by
  rintro (a | ⟨i, a⟩) (b | ⟨j, b⟩) (c | ⟨k, c⟩) (d | ⟨l, d⟩) h₁ h₂ h₃ h₄ hac hbd <;>
    simp only [attach_adj_inl_inl, attach_adj_inl_inr, attach_adj_inr_inl,
      attach_adj_inr_inr] at h₁ h₂ h₃ h₄ <;>
    simp only [ne_eq, Sum.inl.injEq, Sum.inr.injEq, Prod.mk.injEq, reduceCtorEq,
      not_false_eq_true, not_and] at hac hbd
  · exact hC _ _ _ _ h₁ h₂ h₃ h₄ hac hbd
  all_goals first
    | (obtain ⟨rfl, h₁⟩ := h₁; obtain ⟨rfl, h₂⟩ := h₂; obtain ⟨rfl, h₃⟩ := h₃
       exact hH _ _ _ _ h₁ h₂ h₃ h₄.2 (hac rfl) (hbd rfl))
    | simp_all

/-! ## Degrees -/

section Degrees

variable [Fintype Y] [Fintype I] [Fintype X] [DecidableEq Y] [DecidableEq I] [DecidableEq X]
  [DecidableRel C.Adj] [DecidableRel H.Adj]

theorem degree_eq_sum {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] (v : V) :
    G.degree v = ∑ w, if G.Adj v w then 1 else 0 := by
  rw [← card_neighborFinset_eq_degree, neighborFinset_eq_filter, card_filter]

theorem attach_degree_inl (y : Y) :
    (attach C ι H x₀).degree (.inl y) = C.degree y + (univ.filter (ι · = y)).card := by
  rw [degree_eq_sum, degree_eq_sum, Fintype.sum_sum_type, Fintype.sum_prod_type, card_filter]
  simp only [attach_adj_inl_inl, attach_adj_inl_inr, ite_and, sum_ite_irrel, sum_const_zero,
    sum_ite_eq', mem_univ, ite_true]

theorem attach_degree_inr (i : I) (x : X) :
    (attach C ι H x₀).degree (.inr (i, x)) = H.degree x + if x = x₀ then 1 else 0 := by
  rw [degree_eq_sum, degree_eq_sum, Fintype.sum_sum_type, Fintype.sum_prod_type]
  simp only [attach_adj_inr_inl, attach_adj_inr_inr, ite_and, sum_ite_irrel, sum_const_zero,
    sum_ite_eq, mem_univ, ite_true]
  rw [add_comm]

end Degrees

/-! ## Anchor sets -/

section Anchors

variable {V W : Type*} [Fintype V] [DecidableEq V] [Fintype W] [DecidableEq W]

/-- The vertices `w` with `f w ∈ A`. -/
def restr (A : Finset V) (f : W → V) : Finset W := univ.filter fun w => f w ∈ A

@[simp] theorem mem_restr {A : Finset V} {f : W → V} {w : W} : w ∈ restr A f ↔ f w ∈ A := by
  simp [restr]

theorem card_restr (A : Finset V) (f : W → V) :
    (restr A f).card = ∑ w, if f w ∈ A then 1 else 0 :=
  card_filter _ _

theorem forest_degree_eq_sum (G : SimpleGraph V) [DecidableRel G.Adj] (A : Finset V) (v : V) :
    (forestGraph G A).degree v = ∑ w, if G.Adj v w ∧ v ∉ A ∧ w ∉ A then 1 else 0 :=
  degree_eq_sum _ v

theorem forest_degree_of_mem (G : SimpleGraph V) [DecidableRel G.Adj] {A : Finset V} {v : V}
    (hv : v ∈ A) : (forestGraph G A).degree v = 0 := by
  rw [forest_degree_eq_sum]
  simp [hv]

theorem forest_degree_eq_zero (G : SimpleGraph V) [DecidableRel G.Adj] {A : Finset V} {v : V}
    (hv : ∀ w, G.Adj v w → w ∈ A) : (forestGraph G A).degree v = 0 := by
  rw [forest_degree_eq_sum]
  refine sum_eq_zero fun w _ => ite_eq_right_iff.mpr fun h => absurd (hv w h.1) h.2.2

theorem three_le_forest_degree (G : SimpleGraph V) [DecidableRel G.Adj] {A : Finset V}
    {v a b c : V} (hv : v ∉ A) (ha : G.Adj v a) (hb : G.Adj v b) (hc : G.Adj v c) (ha' : a ∉ A)
    (hb' : b ∉ A) (hc' : c ∉ A) (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    3 ≤ (forestGraph G A).degree v := by
  rw [← card_neighborFinset_eq_degree]
  have : ({a, b, c} : Finset V) ⊆ (forestGraph G A).neighborFinset v := by
    intro u hu
    simp only [mem_insert, mem_singleton] at hu
    rw [mem_neighborFinset]
    rcases hu with rfl | rfl | rfl
    · exact ⟨ha, hv, ha'⟩
    · exact ⟨hb, hv, hb'⟩
    · exact ⟨hc, hv, hc'⟩
  refine le_trans ?_ (card_le_card this)
  rw [card_insert_of_notMem (by simp [hab, hac]), card_insert_of_notMem (by simp [hbc]),
    card_singleton]

/-- The restriction of an anchor set to an induced copy is an anchor set. -/
theorem isAnchorSet_restr {G : SimpleGraph V} [DecidableRel G.Adj] {H : SimpleGraph W}
    [DecidableRel H.Adj] {A : Finset V} (hA : IsAnchorSet G A) (f : W → V)
    (hf : Function.Injective f) (hadj : ∀ w w', H.Adj w w' ↔ G.Adj (f w) (f w')) :
    IsAnchorSet H (restr A f) := by
  obtain ⟨hind, hac, hdeg⟩ := hA
  let φ : forestGraph H (Examples.restr A f) →g forestGraph G A :=
    ⟨f, fun {w w'} h => ⟨(hadj w w').mp h.1, by simpa using h.2.1, by simpa using h.2.2⟩⟩
  refine ⟨fun a ha b hb h => hind _ (mem_restr.mp ha) _ (mem_restr.mp hb) ((hadj a b).mp h),
    hac.comap φ hf, fun w => le_trans ?_ (hdeg (f w))⟩
  rw [← card_neighborFinset_eq_degree, ← card_neighborFinset_eq_degree]
  refine card_le_card_of_injOn f (fun u hu => ?_) hf.injOn
  simp only [coe_neighborFinset] at hu ⊢
  exact φ.map_adj hu

end Anchors

section Lift

variable [Fintype Y] [Fintype I] [Fintype X] [DecidableEq Y] [DecidableEq I] [DecidableEq X]
  [DecidableRel C.Adj] [DecidableRel H.Adj]

/-- The vertices of `attach C ι H x₀` lying over `AC` or over `AH` in some copy. -/
def liftSet (AC : Finset Y) (AH : Finset X) : Finset (Y ⊕ (I × X)) := AC.disjSum (univ ×ˢ AH)

variable {AC : Finset Y} {AH : Finset X}

@[simp] theorem inl_mem_liftSet {y : Y} : Sum.inl y ∈ liftSet (I := I) AC AH ↔ y ∈ AC := by
  simp [liftSet]

@[simp] theorem inr_mem_liftSet {i : I} {x : X} : Sum.inr (i, x) ∈ liftSet AC AH ↔ x ∈ AH := by
  simp [liftSet]

theorem card_liftSet : (liftSet (I := I) AC AH).card = AC.card + Fintype.card I * AH.card := by
  simp [liftSet, card_disjSum, card_product]

/-- Counting a set of vertices of `attach C ι H x₀` over `C` and over every copy of `H`. -/
theorem card_split (A : Finset (Y ⊕ (I × X))) :
    A.card = (restr A Sum.inl).card + ∑ i, (restr A fun x => Sum.inr (i, x)).card := by
  rw [← filter_univ_mem A, card_filter, Fintype.sum_sum_type, Fintype.sum_prod_type, card_restr]
  simp only [card_restr, filter_univ_mem]

theorem forestGraph_attach_le :
    forestGraph (attach C ι H x₀) (liftSet AC AH) ≤
      attach (forestGraph C AC) ι (forestGraph H AH) x₀ := by
  rintro (y | ⟨i, x⟩) (y' | ⟨j, x'⟩) ⟨h, h₁, h₂⟩ <;>
    simp only [inl_mem_liftSet, inr_mem_liftSet] at h₁ h₂
  · exact ⟨h, h₁, h₂⟩
  · exact h
  · exact h
  · exact ⟨h.1, h.2, h₁, h₂⟩

theorem forest_degree_attach_inl (y : Y) (hy : y ∉ AC) :
    (forestGraph (attach C ι H x₀) (liftSet AC AH)).degree (.inl y) =
      (forestGraph C AC).degree y + if x₀ ∈ AH then 0 else (univ.filter (ι · = y)).card := by
  rw [forest_degree_eq_sum, forest_degree_eq_sum, Fintype.sum_sum_type, Fintype.sum_prod_type,
    card_filter]
  simp only [attach_adj_inl_inl, attach_adj_inl_inr, inl_mem_liftSet, inr_mem_liftSet, hy,
    not_false_eq_true, true_and, and_assoc, ite_and, sum_ite_irrel, sum_const_zero, sum_ite_eq',
    mem_univ, ite_true]
  split_ifs <;> simp_all

theorem forest_degree_attach_inr (i : I) (x : X) (hx : x ∉ AH) :
    (forestGraph (attach C ι H x₀) (liftSet AC AH)).degree (.inr (i, x)) =
      (forestGraph H AH).degree x + if x = x₀ ∧ ι i ∉ AC then 1 else 0 := by
  rw [forest_degree_eq_sum, forest_degree_eq_sum, Fintype.sum_sum_type, Fintype.sum_prod_type]
  simp only [attach_adj_inr_inl, attach_adj_inr_inr, inl_mem_liftSet, inr_mem_liftSet, hx,
    not_false_eq_true, true_and, and_assoc, ite_and, sum_ite_irrel, sum_const_zero, sum_ite_eq,
    mem_univ, ite_true]
  rw [add_comm]

/-- The lift of anchor sets of `C` and `H` is an anchor set of `attach C ι H x₀`, provided the
attaching edges create no adjacent anchors and no vertex of degree three in the forest. -/
theorem isAnchorSet_liftSet (hC : IsAnchorSet C AC) (hH : IsAnchorSet H AH)
    (hind : ∀ i, ι i ∈ AC → x₀ ∉ AH)
    (hdegC : x₀ ∉ AH → ∀ y ∉ AC, (forestGraph C AC).degree y + (univ.filter (ι · = y)).card ≤ 2)
    (hdegH : x₀ ∉ AH → ∀ i, ι i ∉ AC → (forestGraph H AH).degree x₀ + 1 ≤ 2) :
    IsAnchorSet (attach C ι H x₀) (liftSet AC AH) := by
  refine ⟨?_, (isAcyclic_attach _ _ _ _ hC.2.1 hH.2.1).anti (forestGraph_attach_le C ι H x₀), ?_⟩
  · rintro (y | ⟨i, x⟩) ha (y' | ⟨j, x'⟩) hb h <;>
      simp only [inl_mem_liftSet, inr_mem_liftSet] at ha hb <;>
      simp only [attach_adj_inl_inl, attach_adj_inl_inr, attach_adj_inr_inl,
        attach_adj_inr_inr] at h
    · exact hC.1 _ ha _ hb h
    · obtain ⟨rfl, rfl⟩ := h; exact hind _ ha hb
    · obtain ⟨rfl, rfl⟩ := h; exact hind _ hb ha
    · exact hH.1 _ ha _ hb h.2
  · rintro (y | ⟨i, x⟩)
    · by_cases hy : y ∈ AC
      · rw [forest_degree_of_mem _ (by simpa using hy)]; omega
      rw [forest_degree_attach_inl _ _ _ _ y hy]
      split_ifs with hx
      · simpa using hC.2.2 y
      · exact hdegC hx y hy
    · by_cases hx : x ∈ AH
      · rw [forest_degree_of_mem _ (by simpa using hx)]; omega
      rw [forest_degree_attach_inr _ _ _ _ i x hx]
      split_ifs with h
      · obtain ⟨rfl, h⟩ := h
        exact hdegH hx i h
      · simpa using hH.2.2 x

end Lift

end FaithfulUnitDistance.Examples
