module

public import FaithfulUnitDistance.Anchors.Defs
public import FaithfulUnitDistance.Basic.Flex
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
public import Mathlib.Combinatorics.SimpleGraph.Paths
public import Mathlib.Combinatorics.SimpleGraph.Maps

@[expose] public section

/-!
# Reduction to connected cubic graphs (Lemma 2.1 of the paper)

**Lemma 2.1.** If every connected cubic graph of girth at least five has a faithful unit-distance
placement that is regular, then so has every finite graph of maximum degree at most `3` with no
cycle of length `3` or `4` (`reduction`).

The two steps of the paper's proof are formalised as follows.

* *Components* (`exists_faithful_regular_of_parts`). If the vertices are partitioned by a map
  `f : W → ι` that is constant along edges, faithful regular placements of the induced graphs on
  the fibres, translated so that vertices of different fibres are at distance at least two, form a
  faithful regular placement of the whole graph. Applied to the connected components
  (`exists_faithful_regular_of_cubic`).
* *Attaching copies of `H`* (`extGraph`). `H = gadget` is the Petersen graph with one edge
  subdivided by a new vertex `w = 10`. At every vertex `v` we attach `3 - deg v` copies of `H`,
  joining `v` to the vertex `w` of each copy. The resulting graph `G'` is cubic
  (`extGraph_degree`), has no cycle of length `3` or `4` (`extGraph_noShortCycles`), and contains
  `G` as an induced subgraph (`extEmbedding`). Restriction to an induced subgraph keeps
  faithfulness and regularity (`IsFaithfulC.comp_embedding`, `IsRegular.comp_embedding`).

## Deviations from the paper

* The order of the two steps is exchanged: the copies of `H` are attached to `G` itself, and the
  component step is applied to `G'`, whose components are connected cubic graphs of girth at least
  five. This avoids proving that `G'` is connected when `G` is.
* The paper's argument for the girth of `G'` (the edges joining `G` to the copies of `H` are
  bridges) is replaced by a local one: a cycle of length `3` or `4` is a closed walk `a b c a` or
  `a b c d a` with `a ≠ c`, `b ≠ d` (`noShortCycles_of_local`), and a case analysis shows that such
  a walk cannot use an edge between `G` and a copy of `H`. The girth of `H` is checked by `decide`.
-/

namespace FaithfulUnitDistance

open SimpleGraph Finset
open scoped InnerProductSpace

universe u

/-! ### Short cycles, locally -/

section Local

variable {W : Type*} (H : SimpleGraph W)

/-- `H` has no triangle. -/
def NoTriangles : Prop := ∀ a b c, H.Adj a b → H.Adj b c → ¬ H.Adj c a

/-- Every closed walk `a b c d a` of length four in `H` has `a = c` or `b = d`. -/
def NoSquares : Prop :=
  ∀ a b c d, H.Adj a b → H.Adj b c → H.Adj c d → H.Adj d a → a = c ∨ b = d

variable {H}

theorem noShortCycles_of_local (h3 : NoTriangles H) (h4 : NoSquares H) : NoShortCycles H := by
  intro v c hc
  refine ⟨fun hl => ?_, fun hl => ?_⟩
  · rcases c with _ | ⟨h1, _ | ⟨h2, _ | ⟨h3', _ | ⟨h4', c⟩⟩⟩⟩
    all_goals try (simp only [Walk.length_cons, Walk.length_nil] at hl; omega)
    exact h3 _ _ _ h1 h2 h3'
  · rcases c with _ | ⟨h1, _ | ⟨h2, _ | ⟨h3', _ | ⟨h4', _ | ⟨h5, c⟩⟩⟩⟩⟩
    all_goals try (simp only [Walk.length_cons, Walk.length_nil] at hl; omega)
    have hn := hc.support_nodup
    rcases h4 _ _ _ _ h1 h2 h3' h4' with rfl | rfl <;> simp at hn

theorem noTriangles_of_noShortCycles (h : NoShortCycles H) : NoTriangles H := by
  intro a b c hab hbc hca
  have hc : (Walk.cons hab (Walk.cons hbc (Walk.cons hca Walk.nil))).IsCycle := by
    rw [Walk.cons_isCycle_iff, Walk.isPath_def]
    simp [hab.ne, hbc.ne, hca.ne, hab.ne.symm, hca.ne.symm]
  exact (h a _ hc).1 rfl

theorem noSquares_of_noShortCycles (h : NoShortCycles H) : NoSquares H := by
  intro a b c d hab hbc hcd hda
  by_contra hne
  rw [not_or] at hne
  obtain ⟨hac, hbd⟩ := hne
  have hc : (Walk.cons hab (Walk.cons hbc (Walk.cons hcd (Walk.cons hda Walk.nil)))).IsCycle := by
    rw [Walk.cons_isCycle_iff, Walk.isPath_def]
    simp [hab.ne, hbc.ne, hcd.ne, hda.ne, hab.ne.symm, hda.ne.symm, hac, hbd, Ne.symm hac]
  exact (h a _ hc).2 rfl

/-- Graphs with an injective homomorphism into a graph without short cycles have none. -/
theorem NoShortCycles.of_hom {V : Type*} {G : SimpleGraph V} (f : G →g H)
    (hf : Function.Injective f) (h : NoShortCycles H) : NoShortCycles G := by
  intro v c hc
  simpa [Walk.length_map] using h (f v) (c.map f) (hc.map hf)

end Local

/-! ### Restriction to induced subgraphs -/

section Restriction

variable {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}

theorem rigidityMap_mk (p q : V → ℂ) {u v : V} (h : s(u, v) ∈ G.edgeSet) :
    rigidityMap G p q ⟨s(u, v), h⟩ = ⟪p u - p v, q u - q v⟫_ℝ := rfl

theorem rigidityMap_comp (f : G →g H) (p q : W → ℂ) (e : G.edgeSet) :
    rigidityMap G (p ∘ f) (q ∘ f) e = rigidityMap H p q (f.mapEdgeSet e) := by
  obtain ⟨e, he⟩ := e
  induction e using Sym2.ind with
  | _ u v => rfl

/-- The restriction of a faithful placement to an induced subgraph is faithful. -/
theorem IsFaithfulC.comp_embedding (φ : G ↪g H) {p : W → ℂ} (h : IsFaithfulC H p) :
    IsFaithfulC G (p ∘ φ) :=
  ⟨h.1.comp φ.injective, fun u v => (h.2 (φ u) (φ v)).trans φ.map_adj_iff⟩

/-- The restriction of a regular placement to an induced subgraph is regular: the forms of the
edges of the subgraph involve only its vertices. -/
theorem IsRegular.comp_embedding (φ : G ↪g H) {p : W → ℂ} (h : IsRegular H p) :
    IsRegular G (p ∘ φ) := by
  intro b
  have hinj : Function.Injective φ.toHom.mapEdgeSet :=
    Hom.mapEdgeSet.injective φ.toHom φ.injective
  obtain ⟨q, hq⟩ := h (Function.extend φ.toHom.mapEdgeSet b 0)
  refine ⟨q ∘ φ, funext fun e => ?_⟩
  have h1 := rigidityMap_comp φ.toHom p q e
  rw [hq, hinj.extend_apply] at h1
  exact h1

end Restriction

/-! ### Components -/

section Parts

variable {W : Type*} [Fintype W] (H : SimpleGraph W) {ι : Type*} [Countable ι] (f : W → ι)

/-- Faithful regular placements of the fibres of a map that is constant along edges, translated far
apart, give a faithful regular placement of the whole graph. -/
theorem exists_faithful_regular_of_parts (hf : ∀ u v, H.Adj u v → f u = f v)
    (hparts : ∀ i, ∃ p : {w | f w = i} → ℂ,
      IsFaithfulC (H.induce {w | f w = i}) p ∧ IsRegular (H.induce {w | f w = i}) p) :
    ∃ p : W → ℂ, IsFaithfulC H p ∧ IsRegular H p := by
  choose P hPf hPr using hparts
  have tr : ∀ (F : ∀ i, {w | f w = i} → ℂ) (w : W) (i : ι) (h : f w = i),
      F (f w) ⟨w, rfl⟩ = F i ⟨w, h⟩ := by
    intro F w i h
    subst h
    rfl
  obtain ⟨R, hR, hR0⟩ : ∃ R : ℝ, (∀ w, ‖P (f w) ⟨w, rfl⟩‖ ≤ R) ∧ 0 ≤ R :=
    ⟨∑ w, ‖P (f w) ⟨w, rfl⟩‖, fun w => Finset.single_le_sum
      (f := fun w => ‖P (f w) ⟨w, rfl⟩‖) (fun _ _ => norm_nonneg _) (Finset.mem_univ w),
      Finset.sum_nonneg fun _ _ => norm_nonneg _⟩
  obtain ⟨τ, hτ⟩ : ∃ τ : ι → ℂ, ∀ i j, i ≠ j → 2 * R + 2 ≤ ‖τ i - τ j‖ := by
    obtain ⟨idx, hidx⟩ := exists_injective_nat ι
    refine ⟨fun i => (((2 * R + 2) * (idx i : ℝ) : ℝ) : ℂ), fun i j hij => ?_⟩
    have hne : idx i ≠ idx j := fun h' => hij (hidx h')
    have h1 : (1 : ℝ) ≤ |(idx i : ℝ) - idx j| := by
      rcases Nat.lt_or_gt_of_ne hne with h' | h'
      · have h'' : idx i + 1 ≤ idx j := h'
        have : (idx i : ℝ) + 1 ≤ idx j := by exact_mod_cast h''
        rw [abs_sub_comm, abs_of_nonneg (by linarith)]
        linarith
      · have h'' : idx j + 1 ≤ idx i := h'
        have : (idx j : ℝ) + 1 ≤ idx i := by exact_mod_cast h''
        rw [abs_of_nonneg (by linarith)]
        linarith
    show 2 * R + 2 ≤ ‖(((2 * R + 2) * (idx i : ℝ) : ℝ) : ℂ) - (((2 * R + 2) * (idx j : ℝ) : ℝ) : ℂ)‖
    rw [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs, ← mul_sub, abs_mul,
      abs_of_pos (by linarith : (0 : ℝ) < 2 * R + 2)]
    have := mul_le_mul_of_nonneg_left h1 (by linarith : (0 : ℝ) ≤ 2 * R + 2)
    linarith
  let p : W → ℂ := fun w => P (f w) ⟨w, rfl⟩ + τ (f w)
  have hsame : ∀ u v (h : f v = f u), p u - p v = P (f u) ⟨u, rfl⟩ - P (f u) ⟨v, h⟩ := by
    intro u v h
    show (P (f u) ⟨u, rfl⟩ + τ (f u)) - (P (f v) ⟨v, rfl⟩ + τ (f v)) = _
    rw [tr P v (f u) h, h]
    ring
  have hdiff : ∀ u v, f u ≠ f v → 2 ≤ ‖p u - p v‖ := by
    intro u v h
    have key : p u - p v =
        (τ (f u) - τ (f v)) + (P (f u) ⟨u, rfl⟩ - P (f v) ⟨v, rfl⟩) := by
      show (P (f u) ⟨u, rfl⟩ + τ (f u)) - (P (f v) ⟨v, rfl⟩ + τ (f v)) = _
      ring
    have h1 := hτ _ _ h
    have h2 : ‖P (f u) ⟨u, rfl⟩ - P (f v) ⟨v, rfl⟩‖ ≤ 2 * R := by
      calc _ ≤ ‖P (f u) ⟨u, rfl⟩‖ + ‖P (f v) ⟨v, rfl⟩‖ := norm_sub_le _ _
        _ ≤ R + R := add_le_add (hR u) (hR v)
        _ = 2 * R := by ring
    have h3 : ‖τ (f u) - τ (f v)‖ ≤ ‖p u - p v‖ + ‖P (f u) ⟨u, rfl⟩ - P (f v) ⟨v, rfl⟩‖ := by
      have := norm_sub_le (p u - p v) (P (f u) ⟨u, rfl⟩ - P (f v) ⟨v, rfl⟩)
      rw [key, add_sub_cancel_right, ← key] at this
      exact this
    linarith
  refine ⟨p, ⟨fun u v huv => ?_, fun u v => ?_⟩, fun b => ?_⟩
  · -- injectivity
    by_cases h : f v = f u
    · have h0 := hsame u v h
      rw [huv, sub_self] at h0
      have := (hPf (f u)).1 (sub_eq_zero.mp h0.symm)
      exact congrArg Subtype.val this
    · have := hdiff u v (Ne.symm h)
      rw [huv, sub_self, norm_zero] at this
      norm_num at this
  · -- faithfulness
    by_cases h : f v = f u
    · rw [hsame u v h, (hPf (f u)).2]
      exact Iff.rfl
    · have h2 := hdiff u v (Ne.symm h)
      constructor
      · intro h1
        rw [h1] at h2
        norm_num at h2
      · intro hadj
        exact absurd (hf u v hadj).symm h
  · -- regularity
    choose Q hQ using fun i =>
      hPr i (fun e => b ((Embedding.induce {w | f w = i}).toHom.mapEdgeSet e))
    refine ⟨fun w => Q (f w) ⟨w, rfl⟩, funext fun e => ?_⟩
    obtain ⟨e, he⟩ := e
    induction e using Sym2.ind with
    | _ u v =>
      have hadj : H.Adj u v := he
      have h : f v = f u := (hf u v hadj).symm
      have hq : Q (f v) ⟨v, rfl⟩ = Q (f u) ⟨v, h⟩ := tr Q v (f u) h
      have key := congrFun (hQ (f u))
        ⟨s(⟨u, rfl⟩, ⟨v, h⟩), (SimpleGraph.mem_edgeSet _).2 hadj⟩
      rw [rigidityMap_mk] at key
      rw [rigidityMap_mk]
      rw [hsame u v h, hq, key]
      rfl

end Parts

/-- The hypothesis of Lemma 2.1: every connected cubic graph of girth at least five (on a type in
the universe `u`) has a faithful regular placement. -/
def CubicHypothesis : Prop :=
  ∀ (W : Type u) [Fintype W] [DecidableEq W] (H : SimpleGraph W) [DecidableRel H.Adj],
    IsCubicGirthFive H → ∃ p : W → ℂ, IsFaithfulC H p ∧ IsRegular H p

/-- In an induced subgraph on a set closed under adjacency, degrees are those of the graph. -/
theorem degree_induce_of_closed {W : Type*} (H : SimpleGraph W) (s : Set W)
    (hs : ∀ u v, H.Adj u v → u ∈ s → v ∈ s) (x : s)
    [Fintype ((H.induce s).neighborSet x)] [Fintype (H.neighborSet x)] :
    (H.induce s).degree x = H.degree x := by
  rw [← card_neighborSet_eq_degree, ← card_neighborSet_eq_degree]
  exact Fintype.card_congr
    { toFun := fun y => ⟨y.1.1, y.2⟩
      invFun := fun y => ⟨⟨y.1, hs _ _ y.2 x.2⟩, y.2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }

/-- The component step: under the hypothesis of Lemma 2.1, every cubic graph without short cycles
has a faithful regular placement. -/
theorem exists_faithful_regular_of_cubic (hyp : CubicHypothesis.{u}) {W : Type u} [Fintype W]
    [DecidableEq W] (H : SimpleGraph W) [DecidableRel H.Adj] (h3 : ∀ v, H.degree v = 3)
    (hc : NoShortCycles H) : ∃ p : W → ℂ, IsFaithfulC H p ∧ IsRegular H p := by
  classical
  refine exists_faithful_regular_of_parts H H.connectedComponentMk
    (fun u v h => ConnectedComponent.connectedComponentMk_eq_of_adj h) fun c => hyp _ _ ?_
  have hs : ∀ u v, H.Adj u v → u ∈ {w | H.connectedComponentMk w = c} →
      v ∈ {w | H.connectedComponentMk w = c} := by
    intro u v h hu
    exact (ConnectedComponent.connectedComponentMk_eq_of_adj h).symm.trans hu
  exact
    { connected := c.connected_toSimpleGraph
      cubic := fun x => (degree_induce_of_closed H _ hs x).trans (h3 x)
      noShortCycles := NoShortCycles.of_hom (Embedding.induce _).toHom Subtype.val_injective hc }

/-! ### The graph `H`: the Petersen graph with one edge subdivided -/

/-- The edges of `H`: the Petersen graph, with outer cycle `0 1 2 3 4`, inner pentagram
`5 7 9 6 8` and spokes `i (i + 5)`, in which the edge `0 1` is subdivided by the vertex `10`. -/
def gadgetEdges : List (ℕ × ℕ) :=
  [(1, 2), (2, 3), (3, 4), (4, 0), (5, 7), (7, 9), (9, 6), (6, 8), (8, 5),
    (0, 5), (1, 6), (2, 7), (3, 8), (4, 9), (0, 10), (10, 1)]

/-- The graph `H` of Lemma 2.1: the Petersen graph with one edge subdivided by a new vertex
`w = 10`. -/
def gadget : SimpleGraph (Fin 11) := SimpleGraph.fromRel fun a b => (a.val, b.val) ∈ gadgetEdges

instance : DecidableRel gadget.Adj := fun a b =>
  inferInstanceAs
    (Decidable (a ≠ b ∧ ((a.val, b.val) ∈ gadgetEdges ∨ (b.val, a.val) ∈ gadgetEdges)))

theorem gadget_degree (x : Fin 11) : gadget.degree x = if x = 10 then 2 else 3 := by
  rw [← card_neighborFinset_eq_degree, neighborFinset_eq_filter]
  revert x
  decide

theorem gadget_noTriangles : NoTriangles gadget := by
  unfold NoTriangles
  decide

theorem gadget_noSquares : NoSquares gadget := by
  unfold NoSquares
  decide

/-! ### The graph `G'` -/

section Ext

variable {V : Type u} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]

/-- The copies of `H` to be attached: `3 - deg v` copies at the vertex `v`. -/
abbrev Slot := Σ v : V, Fin (3 - G.degree v)

/-- The vertices of `G'`: those of `G` and those of the copies of `H`. -/
abbrev ExtVertex := V ⊕ (Slot G × Fin 11)

/-- The adjacency of `G'`. -/
def extAdj : ExtVertex G → ExtVertex G → Prop
  | .inl u, .inl v => G.Adj u v
  | .inr x, .inr y => x.1 = y.1 ∧ gadget.Adj x.2 y.2
  | .inl u, .inr y => y.1.1 = u ∧ y.2 = 10
  | .inr x, .inl v => x.1.1 = v ∧ x.2 = 10

/-- The graph `G'`: `G` with `3 - deg v` copies of `H` attached at every vertex `v`, the vertex
`v` being joined to the vertex `w = 10` of each copy. -/
def extGraph : SimpleGraph (ExtVertex G) where
  Adj := extAdj G
  symm := ⟨fun a b h => by
    rcases a with u | ⟨s, x⟩ <;> rcases b with v | ⟨t, y⟩ <;> simp only [extAdj] at h ⊢
    · exact h.symm
    · exact h
    · exact h
    · exact ⟨h.1.symm, h.2.symm⟩⟩
  loopless := ⟨fun a h => by
    rcases a with u | ⟨s, x⟩
    · exact G.irrefl h
    · exact gadget.irrefl h.2⟩

variable {G}

@[simp] theorem extGraph_adj_inl_inl {u v : V} :
    (extGraph G).Adj (.inl u) (.inl v) ↔ G.Adj u v := Iff.rfl

@[simp] theorem extGraph_adj_inr_inr {s t : Slot G} {x y : Fin 11} :
    (extGraph G).Adj (.inr (s, x)) (.inr (t, y)) ↔ s = t ∧ gadget.Adj x y := Iff.rfl

@[simp] theorem extGraph_adj_inl_inr {u : V} {t : Slot G} {y : Fin 11} :
    (extGraph G).Adj (.inl u) (.inr (t, y)) ↔ t.1 = u ∧ y = 10 := Iff.rfl

@[simp] theorem extGraph_adj_inr_inl {s : Slot G} {x : Fin 11} {v : V} :
    (extGraph G).Adj (.inr (s, x)) (.inl v) ↔ s.1 = v ∧ x = 10 := Iff.rfl

variable (G) in
/-- `G` is an induced subgraph of `G'`. -/
def extEmbedding : G ↪g extGraph G where
  toFun := Sum.inl
  inj' := Sum.inl_injective
  map_rel_iff' := Iff.rfl

theorem extGraph_noTriangles (hG : NoTriangles G) : NoTriangles (extGraph G) := by
  rintro (u | ⟨s, x⟩) (v | ⟨t, y⟩) (w | ⟨r, z⟩) hab hbc hca <;>
    simp only [extGraph_adj_inl_inl, extGraph_adj_inr_inr, extGraph_adj_inl_inr,
      extGraph_adj_inr_inl] at hab hbc hca
  · exact hG _ _ _ hab hbc hca
  all_goals first
    | exact gadget_noTriangles _ _ _ hab.2 hbc.2 hca.2
    | simp_all

theorem extGraph_noSquares (hG : NoSquares G) : NoSquares (extGraph G) := by
  rintro (u | ⟨s, x⟩) (v | ⟨t, y⟩) (w | ⟨r, z⟩) (o | ⟨q, k⟩) hab hbc hcd hda <;>
    simp only [extGraph_adj_inl_inl, extGraph_adj_inr_inr, extGraph_adj_inl_inr,
      extGraph_adj_inr_inl] at hab hbc hcd hda
  · simpa using hG _ _ _ _ hab hbc hcd hda
  all_goals first
    | (obtain ⟨rfl, h1⟩ := hab
       obtain ⟨rfl, h2⟩ := hbc
       obtain ⟨rfl, h3⟩ := hcd
       simpa using gadget_noSquares _ _ _ _ h1 h2 h3 hda.2)
    | simp_all

/-- `G'` has no cycle of length `3` or `4`. -/
theorem extGraph_noShortCycles (h : NoShortCycles G) : NoShortCycles (extGraph G) :=
  noShortCycles_of_local (extGraph_noTriangles (noTriangles_of_noShortCycles h))
    (extGraph_noSquares (noSquares_of_noShortCycles h))

variable [DecidableEq V]

instance : DecidableRel (extGraph G).Adj := fun a b =>
  match a, b with
  | .inl u, .inl v => inferInstanceAs (Decidable (G.Adj u v))
  | .inr x, .inr y => inferInstanceAs (Decidable (x.1 = y.1 ∧ gadget.Adj x.2 y.2))
  | .inl u, .inr y => inferInstanceAs (Decidable (y.1.1 = u ∧ y.2 = 10))
  | .inr x, .inl v => inferInstanceAs (Decidable (x.1.1 = v ∧ x.2 = 10))

theorem extGraph_degree_inl (hdeg : ∀ v, G.degree v ≤ 3) (v : V) :
    (extGraph G).degree (.inl v) = 3 := by
  have hinj : Function.Injective
      (fun i : Fin (3 - G.degree v) => (.inr (⟨v, i⟩, 10) : ExtVertex G)) := by
    intro i j h
    simpa using h
  have hnf : (extGraph G).neighborFinset (.inl v) =
      (G.neighborFinset v).map Function.Embedding.inl ∪ (univ.map ⟨_, hinj⟩) := by
    ext y
    rcases y with u | ⟨s, x⟩
    · simp
    · simp only [mem_neighborFinset, extGraph_adj_inl_inr, mem_union, mem_map,
        Function.Embedding.inl_apply, Function.Embedding.coeFn_mk, mem_univ, true_and,
        reduceCtorEq, and_false, exists_false, false_or]
      constructor
      · rintro ⟨rfl, rfl⟩
        exact ⟨s.2, rfl⟩
      · rintro ⟨i, h⟩
        simp only [Sum.inr.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl⟩ := h
        exact ⟨rfl, rfl⟩
  have hdisj : Disjoint ((G.neighborFinset v).map Function.Embedding.inl)
      (univ.map ⟨_, hinj⟩) := by
    rw [Finset.disjoint_left]
    intro y hy1 hy2
    simp only [mem_map, Function.Embedding.inl_apply, Function.Embedding.coeFn_mk,
      mem_univ, true_and] at hy1 hy2
    obtain ⟨a, -, rfl⟩ := hy1
    obtain ⟨i, h⟩ := hy2
    simp at h
  rw [← card_neighborFinset_eq_degree, hnf, card_union_of_disjoint hdisj, card_map, card_map,
    card_univ, Fintype.card_fin, card_neighborFinset_eq_degree]
  have := hdeg v
  omega

theorem extGraph_degree_inr (s : Slot G) (x : Fin 11) :
    (extGraph G).degree (.inr (s, x)) = 3 := by
  have hinj : Function.Injective (fun y : Fin 11 => (.inr (s, y) : ExtVertex G)) := by
    intro i j h
    simpa using h
  have hmap : ((gadget.neighborFinset x).map ⟨_, hinj⟩).card = gadget.degree x := by
    rw [card_map, card_neighborFinset_eq_degree]
  by_cases hx : x = 10
  · subst hx
    have hnf : (extGraph G).neighborFinset (.inr (s, 10)) =
        insert (.inl s.1) ((gadget.neighborFinset 10).map ⟨_, hinj⟩) := by
      ext y
      rcases y with u | ⟨t, y⟩
      · simp only [mem_neighborFinset, extGraph_adj_inr_inl, mem_insert, Sum.inl.injEq, mem_map,
          Function.Embedding.coeFn_mk, reduceCtorEq, and_false, exists_false, or_false, and_true]
        exact eq_comm
      · simp only [mem_neighborFinset, extGraph_adj_inr_inr, mem_insert, reduceCtorEq, mem_map,
          Function.Embedding.coeFn_mk, Sum.inr.injEq, Prod.mk.injEq, false_or]
        constructor
        · rintro ⟨rfl, h⟩
          exact ⟨y, h, rfl, rfl⟩
        · rintro ⟨a, h, rfl, rfl⟩
          exact ⟨rfl, h⟩
    have hnot : (.inl s.1 : ExtVertex G) ∉ (gadget.neighborFinset 10).map ⟨_, hinj⟩ := by
      simp
    rw [← card_neighborFinset_eq_degree, hnf, card_insert_of_notMem hnot, hmap, gadget_degree]
    decide
  · have hnf : (extGraph G).neighborFinset (.inr (s, x)) =
        (gadget.neighborFinset x).map ⟨_, hinj⟩ := by
      ext y
      rcases y with u | ⟨t, y⟩
      · simp [hx]
      · simp only [mem_neighborFinset, extGraph_adj_inr_inr, mem_map,
          Function.Embedding.coeFn_mk, Sum.inr.injEq, Prod.mk.injEq]
        constructor
        · rintro ⟨rfl, h⟩
          exact ⟨y, h, rfl, rfl⟩
        · rintro ⟨a, h, rfl, rfl⟩
          exact ⟨rfl, h⟩
    rw [← card_neighborFinset_eq_degree, hnf, hmap, gadget_degree]
    simp [hx]

/-- `G'` is cubic. -/
theorem extGraph_degree (hdeg : ∀ v, G.degree v ≤ 3) (x : ExtVertex G) :
    (extGraph G).degree x = 3 := by
  rcases x with v | ⟨s, x⟩
  · exact extGraph_degree_inl hdeg v
  · exact extGraph_degree_inr s x

end Ext

/-- **Lemma 2.1** (reduction to connected cubic graphs). If every connected cubic graph of girth at
least five has a faithful regular placement, then so has every finite graph of maximum degree at
most `3` with no cycle of length `3` or `4`. -/
theorem reduction (hyp : CubicHypothesis.{u}) {V : Type u} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (hdeg : ∀ v, G.degree v ≤ 3)
    (hcyc : NoShortCycles G) : ∃ p : V → ℂ, IsFaithfulC G p ∧ IsRegular G p := by
  obtain ⟨p, hf, hr⟩ := exists_faithful_regular_of_cubic hyp (extGraph G) (extGraph_degree hdeg)
    (extGraph_noShortCycles hcyc)
  exact ⟨p ∘ extEmbedding G, hf.comp_embedding _, hr.comp_embedding _⟩

end FaithfulUnitDistance
