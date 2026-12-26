module

public import FaithfulUnitDistance.Packets.Common

@[expose] public section

/-!
# Minimality of the anchor set (Lemma 4.1 of the paper)

**Lemma 4.1.** Let `A` be a minimum set and `A'` an independent set with `|A'| < |A|` such that
every vertex outside `A'` has a neighbour in `A'`. Then `G - A'` contains a cycle, and every cycle
of `G - A'` contains a vertex of `A \ A'`.

Besides the lemma itself (`IsMinimumSet.not_isAcyclic_of_dominating` and
`IsMinimumSet.exists_mem_cycle_of_dominating`), this file contains the facts used in the proof and
again in the exchanges of Theorem 4.2 and Lemma 4.3:

* `degree_forestGraph_le_two`: if every vertex outside `A'` has a neighbour in `A'`, then `G - A'`
  has maximum degree at most two (the graph is cubic);
* `isAnchorSet_of_dominating`: an independent dominating set with `G - A'` acyclic is an anchor
  set;
* `exists_mem_support_mem_of_isCycle`: a cycle of `G - A'` meets `A` (as `G - A` is a forest);
* `isAcyclic_forestGraph_of`: `G - A'` is acyclic if every vertex of `A \ A'` has at most one
  neighbour in `G - A'`.
-/

set_option linter.unusedSectionVars false

namespace FaithfulUnitDistance

open SimpleGraph Finset

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
  {A : Finset V}

/-- A vertex of `A'` is isolated in `G - A'`. -/
theorem forestGraph_degree_eq_zero {A' : Finset V} {v : V} (hv : v ∈ A') :
    (forestGraph G A').degree v = 0 := by
  rw [← card_neighborFinset_eq_degree, card_eq_zero, eq_empty_iff_forall_notMem]
  intro w hw
  rw [mem_neighborFinset] at hw
  exact hw.2.1 hv

/-- If every vertex outside `A'` has a neighbour in `A'`, then `G - A'` has maximum degree at
most two. -/
theorem degree_forestGraph_le_two (hG : IsCubicGirthFive G) {A' : Finset V}
    (hdom : ∀ v ∉ A', ∃ w ∈ A', G.Adj v w) (v : V) : (forestGraph G A').degree v ≤ 2 := by
  by_cases hv : v ∈ A'
  · rw [forestGraph_degree_eq_zero hv]; omega
  · obtain ⟨w, hw, hvw⟩ := hdom v hv
    have h := card_N_add_degree (A := A') hG hv
    have : 1 ≤ (N G A' v).card := card_pos.mpr ⟨w, mem_N.mpr ⟨hvw, hw⟩⟩
    omega

/-- An independent set dominating all other vertices, whose complement induces an acyclic graph,
is an anchor set. -/
theorem isAnchorSet_of_dominating (hG : IsCubicGirthFive G) {A' : Finset V}
    (hind : ∀ u ∈ A', ∀ v ∈ A', ¬ G.Adj u v) (hdom : ∀ v ∉ A', ∃ w ∈ A', G.Adj v w)
    (hacyc : (forestGraph G A').IsAcyclic) : IsAnchorSet G A' :=
  ⟨hind, hacyc, degree_forestGraph_le_two hG hdom⟩

/-- A vertex of a cycle of `G - A'` is not in `A'`. -/
theorem not_mem_of_mem_support_isCycle {A' : Finset V} {u v : V}
    {c : (forestGraph G A').Walk u u} (hc : c.IsCycle) (hv : v ∈ c.support) : v ∉ A' := by
  obtain ⟨w₁, -, -, h, -⟩ := exists_two_adj_of_isCycle hc hv
  exact h.2.1

/-- Since `G - A` is a forest, every cycle of `G - A'` contains a vertex of `A`. -/
theorem exists_mem_support_mem_of_isCycle (hacyc : (forestGraph G A).IsAcyclic) {A' : Finset V}
    {u : V} {c : (forestGraph G A').Walk u u} (hc : c.IsCycle) : ∃ w ∈ c.support, w ∈ A := by
  by_contra h
  push Not at h
  have hsub : ∀ e ∈ c.edges, e ∈ (forestGraph G A).edgeSet := by
    intro e he
    induction e using Sym2.ind with
    | _ x y =>
      have hxy := c.adj_of_mem_edges he
      exact ⟨hxy.1, h x (c.fst_mem_support_of_mem_edges he), h y (c.snd_mem_support_of_mem_edges he)⟩
  exact hacyc _ (hc.transfer hsub)

/-- `G - A'` is acyclic if `G - A` is and every vertex of `A \ A'` has at most one neighbour in
`G - A'`. -/
theorem isAcyclic_forestGraph_of (hacyc : (forestGraph G A).IsAcyclic) {A' : Finset V}
    (h : ∀ v ∈ A, v ∉ A' → ∀ w₁ w₂, (forestGraph G A').Adj v w₁ → (forestGraph G A').Adj v w₂ →
      w₁ = w₂) : (forestGraph G A').IsAcyclic := by
  intro u c hc
  obtain ⟨w, hw, hwA⟩ := exists_mem_support_mem_of_isCycle hacyc hc
  obtain ⟨w₁, w₂, hne, h₁, h₂, -, -⟩ := exists_two_adj_of_isCycle hc hw
  exact hne (h w hwA h₁.2.1 w₁ w₂ h₁ h₂)

/-- **Lemma 4.1**, first part: `G - A'` contains a cycle. -/
theorem IsMinimumSet.not_isAcyclic_of_dominating (hG : IsCubicGirthFive G)
    (hA : IsMinimumSet G A) {A' : Finset V} (hind : ∀ u ∈ A', ∀ v ∈ A', ¬ G.Adj u v)
    (hcard : A'.card < A.card) (hdom : ∀ v ∉ A', ∃ w ∈ A', G.Adj v w) :
    ¬ (forestGraph G A').IsAcyclic := fun hacyc =>
  absurd (hA.2 A' (isAnchorSet_of_dominating hG hind hdom hacyc)) (not_le.mpr hcard)

/-- **Lemma 4.1**, second part: every cycle of `G - A'` contains a vertex of `A \ A'`. -/
theorem IsMinimumSet.exists_mem_cycle_of_dominating (hA : IsMinimumSet G A) {A' : Finset V}
    {u : V} {c : (forestGraph G A').Walk u u} (hc : c.IsCycle) :
    ∃ w ∈ c.support, w ∈ A ∧ w ∉ A' := by
  obtain ⟨w, hw, hwA⟩ := exists_mem_support_mem_of_isCycle hA.1.2.1 hc
  exact ⟨w, hw, hwA, not_mem_of_mem_support_isCycle hc hw⟩

/-- **Lemma 4.1.** Let `A'` be an independent set of `G` with `|A'| < |A|` such that every vertex
outside `A'` has a neighbour in `A'`. Then `G - A'` contains a cycle, and every cycle of `G - A'`
contains a vertex of `A \ A'`. -/
theorem IsMinimumSet.exchange_cycle (hG : IsCubicGirthFive G) (hA : IsMinimumSet G A)
    {A' : Finset V} (hind : ∀ u ∈ A', ∀ v ∈ A', ¬ G.Adj u v) (hcard : A'.card < A.card)
    (hdom : ∀ v ∉ A', ∃ w ∈ A', G.Adj v w) :
    (∃ u, ∃ c : (forestGraph G A').Walk u u, c.IsCycle) ∧
      ∀ u (c : (forestGraph G A').Walk u u), c.IsCycle → ∃ w ∈ c.support, w ∈ A ∧ w ∉ A' := by
  refine ⟨?_, fun u c hc => hA.exists_mem_cycle_of_dominating hc⟩
  by_contra h
  push Not at h
  exact hA.not_isAcyclic_of_dominating hG hind hcard hdom fun u c hc => h u c hc

end FaithfulUnitDistance
