module

public import FaithfulUnitDistance.Packets.Defs
public import FaithfulUnitDistance.Graphs.Named

@[expose] public section

/-!
# Auxiliary facts for Section 4 of the paper

Small general facts used in the proofs of Lemma 4.1, Theorem 4.2, Lemma 4.3 and
Proposition 4.4:

* three distinct neighbours of a vertex of a cubic graph are all its neighbours;
* a corner of a packet is adjacent only to the sites of the packet
  (`IsPacket.exists_corner_of_adj`), as stated at the beginning of Section 4;
* every vertex of a cycle has two distinct neighbours on the cycle;
* an injective homomorphism from a cubic graph into a connected cubic graph is an isomorphism
  (used to identify the closed cases of Theorem 4.2 with the Petersen and the Heawood graph).
-/

set_option linter.unusedSectionVars false

namespace FaithfulUnitDistance

open SimpleGraph Finset

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]

/-- Three distinct neighbours of a vertex of a cubic graph are all its neighbours. -/
theorem IsCubicGirthFive.adj_eq_of_three (hG : IsCubicGirthFive G) {v a b c w : V}
    (ha : G.Adj v a) (hb : G.Adj v b) (hc : G.Adj v c) (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (hw : G.Adj v w) : w = a ∨ w = b ∨ w = c := by
  have hsub : ({a, b, c} : Finset V) ⊆ G.neighborFinset v := by
    intro x hx
    simp only [mem_insert, mem_singleton] at hx
    rcases hx with rfl | rfl | rfl <;> simpa
  have h3 : ({a, b, c} : Finset V).card = 3 := card_eq_three.mpr ⟨a, b, c, hab, hac, hbc, rfl⟩
  have hcard : (G.neighborFinset v).card ≤ ({a, b, c} : Finset V).card := by
    rw [card_neighborFinset_eq_degree, hG.cubic, h3]
  have heq := eq_of_subset_of_card_le hsub hcard
  have hw' : w ∈ G.neighborFinset v := by simpa using hw
  rw [← heq] at hw'
  simpa using hw'

/-- If `{u, a} = {u, b}` and `a ≠ u`, then `a = b`. -/
theorem pair_eq_pair_left {u a b : V} (h : ({u, a} : Finset V) = {u, b}) (ha : a ≠ u) : a = b := by
  have : a ∈ ({u, b} : Finset V) := h ▸ by simp
  simp only [mem_insert, mem_singleton] at this
  rcases this with h' | h'
  · exact absurd h' ha
  · exact h'

/-- An element of a two-element set containing two distinct given elements is one of them. -/
theorem eq_or_eq_of_card_two {s : Finset V} (hs : s.card = 2) {a b u : V} (ha : a ∈ s)
    (hb : b ∈ s) (hab : a ≠ b) (hu : u ∈ s) : u = a ∨ u = b := by
  have hsub : ({a, b} : Finset V) ⊆ s := by
    intro x hx
    simp only [mem_insert, mem_singleton] at hx
    rcases hx with rfl | rfl <;> assumption
  have heq := eq_of_subset_of_card_le hsub (by rw [hs, card_pair hab])
  rw [← heq] at hu
  simpa using hu

/-- An element of a one-element set containing a given element is that element. -/
theorem eq_of_card_one {s : Finset V} (hs : s.card = 1) {a u : V} (ha : a ∈ s) (hu : u ∈ s) :
    u = a := by
  obtain ⟨x, rfl⟩ := card_eq_one.mp hs
  simp only [mem_singleton] at ha hu
  rw [ha, hu]

/-- Membership in `N`. -/
theorem mem_N {A : Finset V} {t x : V} : x ∈ N G A t ↔ G.Adj t x ∧ x ∈ A := by
  simp [N]

/-- **Corners are adjacent only to sites.** A corner `u` of a packet is adjacent only to the sites
of the packet: every neighbour of `u` is a common neighbour of `u` and another corner. -/
theorem IsPacket.exists_corner_of_adj (hG : IsCubicGirthFive G) {B Q : Finset V}
    (hQ : IsPacket G B Q) {u w : V} (hu : u ∈ Q) (hw : G.Adj u w) :
    ∃ k ∈ Q, k ≠ u ∧ G.Adj k w := by
  have h3 : (Q.erase u).card = 3 := by rw [card_erase_of_mem hu, hQ.card]
  obtain ⟨k₁, k₂, k₃, h12, h13, h23, hE⟩ := card_eq_three.mp h3
  have hk : ∀ k, k ∈ ({k₁, k₂, k₃} : Finset V) → k ∈ Q ∧ k ≠ u := by
    intro k hk
    rw [← hE] at hk
    exact ⟨mem_of_mem_erase hk, ne_of_mem_erase hk⟩
  obtain ⟨hk₁Q, hk₁u⟩ := hk k₁ (by simp)
  obtain ⟨hk₂Q, hk₂u⟩ := hk k₂ (by simp)
  obtain ⟨hk₃Q, hk₃u⟩ := hk k₃ (by simp)
  obtain ⟨t₁, hut₁, hkt₁⟩ := hQ.site u hu k₁ hk₁Q hk₁u.symm
  obtain ⟨t₂, hut₂, hkt₂⟩ := hQ.site u hu k₂ hk₂Q hk₂u.symm
  obtain ⟨t₃, hut₃, hkt₃⟩ := hQ.site u hu k₃ hk₃Q hk₃u.symm
  have hne : ∀ {k k' t t'}, k ∈ Q → k' ∈ Q → k ≠ u → k' ≠ u → k ≠ k' → G.Adj u t → G.Adj k t →
      G.Adj u t' → G.Adj k' t' → t ≠ t' := by
    intro k k' t t' hkQ hk'Q hku hk'u hkk' hut hkt hut' hkt' htt'
    subst htt'
    exact hkk' (pair_eq_pair_left
      (hQ.distinct u hu k hkQ u hu k' hk'Q t hku.symm hk'u.symm hut hkt hut' hkt') hku)
  rcases hG.adj_eq_of_three hut₁ hut₂ hut₃ (hne hk₁Q hk₂Q hk₁u hk₂u h12 hut₁ hkt₁ hut₂ hkt₂)
      (hne hk₁Q hk₃Q hk₁u hk₃u h13 hut₁ hkt₁ hut₃ hkt₃)
      (hne hk₂Q hk₃Q hk₂u hk₃u h23 hut₂ hkt₂ hut₃ hkt₃) hw with rfl | rfl | rfl
  · exact ⟨k₁, hk₁Q, hk₁u, hkt₁⟩
  · exact ⟨k₂, hk₂Q, hk₂u, hkt₂⟩
  · exact ⟨k₃, hk₃Q, hk₃u, hkt₃⟩

/-- Two sites of a packet that are common neighbours of different pairs are different. -/
theorem IsPacket.site_ne {B Q : Finset V} (hQ : IsPacket G B Q) {a b c d t t' : V} (ha : a ∈ Q)
    (hb : b ∈ Q) (hc : c ∈ Q) (hd : d ∈ Q) (hab : a ≠ b) (hcd : c ≠ d)
    (hpair : ({a, b} : Finset V) ≠ {c, d}) (hat : G.Adj a t) (hbt : G.Adj b t) (hct : G.Adj c t')
    (hdt : G.Adj d t') : t ≠ t' := by
  rintro rfl
  exact hpair (hQ.distinct a ha b hb c hc d hd t hab hcd hat hbt hct hdt)

/-- A cycle passes through each of its vertices along two distinct edges. -/
theorem exists_two_adj_of_isCycle {H : SimpleGraph V} {u v : V} {c : H.Walk u u}
    (hc : c.IsCycle) (hv : v ∈ c.support) :
    ∃ w₁ w₂, w₁ ≠ w₂ ∧ H.Adj v w₁ ∧ H.Adj v w₂ ∧ w₁ ∈ c.support ∧ w₂ ∈ c.support := by
  obtain ⟨w₁, w₂, hne, hset⟩ := Set.ncard_eq_two.mp (hc.ncard_neighborSet_toSubgraph_eq_two hv)
  have h₁ : w₁ ∈ c.toSubgraph.neighborSet v := by rw [hset]; simp
  have h₂ : w₂ ∈ c.toSubgraph.neighborSet v := by rw [hset]; simp
  rw [Subgraph.mem_neighborSet] at h₁ h₂
  exact ⟨w₁, w₂, hne, h₁.adj_sub, h₂.adj_sub, (c.mem_verts_toSubgraph).mp h₁.snd_mem,
    (c.mem_verts_toSubgraph).mp h₂.snd_mem⟩

/-- Adjacent vertices of `G - A` lie in the same component. -/
theorem comp_eq_of_adj {A : Finset V} {u v : V} (h : (forestGraph G A).Adj u v) :
    comp G A u = comp G A v :=
  ConnectedComponent.eq.mpr h.reachable

/-- A set of vertices closed under adjacency and containing a vertex of a connected graph is
everything. -/
theorem mem_of_closed {S : Set V} (hS : ∀ u v, u ∈ S → G.Adj u v → v ∈ S) :
    ∀ {u v : V} (_ : G.Walk u v), u ∈ S → v ∈ S := by
  intro u v p
  induction p with
  | nil => exact id
  | cons h _ ih => exact fun hu => ih (hS _ _ hu h)

/-- **An injective homomorphism from a cubic graph into a connected cubic graph is an
isomorphism.** -/
theorem nonempty_iso_of_injective_hom {W : Type*} [Fintype W] [DecidableEq W]
    {H : SimpleGraph W} [DecidableRel H.Adj] (hH : ∀ w, H.degree w = 3) (w₀ : W)
    (hG : IsCubicGirthFive G) (f : W → V) (hf : Function.Injective f)
    (hadj : ∀ u v, H.Adj u v → G.Adj (f u) (f v)) : Nonempty (G ≃g H) := by
  have himage : ∀ w, (H.neighborFinset w).image f = G.neighborFinset (f w) := by
    intro w
    apply eq_of_subset_of_card_le
    · intro x hx
      obtain ⟨y, hy, rfl⟩ := mem_image.mp hx
      rw [mem_neighborFinset] at hy ⊢
      exact hadj _ _ hy
    · rw [card_image_of_injective _ hf, card_neighborFinset_eq_degree,
        card_neighborFinset_eq_degree, hH, hG.cubic]
  have hclosed : ∀ u v, u ∈ Set.range f → G.Adj u v → v ∈ Set.range f := by
    rintro _ v ⟨w, rfl⟩ huv
    have : v ∈ G.neighborFinset (f w) := by simpa using huv
    rw [← himage] at this
    obtain ⟨y, -, rfl⟩ := mem_image.mp this
    exact ⟨y, rfl⟩
  have hsurj : Function.Surjective f := by
    intro v
    obtain ⟨p⟩ := hG.connected.preconnected (f w₀) v
    exact mem_of_closed hclosed p ⟨w₀, rfl⟩
  let e : W ≃ V := Equiv.ofBijective f ⟨hf, hsurj⟩
  have iso : H ≃g G :=
    { toEquiv := e
      map_rel_iff' := by
        intro u v
        change G.Adj (f u) (f v) ↔ H.Adj u v
        refine ⟨fun h => ?_, hadj u v⟩
        have : f v ∈ G.neighborFinset (f u) := by simpa using h
        rw [← himage] at this
        obtain ⟨y, hy, hyv⟩ := mem_image.mp this
        rw [hf hyv] at hy
        simpa using hy }
  exact ⟨iso.symm⟩

end FaithfulUnitDistance
