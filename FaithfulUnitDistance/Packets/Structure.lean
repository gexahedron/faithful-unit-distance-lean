module

public import FaithfulUnitDistance.Packets.Third

@[expose] public section

/-!
# The structure around isolate packets (Proposition 4.4 of the paper)

Let `A` be a minimum set. A third anchor (`IsThirdAnchorOf`) of type (P) is a *pendant anchor*
(`IsPendantAnchor`), one of type (L) is a *marker* (`IsMarker`); the component of `G - A`
containing the two terminals adjacent to a marker `r` is its *loop path* `Γ_r`
(`IsLoopPathOf G A r P`). `A_C`, `A_p`, `A_m` are the sets of corners, pendant anchors and markers
over all isolate packets (`cornerSet`, `pendantSet`, `markerSet`), and the elements of
`A_o = A \ (A_C ∪ A_p ∪ A_m)` are the *ordinary anchors* (`IsOrdinaryAnchor`, `ordinarySet`;
`ordinarySet_eq`). A component of `G - A` is *ordinary* (`IsOrdinaryComp`) if it is neither a site
of an isolate packet nor a loop path.

**Proposition 4.4.**
* (a) Different isolate packets have no common corner (`IsIsolatePacket.eq_of_mem`) and no common
  site (`IsIsolatePacket.eq_of_isSiteOf`).
* (b) `A_C, A_p, A_m, A_o` are disjoint (`disjoint_anchorClasses`). Every third anchor is adjacent
  to exactly one isolate (`IsThirdAnchorOf.existsUnique_adj_isIsolate`); the third anchors of
  different sites of packets are different (`IsThirdAnchorOf.unique`).
* (c) Different markers have different loop paths (`IsLoopPathOf.eq`), and every loop path has at
  least four vertices (`IsLoopPathOf.four_le_ncard`).
* (d) The two terminals of `Γ_r` have, besides `r`, anchor neighbours
  (`IsTerminal.exists_mem_N_ne`) that are different (`AreMates.anchor_ne`) and ordinary
  (`IsLoopPathOf.anchor_of_isTerminal`). The anchor neighbour of an inner site is ordinary or
  pendant (`anchor_of_isInner`).
* (e) All anchor neighbours of ordinary isolates and of terminals of ordinary path components are
  ordinary (`IsOrdinaryComp.anchor_of_isIsolate`, `IsOrdinaryComp.anchor_of_isTerminal`).

The facts used in Section 5 are collected at the end of the file
(`IsThirdAnchorOf.not_isCorner`, `IsThirdAnchorOf.eq_of_adj_isPacketSite`,
`IsThirdAnchorOf.pendant_or_loop_ordinary`, `not_isCorner_of_adj`, `IsTerminal.not_isPacketSite`).

## Deviations from the paper

* `G - A` is `forestGraph G A` on the whole vertex set, so anchors are formally singleton
  components; the definition of ordinary components does not exclude them, and they play no role.
* In (d) the paper says the anchor neighbour of an inner site *of `Γ_r`* lies in `A_o ∪ A_p`, and in
  (e) the same for inner sites of ordinary components; we prove it for every inner site
  (`anchor_of_isInner`). Likewise (e) for isolates only needs that the isolate is not a site of a
  packet (`anchor_of_isIsolate`), and for terminals that their component is not a loop path
  (`anchor_of_isTerminal`).
* The bound in (c) is proved directly: the two terminals `s, s'` of `Γ_r` and their neighbours on
  `Γ_r` are four different vertices, since `G` has no triangles and no 4-cycles (instead of the
  paper's cycle `Γ_r + r` of length at least five).
* The paper assumes that `A` has no terminal packets; none of these statements needs it.
-/

set_option linter.unusedSectionVars false

namespace FaithfulUnitDistance

open SimpleGraph Finset

section Defs

variable {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
  (A : Finset V)

/-- A corner: an element of an isolate packet. -/
def IsCorner (v : V) : Prop := ∃ C, IsIsolatePacket G A C ∧ v ∈ C

/-- A site of an isolate packet. -/
def IsPacketSite (t : V) : Prop := ∃ C, IsIsolatePacket G A C ∧ IsSiteOf G C t

/-- A third anchor of some site of an isolate packet. -/
def IsThirdAnchor (r : V) : Prop := ∃ C t, IsThirdAnchorOf G A C t r

/-- A pendant anchor: a third anchor of type (P). -/
def IsPendantAnchor (r : V) : Prop := ∃ C t, IsThirdAnchorOf G A C t r ∧ IsPendantAt G A r t

/-- A marker: a third anchor of type (L). -/
def IsMarker (r : V) : Prop := ∃ C t, IsThirdAnchorOf G A C t r ∧ IsLoopAt G A r t

/-- `P` is the loop path `Γ_r` of the marker `r`: the component of `G - A` containing the terminals
adjacent to `r`. -/
def IsLoopPathOf (r : V) (P : (forestGraph G A).ConnectedComponent) : Prop :=
  IsMarker G A r ∧ ∃ s, G.Adj r s ∧ IsTerminal G A s ∧ comp G A s = P

/-- An ordinary anchor: an anchor that is neither a corner, nor a pendant anchor, nor a marker. -/
def IsOrdinaryAnchor (a : V) : Prop :=
  a ∈ A ∧ ¬ IsCorner G A a ∧ ¬ IsPendantAnchor G A a ∧ ¬ IsMarker G A a

/-- An ordinary component: neither a site of an isolate packet nor a loop path. -/
def IsOrdinaryComp (P : (forestGraph G A).ConnectedComponent) : Prop :=
  (∀ t, IsPacketSite G A t → comp G A t ≠ P) ∧ ∀ r, ¬ IsLoopPathOf G A r P

/-- `A_C`, the set of corners. -/
def cornerSet : Set V := {v | IsCorner G A v}

/-- `A_p`, the set of pendant anchors. -/
def pendantSet : Set V := {v | IsPendantAnchor G A v}

/-- `A_m`, the set of markers. -/
def markerSet : Set V := {v | IsMarker G A v}

/-- `A_o`, the set of ordinary anchors. -/
def ordinarySet : Set V := {v | IsOrdinaryAnchor G A v}

end Defs

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
  {A : Finset V}

theorem ordinarySet_eq :
    ordinarySet G A = (A : Set V) \ (cornerSet G A ∪ pendantSet G A ∪ markerSet G A) := by
  ext v
  simp only [ordinarySet, cornerSet, pendantSet, markerSet, IsOrdinaryAnchor, Set.mem_ofPred_eq,
    Set.mem_sdiff, Set.mem_union, mem_coe, not_or, and_assoc]

/-! ### Degrees -/

theorem IsIsolate.not_isTerminal {s : V} (h : IsIsolate G A s) : ¬ IsTerminal G A s := fun h' => by
  have := h.2.symm.trans h'.2
  omega

theorem IsIsolate.not_isInner {s : V} (h : IsIsolate G A s) : ¬ IsInner G A s := fun h' => by
  have := h.2.symm.trans h'.2
  omega

theorem IsTerminal.not_isInner {s : V} (h : IsTerminal G A s) : ¬ IsInner G A s := fun h' => by
  have := h.2.symm.trans h'.2
  omega

/-! ### Basic facts on packet sites and third anchors -/

theorem IsPacketSite.isIsolate {t : V} (h : IsPacketSite G A t) : IsIsolate G A t := by
  obtain ⟨C, hC, ht⟩ := h
  exact hC.isIsolate_of_isSiteOf ht

theorem IsTerminal.not_isPacketSite {s : V} (h : IsTerminal G A s) : ¬ IsPacketSite G A s :=
  fun h' => h'.isIsolate.not_isTerminal h

theorem IsThirdAnchorOf.isIsolate {C : Finset V} {t r : V} (h : IsThirdAnchorOf G A C t r) :
    IsIsolate G A t :=
  h.1.isIsolate_of_isSiteOf h.2.1

theorem IsThirdAnchorOf.isPacketSite {C : Finset V} {t r : V} (h : IsThirdAnchorOf G A C t r) :
    IsPacketSite G A t :=
  ⟨C, h.1, h.2.1⟩

theorem IsCorner.mem {a : V} (h : IsCorner G A a) : a ∈ A := by
  obtain ⟨C, hC, ha⟩ := h
  exact hC.1.subset ha

theorem IsPendantAnchor.isThirdAnchor {r : V} (h : IsPendantAnchor G A r) : IsThirdAnchor G A r := by
  obtain ⟨C, t, h, -⟩ := h
  exact ⟨C, t, h⟩

theorem IsMarker.isThirdAnchor {r : V} (h : IsMarker G A r) : IsThirdAnchor G A r := by
  obtain ⟨C, t, h, -⟩ := h
  exact ⟨C, t, h⟩

theorem IsThirdAnchor.mem {r : V} (h : IsThirdAnchor G A r) : r ∈ A := by
  obtain ⟨C, t, h⟩ := h
  exact h.2.2.1

/-- Every third anchor is a pendant anchor or a marker. -/
theorem IsThirdAnchorOf.isPendantAnchor_or_isMarker (hG : IsCubicGirthFive G)
    (hA : IsMinimumSet G A) {C : Finset V} {t r : V} (h : IsThirdAnchorOf G A C t r) :
    IsPendantAnchor G A r ∨ IsMarker G A r := by
  rcases h.pendant_xor_loop hG hA with ⟨hP, -⟩ | ⟨hL, -⟩
  · exact Or.inl ⟨C, t, h, hP⟩
  · exact Or.inr ⟨C, t, h, hL⟩

/-- **(b)** A third anchor is adjacent to exactly one isolate. -/
theorem IsThirdAnchorOf.existsUnique_adj_isIsolate (hG : IsCubicGirthFive G)
    (hA : IsMinimumSet G A) {C : Finset V} {t r : V} (h : IsThirdAnchorOf G A C t r) :
    ∃! w, G.Adj r w ∧ IsIsolate G A w :=
  ⟨t, ⟨h.2.2.2.1, h.isIsolate⟩, fun _ hw => h.eq_of_adj_isIsolate hG hA hw.1 hw.2⟩

/-- **Section 5.** The site `t_e` is the only site of a packet adjacent to `r_e`. -/
theorem IsThirdAnchorOf.eq_of_adj_isPacketSite (hG : IsCubicGirthFive G) (hA : IsMinimumSet G A)
    {C : Finset V} {t r w : V} (h : IsThirdAnchorOf G A C t r) (hw : G.Adj r w)
    (hws : IsPacketSite G A w) : w = t :=
  h.eq_of_adj_isIsolate hG hA hw hws.isIsolate

/-- **(b)**, **Section 5.** A third anchor is not a corner. -/
theorem IsThirdAnchorOf.not_isCorner (hG : IsCubicGirthFive G) (hA : IsMinimumSet G A)
    {C : Finset V} {t r : V} (h : IsThirdAnchorOf G A C t r) : ¬ IsCorner G A r := by
  rintro ⟨C', hC', hrC'⟩
  have hsub : G.neighborFinset r ⊆ {t} := by
    intro w hw
    have hw' : G.Adj r w := by simpa using hw
    exact mem_singleton.mpr (h.eq_of_adj_isIsolate hG hA hw' (hC'.isIsolate_of_adj hG hrC' hw'))
  have := card_le_card hsub
  rw [card_neighborFinset_eq_degree, hG.cubic, card_singleton] at this
  omega

theorem IsThirdAnchor.not_isCorner (hG : IsCubicGirthFive G) (hA : IsMinimumSet G A) {r : V}
    (h : IsThirdAnchor G A r) : ¬ IsCorner G A r := by
  obtain ⟨C, t, h⟩ := h
  exact h.not_isCorner hG hA

/-! ### (a) -/

/-- **(a)** Different isolate packets have no common corner. -/
theorem IsIsolatePacket.eq_of_mem (hG : IsCubicGirthFive G) (hA : IsMinimumSet G A)
    {C C' : Finset V} (hC : IsIsolatePacket G A C) (hC' : IsIsolatePacket G A C') {a : V}
    (ha : a ∈ C) (ha' : a ∈ C') : C = C' := by
  have hsub : C ⊆ C' := by
    intro i hi
    by_cases hia : i = a
    · rw [hia]; exact ha'
    obtain ⟨t, hat, hit⟩ := hC.1.site a ha i hi (Ne.symm hia)
    have htC : IsSiteOf G C t := ⟨a, ha, i, hi, Ne.symm hia, hat, hit⟩
    obtain ⟨r, hr, -⟩ := hC.existsUnique_thirdAnchor hG htC
    obtain ⟨k, hk, hka, hkt⟩ := hC'.1.exists_corner_of_adj hG ha' hat
    have hrC' : r ∉ C' := fun hrC' => hr.not_isCorner hG hA ⟨C', hC', hrC'⟩
    have hra : r ≠ a := fun h => hr.2.2.2.2 (h ▸ ha)
    have hri : r ≠ i := fun h => hr.2.2.2.2 (h ▸ hi)
    rcases hG.adj_eq_of_three hat.symm hit.symm hr.2.2.2.1.symm (Ne.symm hia) (Ne.symm hra)
        (Ne.symm hri) hkt.symm with h | h | h
    · exact absurd h hka
    · rw [← h]; exact hk
    · exact (hrC' (h ▸ hk)).elim
  exact eq_of_subset_of_card_le hsub (hC'.1.card.trans hC.1.card.symm).le

/-- **(a)** Different isolate packets have no common site. -/
theorem IsIsolatePacket.eq_of_isSiteOf (hG : IsCubicGirthFive G) (hA : IsMinimumSet G A)
    {C C' : Finset V} (hC : IsIsolatePacket G A C) (hC' : IsIsolatePacket G A C') {t : V}
    (ht : IsSiteOf G C t) (ht' : IsSiteOf G C' t) : C = C' := by
  obtain ⟨r, hr, -⟩ := hC.existsUnique_thirdAnchor hG ht
  obtain ⟨i, hi, j, hj, hij, hit, hjt⟩ := ht
  obtain ⟨i', hi', -, -, -, hi't, -⟩ := ht'
  have hrC' : r ∉ C' := fun h => hr.not_isCorner hG hA ⟨C', hC', h⟩
  have hri : r ≠ i := fun h => hr.2.2.2.2 (h ▸ hi)
  have hrj : r ≠ j := fun h => hr.2.2.2.2 (h ▸ hj)
  rcases hG.adj_eq_of_three hit.symm hjt.symm hr.2.2.2.1.symm hij (Ne.symm hri) (Ne.symm hrj)
      hi't.symm with h | h | h
  · exact hC.eq_of_mem hG hA hC' hi (h ▸ hi')
  · exact hC.eq_of_mem hG hA hC' hj (h ▸ hi')
  · exact (hrC' (h ▸ hi')).elim

/-- **(b)** The third anchors of different sites of packets are different: a vertex is the third
anchor of at most one site. -/
theorem IsThirdAnchorOf.unique (hG : IsCubicGirthFive G) (hA : IsMinimumSet G A)
    {C C' : Finset V} {t t' r : V} (h : IsThirdAnchorOf G A C t r)
    (h' : IsThirdAnchorOf G A C' t' r) : C' = C ∧ t' = t := by
  have htt : t' = t := h.eq_of_adj_isIsolate hG hA h'.2.2.2.1 h'.isIsolate
  exact ⟨h'.1.eq_of_isSiteOf hG hA h.1 h'.2.1 (htt ▸ h.2.1), htt⟩

/-! ### Neighbours of corners, pendant anchors and markers -/

/-- Corners are adjacent only to sites of packets. -/
theorem IsCorner.adj (hG : IsCubicGirthFive G) {a w : V} (h : IsCorner G A a) (hw : G.Adj a w) :
    IsIsolate G A w ∧ IsPacketSite G A w := by
  obtain ⟨C, hC, ha⟩ := h
  have hs := hC.1.isSiteOf_of_adj hG ha hw
  exact ⟨hC.isIsolate_of_isSiteOf hs, C, hC, hs⟩

/-- A pendant anchor is adjacent to one site of a packet and to inner sites. -/
theorem IsPendantAnchor.adj {r w : V} (h : IsPendantAnchor G A r) (hw : G.Adj r w) :
    (IsIsolate G A w ∧ IsPacketSite G A w) ∨ IsInner G A w := by
  obtain ⟨C, t, h, hP⟩ := h
  by_cases hwt : w = t
  · rw [hwt]; exact Or.inl ⟨h.isIsolate, h.isPacketSite⟩
  · exact Or.inr (hP w hw hwt)

/-- A marker is adjacent to one site of a packet and to the terminals of its loop path. -/
theorem IsMarker.adj (hG : IsCubicGirthFive G) {r w : V} (h : IsMarker G A r) (hw : G.Adj r w) :
    (IsIsolate G A w ∧ IsPacketSite G A w) ∨
      (IsTerminal G A w ∧ IsLoopPathOf G A r (comp G A w)) := by
  obtain ⟨C, t, h3, s, s', hrs, hrs', hst, hs't, hm⟩ := id h
  rcases hG.adj_eq_of_three h3.2.2.2.1 hrs hrs' (Ne.symm hst) (Ne.symm hs't) hm.2.2.1 hw with
    h1 | h1 | h1
  · rw [h1]; exact Or.inl ⟨h3.isIsolate, h3.isPacketSite⟩
  · rw [h1]; exact Or.inr ⟨hm.1, h, s, hrs, hm.1, rfl⟩
  · rw [h1]; exact Or.inr ⟨hm.2.1, h, s', hrs', hm.2.1, rfl⟩

/-! ### Loop paths: (c) -/

/-- The terminals of a path component are the two mates. -/
theorem AreMates.eq_or_eq (hG : IsCubicGirthFive G) (hA : IsAnchorSet G A) {s s' y : V}
    (hm : AreMates G A s s') (hy : IsTerminal G A y) (hyc : comp G A y = comp G A s) :
    y = s ∨ y = s' := by
  by_cases hys : y = s
  · exact Or.inl hys
  · right
    obtain ⟨m, -, hmu⟩ := existsUnique_mate hG hA hm.1
    exact (hmu y ⟨hm.1, hy, Ne.symm hys, hyc.symm⟩).trans (hmu s' hm).symm

/-- The loop path of a marker `r` is the component of the two mates adjacent to `r`. -/
theorem IsLoopPathOf.exists_mates (hG : IsCubicGirthFive G) {r : V}
    {P : (forestGraph G A).ConnectedComponent} (h : IsLoopPathOf G A r P) :
    ∃ s s', G.Adj r s ∧ G.Adj r s' ∧ AreMates G A s s' ∧ comp G A s = P := by
  obtain ⟨⟨C, t, h3, s, s', hrs, hrs', hst, hs't, hm⟩, s₀, hrs₀, hs₀T, hs₀P⟩ := h
  refine ⟨s, s', hrs, hrs', hm, ?_⟩
  rcases hG.adj_eq_of_three h3.2.2.2.1 hrs hrs' (Ne.symm hst) (Ne.symm hs't) hm.2.2.1 hrs₀ with
    h1 | h1 | h1
  · rw [h1] at hs₀T; exact (h3.isIsolate.not_isTerminal hs₀T).elim
  · rw [← h1]; exact hs₀P
  · rw [hm.2.2.2, ← h1]; exact hs₀P

/-- A marker is adjacent to both terminals of its loop path. -/
theorem IsLoopPathOf.adj_of_isTerminal (hG : IsCubicGirthFive G) (hA : IsAnchorSet G A) {r y : V}
    {P : (forestGraph G A).ConnectedComponent} (h : IsLoopPathOf G A r P)
    (hy : IsTerminal G A y) (hyP : comp G A y = P) : G.Adj r y := by
  obtain ⟨s, s', hrs, hrs', hm, hsP⟩ := h.exists_mates hG
  rcases hm.eq_or_eq hG hA hy (hyP.trans hsP.symm) with h1 | h1
  · rw [h1]; exact hrs
  · rw [h1]; exact hrs'

/-- **(c)** Different markers have different loop paths. -/
theorem IsLoopPathOf.eq (hG : IsCubicGirthFive G) (hA : IsAnchorSet G A) {r r' : V}
    {P : (forestGraph G A).ConnectedComponent} (h : IsLoopPathOf G A r P)
    (h' : IsLoopPathOf G A r' P) : r = r' := by
  obtain ⟨s, s', hrs, hrs', hm, hsP⟩ := h.exists_mates hG
  have h1 := h'.adj_of_isTerminal hG hA hm.1 hsP
  have h2 := h'.adj_of_isTerminal hG hA hm.2.1 (hm.2.2.2.symm.trans hsP)
  exact hG.common_neighbour_unique hm.2.2.1 hrs.symm hrs'.symm h1.symm h2.symm

theorem exists_adj_of_degree_pos {H : SimpleGraph V} [DecidableRel H.Adj] {v : V}
    (h : 0 < H.degree v) : ∃ w, H.Adj v w := by
  rw [← card_neighborFinset_eq_degree] at h
  obtain ⟨w, hw⟩ := card_pos.mp h
  exact ⟨w, by simpa using hw⟩

/-- **(c)** Every loop path has at least four vertices. -/
theorem IsLoopPathOf.four_le_ncard (hG : IsCubicGirthFive G) {r : V}
    {P : (forestGraph G A).ConnectedComponent} (h : IsLoopPathOf G A r P) : 4 ≤ P.supp.ncard := by
  have hrA : r ∈ A := h.1.isThirdAnchor.mem
  obtain ⟨s, s', hrs, hrs', hm, hsP⟩ := h.exists_mates hG
  obtain ⟨x, hx⟩ := exists_adj_of_degree_pos (H := forestGraph G A) (v := s) (by
    have := hm.1.2; omega)
  obtain ⟨y, hy⟩ := exists_adj_of_degree_pos (H := forestGraph G A) (v := s') (by
    have := hm.2.1.2; omega)
  have hss' : s ≠ s' := hm.2.2.1
  have hsx : s ≠ x := hx.ne
  have hs'y : s' ≠ y := hy.ne
  have hs'x : s' ≠ x := by
    rintro rfl
    exact hG.not_triangle hrs hx.1 hrs'.symm
  have hsy : s ≠ y := by
    rintro rfl
    exact hG.not_triangle hrs' hy.1 hrs.symm
  have hxy : x ≠ y := by
    rintro rfl
    have := hG.common_neighbour_unique hss' hrs.symm hrs'.symm hx.1 hy.1
    exact hx.2.2 (this ▸ hrA)
  have hxP : comp G A x = P := (comp_eq_of_adj hx).symm.trans hsP
  have hs'P : comp G A s' = P := hm.2.2.2.symm.trans hsP
  have hyP : comp G A y = P := (comp_eq_of_adj hy).symm.trans hs'P
  have hsub : (({s, s', x, y} : Finset V) : Set V) ⊆ P.supp := by
    intro v hv
    simp only [coe_insert, coe_singleton, Set.mem_insert_iff, Set.mem_singleton_iff] at hv
    rcases hv with h1 | h1 | h1 | h1 <;> rw [h1]
    · exact hsP
    · exact hs'P
    · exact hxP
    · exact hyP
  have hcard : ({s, s', x, y} : Finset V).card = 4 :=
    card_eq_four.mpr ⟨s, s', x, y, hss', hsx, hsy, hs'x, hs'y, hxy, rfl⟩
  calc 4 = (({s, s', x, y} : Finset V) : Set V).ncard := by rw [Set.ncard_coe_finset, hcard]
    _ ≤ P.supp.ncard := Set.ncard_le_ncard hsub (Set.toFinite _)

/-! ### Anchor neighbours: (d), (e) -/

/-- A terminal has an anchor neighbour other than a given one. -/
theorem IsTerminal.exists_mem_N_ne (hG : IsCubicGirthFive G) {s : V} (hs : IsTerminal G A s)
    (r : V) : ∃ a ∈ N G A s, a ≠ r :=
  exists_mem_ne (by have := card_N_of_isTerminal hG hs; omega) r

/-- **(d)** The anchor neighbours other than `r` of two mates adjacent to `r` are different. -/
theorem AreMates.anchor_ne (hG : IsCubicGirthFive G) {s s' r a a' : V} (hm : AreMates G A s s')
    (hrs : G.Adj r s) (hrs' : G.Adj r s') (ha : a ∈ N G A s) (ha' : a' ∈ N G A s')
    (har : a ≠ r) : a ≠ a' := by
  rintro rfl
  exact har (hG.common_neighbour_unique hm.2.2.1 (mem_N.mp ha).1 (mem_N.mp ha').1 hrs.symm
    hrs'.symm)

/-- **(d)**, **(e)** The anchor neighbour of an inner site is ordinary or a pendant anchor. -/
theorem anchor_of_isInner (hG : IsCubicGirthFive G) {x a : V} (hx : IsInner G A x)
    (ha : a ∈ N G A x) : IsOrdinaryAnchor G A a ∨ IsPendantAnchor G A a := by
  obtain ⟨hxa, haA⟩ := mem_N.mp ha
  by_cases hp : IsPendantAnchor G A a
  · exact Or.inr hp
  refine Or.inl ⟨haA, fun hc => (hc.adj hG hxa.symm).1.not_isInner hx, hp, fun hm => ?_⟩
  rcases hm.adj hG hxa.symm with h | h
  · exact h.1.not_isInner hx
  · exact h.1.not_isInner hx

/-- **(e)** The anchor neighbours of an isolate that is not a site of a packet are ordinary. -/
theorem anchor_of_isIsolate (hG : IsCubicGirthFive G) {x a : V} (hx : IsIsolate G A x)
    (hxo : ¬ IsPacketSite G A x) (ha : a ∈ N G A x) : IsOrdinaryAnchor G A a := by
  obtain ⟨hxa, haA⟩ := mem_N.mp ha
  refine ⟨haA, fun hc => hxo (hc.adj hG hxa.symm).2, fun hp => ?_, fun hm => ?_⟩
  · rcases hp.adj hxa.symm with h | h
    · exact hxo h.2
    · exact hx.not_isInner h
  · rcases hm.adj hG hxa.symm with h | h
    · exact hxo h.2
    · exact hx.not_isTerminal h.1

/-- **(e)** The anchor neighbours of a terminal whose component is not a loop path are
ordinary. -/
theorem anchor_of_isTerminal (hG : IsCubicGirthFive G) {x a : V} (hx : IsTerminal G A x)
    (hxo : ∀ r, ¬ IsLoopPathOf G A r (comp G A x)) (ha : a ∈ N G A x) :
    IsOrdinaryAnchor G A a := by
  obtain ⟨hxa, haA⟩ := mem_N.mp ha
  refine ⟨haA, fun hc => (hc.adj hG hxa.symm).1.not_isTerminal hx, fun hp => ?_, fun hm => ?_⟩
  · rcases hp.adj hxa.symm with h | h
    · exact h.1.not_isTerminal hx
    · exact hx.not_isInner h
  · rcases hm.adj hG hxa.symm with h | h
    · exact h.1.not_isTerminal hx
    · exact hxo a h.2

/-- **(d)** The anchor neighbours other than `r` of the terminals of the loop path `Γ_r` are
ordinary. -/
theorem IsLoopPathOf.anchor_of_isTerminal (hG : IsCubicGirthFive G) (hA : IsAnchorSet G A)
    {r x a : V} {P : (forestGraph G A).ConnectedComponent} (h : IsLoopPathOf G A r P)
    (hx : IsTerminal G A x) (hxP : comp G A x = P) (ha : a ∈ N G A x) (har : a ≠ r) :
    IsOrdinaryAnchor G A a := by
  obtain ⟨hxa, haA⟩ := mem_N.mp ha
  refine ⟨haA, fun hc => (hc.adj hG hxa.symm).1.not_isTerminal hx, fun hp => ?_, fun hm => ?_⟩
  · rcases hp.adj hxa.symm with h' | h'
    · exact h'.1.not_isTerminal hx
    · exact hx.not_isInner h'
  · rcases hm.adj hG hxa.symm with h' | h'
    · exact h'.1.not_isTerminal hx
    · rw [hxP] at h'
      exact har (h'.2.eq hG hA h)

/-- **(e)** The anchor neighbours of an ordinary isolate are ordinary. -/
theorem IsOrdinaryComp.anchor_of_isIsolate (hG : IsCubicGirthFive G) {x a : V}
    (hP : IsOrdinaryComp G A (comp G A x)) (hx : IsIsolate G A x) (ha : a ∈ N G A x) :
    IsOrdinaryAnchor G A a :=
  FaithfulUnitDistance.anchor_of_isIsolate hG hx (fun hs => hP.1 x hs rfl) ha

/-- **(e)** The anchor neighbours of a terminal of an ordinary path component are ordinary. -/
theorem IsOrdinaryComp.anchor_of_isTerminal (hG : IsCubicGirthFive G) {x a : V}
    (hP : IsOrdinaryComp G A (comp G A x)) (hx : IsTerminal G A x) (ha : a ∈ N G A x) :
    IsOrdinaryAnchor G A a :=
  FaithfulUnitDistance.anchor_of_isTerminal hG hx hP.2 ha

/-- **(e)** The anchor neighbour of an inner site of an ordinary path component is ordinary or
a pendant anchor. -/
theorem IsOrdinaryComp.anchor_of_isInner (hG : IsCubicGirthFive G) {x a : V}
    (_hP : IsOrdinaryComp G A (comp G A x)) (hx : IsInner G A x) (ha : a ∈ N G A x) :
    IsOrdinaryAnchor G A a ∨ IsPendantAnchor G A a :=
  FaithfulUnitDistance.anchor_of_isInner hG hx ha

/-! ### (b): the four classes of anchors are disjoint -/

theorem IsPendantAnchor.not_isMarker (hG : IsCubicGirthFive G) (hA : IsMinimumSet G A) {r : V}
    (hp : IsPendantAnchor G A r) : ¬ IsMarker G A r := by
  rintro ⟨C', t', h', hL⟩
  obtain ⟨C, t, h, hP⟩ := hp
  obtain ⟨-, htt⟩ := h.unique hG hA h'
  rw [htt] at hL
  rcases h.pendant_xor_loop hG hA with ⟨-, hn⟩ | ⟨-, hn⟩
  · exact hn hL
  · exact hn hP

/-- **(b)** The sets `A_C, A_p, A_m, A_o` are disjoint. -/
theorem disjoint_anchorClasses (hG : IsCubicGirthFive G) (hA : IsMinimumSet G A) :
    Disjoint (cornerSet G A) (pendantSet G A) ∧ Disjoint (cornerSet G A) (markerSet G A) ∧
      Disjoint (pendantSet G A) (markerSet G A) ∧
      Disjoint (ordinarySet G A) (cornerSet G A ∪ pendantSet G A ∪ markerSet G A) := by
  refine ⟨Set.disjoint_left.mpr fun v hc hp => ?_, Set.disjoint_left.mpr fun v hc hm => ?_,
    Set.disjoint_left.mpr fun v hp hm => ?_, Set.disjoint_left.mpr fun v ho h => ?_⟩
  · exact (hp : IsPendantAnchor G A v).isThirdAnchor.not_isCorner hG hA hc
  · exact (hm : IsMarker G A v).isThirdAnchor.not_isCorner hG hA hc
  · exact (hp : IsPendantAnchor G A v).not_isMarker hG hA hm
  · obtain ⟨-, h1, h2, h3⟩ := (ho : IsOrdinaryAnchor G A v)
    rcases h with (h | h) | h
    · exact h1 h
    · exact h2 h
    · exact h3 h

/-- An ordinary anchor is not a third anchor. -/
theorem IsOrdinaryAnchor.not_isThirdAnchor (hG : IsCubicGirthFive G) (hA : IsMinimumSet G A)
    {a : V} (h : IsOrdinaryAnchor G A a) : ¬ IsThirdAnchor G A a := by
  rintro ⟨C, t, h3⟩
  rcases h3.isPendantAnchor_or_isMarker hG hA with hp | hm
  · exact h.2.2.1 hp
  · exact h.2.2.2 hm

/-! ### The facts used in Section 5 -/

/-- **Section 5.** Every anchor neighbour of a vertex that is not a site of a packet (in
particular, of an element of `T°`) is not a corner. -/
theorem not_isCorner_of_adj (hG : IsCubicGirthFive G) {x a : V} (hx : ¬ IsPacketSite G A x)
    (hxa : G.Adj x a) : ¬ IsCorner G A a :=
  fun hc => hx (hc.adj hG hxa.symm).2

/-- **Section 5.** Let `r = r_e` be the third anchor of `t = t_e`. Either the two other neighbours
of `r` are inner sites, or they are the two terminals of one path component, and the other anchor
of each of them is ordinary, in particular not a third anchor. -/
theorem IsThirdAnchorOf.pendant_or_loop_ordinary (hG : IsCubicGirthFive G)
    (hA : IsMinimumSet G A) {C : Finset V} {t r : V} (h : IsThirdAnchorOf G A C t r) :
    IsPendantAt G A r t ∨
      ∃ s s', G.Adj r s ∧ G.Adj r s' ∧ s ≠ t ∧ s' ≠ t ∧ AreMates G A s s' ∧
        (∀ a ∈ N G A s, a ≠ r → IsOrdinaryAnchor G A a ∧ ¬ IsThirdAnchor G A a) ∧
        (∀ a ∈ N G A s', a ≠ r → IsOrdinaryAnchor G A a ∧ ¬ IsThirdAnchor G A a) := by
  rcases h.pendant_xor_loop hG hA with ⟨hP, -⟩ | ⟨hL, -⟩
  · exact Or.inl hP
  right
  obtain ⟨s, s', hrs, hrs', hst, hs't, hm⟩ := id hL
  have hLP : IsLoopPathOf G A r (comp G A s) := ⟨⟨C, t, h, hL⟩, s, hrs, hm.1, rfl⟩
  refine ⟨s, s', hrs, hrs', hst, hs't, hm, fun a ha har => ?_, fun a ha har => ?_⟩
  · have ho := hLP.anchor_of_isTerminal hG hA.1 hm.1 rfl ha har
    exact ⟨ho, ho.not_isThirdAnchor hG hA⟩
  · have ho := hLP.anchor_of_isTerminal hG hA.1 hm.2.1 hm.2.2.2.symm ha har
    exact ⟨ho, ho.not_isThirdAnchor hG hA⟩

end FaithfulUnitDistance
