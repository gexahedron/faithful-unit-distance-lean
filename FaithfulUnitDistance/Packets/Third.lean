module

public import FaithfulUnitDistance.Packets.Minimality

@[expose] public section

/-!
# Third anchors (Lemma 4.3 of the paper)

Let `C` be an isolate packet of a minimum set `A`. Each site `t_ij` of `C` is an isolate, so it has
a third anchor neighbour `r_ij ∉ C`, the *third anchor* of `t_ij`
(`IsIsolatePacket.existsUnique_thirdAnchor`).

**Lemma 4.3.** Let `r = r_ij` be a third anchor. Exactly one of the following holds.
* (P) The two neighbours of `r` other than `t_ij` are inner sites (`IsPendantAt`).
* (L) The two neighbours of `r` other than `t_ij` are the two terminals of one path component
  (`IsLoopAt`: they are mates).

This is `IsThirdAnchorOf.pendant_xor_loop`. The proof is the paper's: if (P) fails, put
`A' = (A \ {i, j, r}) ∪ {t_ij} ∪ N`, with `N` the set of inner sites adjacent to `r`; by Lemma 4.1
there is a cycle `Z` of `G - A'` through `i`, `j` or `r`; it avoids `i` and `j`, and `Z - r` is a
path of `G - A` joining the two neighbours of `r` on `Z`, which are terminals.

## Deviations from the paper

* The paper states Lemma 4.3 for a minimum set without terminal packets; the proof does not use
  this, and the lemma is stated for every minimum set `A` and every isolate packet of `A`.
* `Z - r` is obtained from a rotation of `Z` to `r` (`exists_walk_avoid_of_isCycle`).
* A consequence used in Proposition 4.4 (b) is recorded here: a third anchor is adjacent to exactly
  one isolate (`IsThirdAnchorOf.eq_of_adj_isIsolate`).
-/

set_option linter.unusedSectionVars false

namespace FaithfulUnitDistance

open SimpleGraph Finset

section Defs

variable {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
  (A : Finset V)

/-- `t` is a site of the packet `C`: a common neighbour of two distinct corners. -/
def IsSiteOf (C : Finset V) (t : V) : Prop :=
  ∃ i ∈ C, ∃ j ∈ C, i ≠ j ∧ G.Adj i t ∧ G.Adj j t

/-- `r` is the *third anchor* `r_ij` of the site `t = t_ij` of the isolate packet `C`: the anchor
neighbour of `t` outside `C`. -/
def IsThirdAnchorOf (C : Finset V) (t r : V) : Prop :=
  IsIsolatePacket G A C ∧ IsSiteOf G C t ∧ r ∈ A ∧ G.Adj r t ∧ r ∉ C

/-- Case (P) of Lemma 4.3: the two neighbours of `r` other than `t` are inner sites. -/
def IsPendantAt (r t : V) : Prop :=
  ∀ w, G.Adj r w → w ≠ t → IsInner G A w

/-- Case (L) of Lemma 4.3: the two neighbours of `r` other than `t` are the two terminals of one
path component. -/
def IsLoopAt (r t : V) : Prop :=
  ∃ s s', G.Adj r s ∧ G.Adj r s' ∧ s ≠ t ∧ s' ≠ t ∧ AreMates G A s s'

end Defs

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
  {A : Finset V}

/-- All neighbours of an isolate are anchors. -/
theorem IsIsolate.mem_of_adj {s u : V} (hs : IsIsolate G A s) (h : G.Adj s u) : u ∈ A := by
  by_contra hu
  have hpos : 0 < (forestGraph G A).degree s := by
    rw [← card_neighborFinset_eq_degree]
    have hsu : (forestGraph G A).Adj s u := ⟨h, hs.1, hu⟩
    exact card_pos.mpr ⟨u, by simpa using hsu⟩
  rw [hs.2] at hpos
  exact lt_irrefl 0 hpos

/-- The sites of an isolate packet are isolates. -/
theorem IsIsolatePacket.isIsolate_of_isSiteOf {C : Finset V} {t : V}
    (hC : IsIsolatePacket G A C) (ht : IsSiteOf G C t) : IsIsolate G A t := by
  obtain ⟨i, hi, j, hj, hij, hit, hjt⟩ := ht
  exact hC.2 i hi j hj hij t hit hjt

/-- A corner of a packet is adjacent only to the sites of the packet. -/
theorem IsPacket.isSiteOf_of_adj (hG : IsCubicGirthFive G) {B C : Finset V}
    (hC : IsPacket G B C) {i w : V} (hi : i ∈ C) (h : G.Adj i w) : IsSiteOf G C w := by
  obtain ⟨k, hk, hki, hkw⟩ := hC.exists_corner_of_adj hG hi h
  exact ⟨i, hi, k, hk, hki.symm, h, hkw⟩

/-- A corner of an isolate packet is adjacent only to isolates. -/
theorem IsIsolatePacket.isIsolate_of_adj (hG : IsCubicGirthFive G) {C : Finset V}
    (hC : IsIsolatePacket G A C) {i w : V} (hi : i ∈ C) (h : G.Adj i w) : IsIsolate G A w :=
  hC.isIsolate_of_isSiteOf (hC.1.isSiteOf_of_adj hG hi h)

/-- In a packet, a vertex adjacent to the corners `i, j` and `i, k` forces `j = k`. -/
theorem IsPacket.eq_of_adj {B C : Finset V} (hC : IsPacket G B C) {i j k t : V} (hi : i ∈ C)
    (hj : j ∈ C) (hk : k ∈ C) (hij : i ≠ j) (hik : i ≠ k) (hit : G.Adj i t) (hjt : G.Adj j t)
    (hkt : G.Adj k t) : j = k :=
  pair_eq_pair_left (hC.distinct i hi j hj i hi k hk t hij hik hit hjt hit hkt) hij.symm

/-- **The third anchor.** Each site of an isolate packet has exactly one third anchor. -/
theorem IsIsolatePacket.existsUnique_thirdAnchor (hG : IsCubicGirthFive G) {C : Finset V}
    (hC : IsIsolatePacket G A C) {t : V} (ht : IsSiteOf G C t) :
    ∃! r, IsThirdAnchorOf G A C t r := by
  obtain ⟨i, hi, j, hj, hij, hit, hjt⟩ := ht
  have hiso := hC.2 i hi j hj hij t hit hjt
  have hsub : ({i, j} : Finset V) ⊆ N G A t := by
    intro v hv
    simp only [mem_insert, mem_singleton] at hv
    rcases hv with rfl | rfl
    · exact mem_N.mpr ⟨hit.symm, hC.1.subset hi⟩
    · exact mem_N.mpr ⟨hjt.symm, hC.1.subset hj⟩
  have h1 : (N G A t \ {i, j}).card = 1 := by
    rw [card_sdiff_of_subset hsub, card_N_of_isIsolate hG hiso, card_pair hij]
  obtain ⟨r, hr⟩ := card_eq_one.mp h1
  have hrmem : r ∈ N G A t \ {i, j} := by rw [hr]; simp
  simp only [mem_sdiff, mem_insert, mem_singleton, not_or] at hrmem
  obtain ⟨hrN, hri, hrj⟩ := hrmem
  obtain ⟨htr, hrA⟩ := mem_N.mp hrN
  have hrC : r ∉ C := fun hrC => hrj (hC.1.eq_of_adj hi hj hrC hij (Ne.symm hri) hit hjt htr.symm).symm
  refine ⟨r, ⟨hC, ⟨i, hi, j, hj, hij, hit, hjt⟩, hrA, htr.symm, hrC⟩, ?_⟩
  rintro r' ⟨-, -, hr'A, hr't, hr'C⟩
  have : r' ∈ N G A t \ {i, j} := by
    simp only [mem_sdiff, mem_insert, mem_singleton, not_or]
    exact ⟨mem_N.mpr ⟨hr't.symm, hr'A⟩, fun h => hr'C (h ▸ hi), fun h => hr'C (h ▸ hj)⟩
  rw [hr] at this
  exact mem_singleton.mp this

/-- A cycle through `r` yields a walk between the two neighbours of `r` on the cycle that avoids
`r` (the path `Z - r`). -/
theorem exists_walk_avoid_of_isCycle {H : SimpleGraph V} {u r : V} {c : H.Walk u u}
    (hc : c.IsCycle) (hr : r ∈ c.support) :
    ∃ s s' : V, ∃ q : H.Walk s' s, H.Adj r s ∧ H.Adj r s' ∧ s ≠ s' ∧ r ∉ q.support ∧
      ∀ x ∈ q.support, x ∈ c.support := by
  obtain ⟨c', hc', hsup⟩ : ∃ c' : H.Walk r r, c'.IsCycle ∧ ∀ x, x ∈ c'.support → x ∈ c.support :=
    ⟨c.rotate r hr, hc.rotate hr, fun x hx => (c.mem_support_rotate_iff r hr).mp hx⟩
  cases c' with
  | nil => exact (hc'.ne_nil rfl).elim
  | cons h p =>
    obtain ⟨hp, hedge⟩ := (Walk.cons_isCycle_iff p h).mp hc'
    obtain ⟨s', h', q, hq⟩ := Walk.exists_eq_cons_of_ne h.ne p.reverse
    have hpr : (Walk.cons h' q).IsPath := by rw [← hq]; exact hp.reverse
    obtain ⟨-, hrq⟩ := (Walk.cons_isPath_iff h' q).mp hpr
    have hmem : s(r, s') ∈ p.edges := by
      have : s(r, s') ∈ p.reverse.edges := by rw [hq]; simp
      rw [Walk.edges_reverse, List.mem_reverse] at this
      exact this
    refine ⟨_, s', q, h, h', fun hss' => by subst hss'; exact hedge hmem, hrq,
      fun x hx => hsup x ?_⟩
    have : x ∈ p.reverse.support := by rw [hq]; simp [hx]
    rw [Walk.support_reverse, List.mem_reverse] at this
    simp [this]

/-- **Lemma 4.3.** Let `r` be the third anchor of a site `t` of an isolate packet. Exactly one of
(P) `IsPendantAt G A r t` and (L) `IsLoopAt G A r t` holds. -/
theorem IsThirdAnchorOf.pendant_xor_loop (hG : IsCubicGirthFive G) (hA : IsMinimumSet G A)
    {C : Finset V} {t r : V} (h : IsThirdAnchorOf G A C t r) :
    Xor (IsPendantAt G A r t) (IsLoopAt G A r t) := by
  obtain ⟨hC, ⟨i, hi, j, hj, hij, hit, hjt⟩, hrA, hrt, hrC⟩ := h
  have hindA := hA.1.1
  have hiA : i ∈ A := hC.1.subset hi
  have hjA : j ∈ A := hC.1.subset hj
  have hri : r ≠ i := fun h => hrC (h ▸ hi)
  have hrj : r ≠ j := fun h => hrC (h ▸ hj)
  have htiso : IsIsolate G A t := hC.2 i hi j hj hij t hit hjt
  have htA : t ∉ A := htiso.1
  have htnbr : ∀ w, G.Adj t w → w = i ∨ w = j ∨ w = r :=
    fun w hw => hG.adj_eq_of_three hit.symm hjt.symm hrt.symm hij hri.symm hrj.symm hw
  -- (P) and (L) exclude each other
  have hexcl : IsPendantAt G A r t → IsLoopAt G A r t → False := by
    rintro hP ⟨s, s', hrs, -, hst, -, hm⟩
    have h1 := hm.1.2
    rw [(hP s hrs hst).2] at h1
    exact absurd h1 (by norm_num)
  by_cases hP : IsPendantAt G A r t
  · exact Or.inl ⟨hP, fun hL => hexcl hP hL⟩
  refine Or.inr ⟨?_, hP⟩
  -- (P) fails: some neighbour `w ≠ t` of `r` is not an inner site
  obtain ⟨w, hrw, hwt, hwI⟩ : ∃ w, G.Adj r w ∧ w ≠ t ∧ ¬ IsInner G A w := by
    by_contra hcon
    simp only [not_exists, not_and, not_not] at hcon
    exact hP hcon
  -- the set `N` of inner sites adjacent to `r`
  set Nset : Finset V := (G.neighborFinset r).filter (IsInner G A) with hNset
  have hNmem : ∀ v, v ∈ Nset ↔ G.Adj r v ∧ IsInner G A v := by
    intro v; simp [hNset]
  have hNcard : Nset.card ≤ 1 := by
    have hsub : Nset ⊆ G.neighborFinset r \ {t, w} := by
      intro v hv
      obtain ⟨hrv, hvI⟩ := (hNmem v).mp hv
      simp only [mem_sdiff, mem_neighborFinset, mem_insert, mem_singleton, not_or]
      refine ⟨hrv, ?_, ?_⟩
      · intro hvt
        rw [hvt] at hvI
        have h0 := hvI.2.symm.trans htiso.2
        exact absurd h0 (by norm_num)
      · intro hvw
        rw [hvw] at hvI
        exact hwI hvI
    have hsub2 : ({t, w} : Finset V) ⊆ G.neighborFinset r := by
      intro v hv
      simp only [mem_insert, mem_singleton] at hv
      rcases hv with h | h
      · rw [h]; simpa using hrt
      · rw [h]; simpa using hrw
    have := card_le_card hsub
    rw [card_sdiff_of_subset hsub2, card_neighborFinset_eq_degree, hG.cubic,
      card_pair hwt.symm] at this
    omega
  -- the exchange `A' = (A \ {i, j, r}) ∪ {t} ∪ N`
  set A' : Finset V := (A \ {i, j, r}) ∪ insert t Nset with hA'
  have memA' : ∀ v, v ∈ A' ↔
      (v ∈ A ∧ v ≠ i ∧ v ≠ j ∧ v ≠ r) ∨ v = t ∨ (G.Adj r v ∧ IsInner G A v) := by
    intro v
    simp only [hA', mem_union, mem_sdiff, mem_insert, mem_singleton, not_or, ne_eq, hNmem]
  have htA' : t ∈ A' := (memA' t).mpr (Or.inr (Or.inl rfl))
  have hnA : ∀ v, v ∈ A → v ∉ A' → v = i ∨ v = j ∨ v = r := by
    intro v hv hv'
    by_contra hne
    simp only [not_or] at hne
    exact hv' ((memA' v).mpr (Or.inl ⟨hv, hne.1, hne.2.1, hne.2.2⟩))
  -- `A'` is independent
  have hind' : ∀ u ∈ A', ∀ v ∈ A', ¬ G.Adj u v := by
    have k1 : ∀ u ∈ A, u ≠ i → u ≠ j → u ≠ r → ¬ G.Adj u t := by
      intro u hu hui huj hur hut
      rcases htnbr u hut.symm with h | h | h
      · exact hui h
      · exact huj h
      · exact hur h
    have k2 : ∀ u ∈ A, u ≠ r → ∀ v, G.Adj r v → IsInner G A v → ¬ G.Adj u v := by
      intro u hu hur v hrv hvI huv
      exact hur (eq_of_card_one (card_N_of_isInner hG hvI) (mem_N.mpr ⟨hrv.symm, hrA⟩)
        (mem_N.mpr ⟨huv.symm, hu⟩))
    have k3 : ∀ v, G.Adj r v → IsInner G A v → ¬ G.Adj t v := by
      intro v hrv hvI htv
      rcases htnbr v htv with h | h | h
      · exact hvI.1 (h ▸ hiA)
      · exact hvI.1 (h ▸ hjA)
      · exact hvI.1 (h ▸ hrA)
    have k4 : ∀ v v', G.Adj r v → IsInner G A v → G.Adj r v' → IsInner G A v' →
        ¬ G.Adj v v' := by
      intro v v' hrv hvI hrv' hv'I hvv'
      exact hvv'.ne (card_le_one.mp hNcard v ((hNmem v).mpr ⟨hrv, hvI⟩) v'
        ((hNmem v').mpr ⟨hrv', hv'I⟩))
    intro u hu v hv huv
    rcases (memA' u).mp hu with ⟨hu, hui, huj, hur⟩ | hut | ⟨hru, huI⟩ <;>
      rcases (memA' v).mp hv with ⟨hv, hvi, hvj, hvr⟩ | hvt | ⟨hrv, hvI⟩
    · exact hindA u hu v hv huv
    · rw [hvt] at huv; exact k1 u hu hui huj hur huv
    · exact k2 u hu hur v hrv hvI huv
    · rw [hut] at huv; exact k1 v hv hvi hvj hvr huv.symm
    · rw [hut, hvt] at huv; exact huv.ne rfl
    · rw [hut] at huv; exact k3 v hrv hvI huv
    · exact k2 v hv hvr u hru huI huv.symm
    · rw [hvt] at huv; exact k3 u hru huI huv.symm
    · exact k4 u v hru huI hrv hvI huv
  -- `|A'| < |A|`
  have hcard' : A'.card < A.card := by
    have h3 : ({i, j, r} : Finset V) ⊆ A := by
      intro v hv
      simp only [mem_insert, mem_singleton] at hv
      rcases hv with h | h | h <;> rw [h] <;> assumption
    have hc3 : ({i, j, r} : Finset V).card = 3 :=
      card_eq_three.mpr ⟨i, j, r, hij, hri.symm, hrj.symm, rfl⟩
    have h3le := card_le_card h3
    rw [hc3] at h3le
    have hins := card_insert_le t Nset
    have hsd : (A \ {i, j, r}).card = A.card - 3 := by rw [card_sdiff_of_subset h3, hc3]
    have hun := card_union_le (A \ {i, j, r}) (insert t Nset)
    rw [← hA'] at hun
    omega
  -- every vertex outside `A'` has a neighbour in `A'`
  have hdom' : ∀ v ∉ A', ∃ u ∈ A', G.Adj v u := by
    intro v hv
    by_cases hvi : v = i
    · exact ⟨t, htA', hvi ▸ hit⟩
    by_cases hvj : v = j
    · exact ⟨t, htA', hvj ▸ hjt⟩
    by_cases hvr : v = r
    · exact ⟨t, htA', hvr ▸ hrt⟩
    have hvA : v ∉ A := fun h => hv ((memA' v).mpr (Or.inl ⟨h, hvi, hvj, hvr⟩))
    have hvt : v ≠ t := fun h => hv ((memA' v).mpr (Or.inr (Or.inl h)))
    have hvN : ¬ (G.Adj r v ∧ IsInner G A v) := fun h => hv ((memA' v).mpr (Or.inr (Or.inr h)))
    -- a site adjacent to `i` or `j` keeps another corner
    have hcorner : ∀ p ∈ C, p = i ∨ p = j → G.Adj p v → ∃ u ∈ A', G.Adj v u := by
      intro p hp hpij hpv
      obtain ⟨k, hk, hkp, hkv⟩ := hC.1.exists_corner_of_adj hG hp hpv
      have hkA : k ∈ A := hC.1.subset hk
      have hkr : k ≠ r := fun h => hrC (h ▸ hk)
      have hkij : k ≠ i ∧ k ≠ j := by
        rcases hpij with hpi | hpj
        · rw [hpi] at hkp hpv
          refine ⟨hkp, fun hkj => hvt ?_⟩
          rw [hkj] at hkv
          exact hG.common_neighbour_unique hij hpv hkv hit hjt
        · rw [hpj] at hkp hpv
          refine ⟨fun hki => hvt ?_, hkp⟩
          rw [hki] at hkv
          exact hG.common_neighbour_unique hij hkv hpv hit hjt
      exact ⟨k, (memA' k).mpr (Or.inl ⟨hkA, hkij.1, hkij.2, hkr⟩), hkv.symm⟩
    by_cases hiv : G.Adj i v
    · exact hcorner i hi (Or.inl rfl) hiv
    by_cases hjv : G.Adj j v
    · exact hcorner j hj (Or.inr rfl) hjv
    -- otherwise `v` has an anchor neighbour other than `r`
    obtain ⟨k, hk, hkr⟩ : ∃ k ∈ N G A v, k ≠ r := by
      by_contra hcon
      simp only [not_exists, not_and, ne_eq, not_not] at hcon
      have hsub : N G A v ⊆ {r} := fun k hk => mem_singleton.mpr (hcon k hk)
      have hle : (N G A v).card ≤ 1 := (card_le_card hsub).trans (card_singleton r).le
      obtain ⟨k, hk⟩ := hA.1.N_nonempty hG hvA
      rw [hcon k hk] at hk
      have hdeg := card_N_add_degree hG hvA
      have hdeg2 := hA.1.2.2 v
      exact hvN ⟨(mem_N.mp hk).1.symm, hvA, by omega⟩
    obtain ⟨hvk, hkA⟩ := mem_N.mp hk
    have hki : k ≠ i := fun h => hiv (h ▸ hvk.symm)
    have hkj : k ≠ j := fun h => hjv (h ▸ hvk.symm)
    exact ⟨k, (memA' k).mpr (Or.inl ⟨hkA, hki, hkj, hkr⟩), hvk⟩
  -- Lemma 4.1: a cycle `Z` of `G - A'` through `i`, `j` or `r`
  obtain ⟨⟨u, Z, hZ⟩, hmeets⟩ := hA.exchange_cycle hG hind' hcard' hdom'
  obtain ⟨w₀, hw₀Z, hw₀A, hw₀A'⟩ := hmeets u Z hZ
  -- the corners `i, j` are not on `Z`: their neighbours in `G - A'` have degree one there
  have hnotZ : ∀ p ∈ C, G.Adj p t → p ∉ Z.support := by
    intro p hp hpt hpZ
    obtain ⟨w₁, -, -, h₁, -, hw₁Z, -⟩ := exists_two_adj_of_isCycle hZ hpZ
    have hw₁t : w₁ ≠ t := fun h => h₁.2.2 (h ▸ htA')
    obtain ⟨k, hk, hkp, hkw⟩ := hC.1.exists_corner_of_adj hG hp h₁.1
    have hw₁iso : IsIsolate G A w₁ := hC.2 p hp k hk hkp.symm w₁ h₁.1 hkw
    obtain ⟨u₁, u₂, hne, hu₁, hu₂, -, -⟩ := exists_two_adj_of_isCycle hZ hw₁Z
    have hp' : ∀ u, (forestGraph G A').Adj w₁ u → u = p := by
      intro u hu
      have huA : u ∈ A := hw₁iso.mem_of_adj hu.1
      have hut : G.Adj u t := by
        rcases hnA u huA hu.2.2 with h | h | h <;> rw [h] <;> assumption
      by_contra hup
      exact hw₁t (hG.common_neighbour_unique (Ne.symm hup) h₁.1 hu.1.symm hpt hut)
    exact hne ((hp' u₁ hu₁).trans (hp' u₂ hu₂).symm)
  have hrZ : r ∈ Z.support := by
    rcases hnA w₀ hw₀A hw₀A' with h | h | h
    · exact (hnotZ i hi hit (h ▸ hw₀Z)).elim
    · exact (hnotZ j hj hjt (h ▸ hw₀Z)).elim
    · exact h ▸ hw₀Z
  -- the vertices of `Z` other than `r` are sites
  have hZA : ∀ x ∈ Z.support, x ≠ r → x ∉ A := by
    intro x hx hxr hxA
    have hxA' := not_mem_of_mem_support_isCycle hZ hx
    rcases hnA x hxA hxA' with h | h | h
    · exact hnotZ i hi hit (h ▸ hx)
    · exact hnotZ j hj hjt (h ▸ hx)
    · exact hxr h
  -- `Z - r` is a path of `G - A` joining the two neighbours `s, s'` of `r` on `Z`
  obtain ⟨s, s', q, hrs, hrs', hss', hrq, hqZ⟩ := exists_walk_avoid_of_isCycle hZ hrZ
  have hreach : (forestGraph G A).Reachable s' s := by
    refine ⟨q.transfer (forestGraph G A) ?_⟩
    intro e he
    induction e using Sym2.ind with
    | _ x y =>
      have hxy := q.adj_of_mem_edges he
      have hx := q.fst_mem_support_of_mem_edges he
      have hy := q.snd_mem_support_of_mem_edges he
      exact ⟨hxy.1, hZA x (hqZ x hx) (fun h => hrq (h ▸ hx)),
        hZA y (hqZ y hy) (fun h => hrq (h ▸ hy))⟩
  -- `s` and `s'` are terminals
  have hterm : ∀ x, (forestGraph G A').Adj r x → x ∈ Z.support → IsTerminal G A x := by
    intro x hrx hxZ
    have hxA : x ∉ A := fun h => hindA r hrA x h hrx.1
    have hxI : ¬ IsInner G A x := fun hI =>
      hrx.2.2 ((memA' x).mpr (Or.inr (Or.inr ⟨hrx.1, hI⟩)))
    obtain ⟨u₁, u₂, hne, hu₁, hu₂, hu₁Z, hu₂Z⟩ := exists_two_adj_of_isCycle hZ hxZ
    obtain ⟨u, hu, huZ, hur⟩ : ∃ u, (forestGraph G A').Adj x u ∧ u ∈ Z.support ∧ u ≠ r := by
      by_cases h : u₁ = r
      · exact ⟨u₂, hu₂, hu₂Z, fun h' => hne (h.trans h'.symm)⟩
      · exact ⟨u₁, hu₁, hu₁Z, h⟩
    have hxu : (forestGraph G A).Adj x u := ⟨hu.1, hxA, hZA u huZ hur⟩
    have hpos : 0 < (forestGraph G A).degree x := by
      rw [← card_neighborFinset_eq_degree]
      exact card_pos.mpr ⟨u, by simpa using hxu⟩
    have hle := hA.1.2.2 x
    refine ⟨hxA, ?_⟩
    by_contra h1
    exact hxI ⟨hxA, by omega⟩
  have hsT := hterm s hrs (hqZ s q.end_mem_support)
  have hs'T := hterm s' hrs' (hqZ s' q.start_mem_support)
  have hst : s ≠ t := fun h => hrs.2.2 (h ▸ htA')
  have hs't : s' ≠ t := fun h => hrs'.2.2 (h ▸ htA')
  exact ⟨s', s, hrs'.1, hrs.1, hs't, hst, hs'T, hsT, Ne.symm hss',
    ConnectedComponent.eq.mpr hreach⟩

/-- **Lemma 4.3**, consequence: a third anchor `r` of `t` is adjacent to exactly one isolate,
namely `t`. -/
theorem IsThirdAnchorOf.eq_of_adj_isIsolate (hG : IsCubicGirthFive G) (hA : IsMinimumSet G A)
    {C : Finset V} {t r t' : V} (h : IsThirdAnchorOf G A C t r) (hrt' : G.Adj r t')
    (ht' : IsIsolate G A t') : t' = t := by
  by_contra hne
  rcases h.pendant_xor_loop hG hA with ⟨hP, -⟩ | ⟨⟨s, s', hrs, hrs', hst, hs't, hm⟩, -⟩
  · have h0 := (hP t' hrt' hne).2
    rw [ht'.2] at h0
    exact absurd h0 (by norm_num)
  · have hss' : s ≠ s' := hm.2.2.1
    rcases hG.adj_eq_of_three h.2.2.2.1 hrs hrs' (Ne.symm hst) (Ne.symm hs't) hss' hrt' with
      h1 | h1 | h1
    · exact hne h1
    · rw [h1] at ht'
      have h0 := hm.1.2
      rw [ht'.2] at h0
      exact absurd h0 (by norm_num)
    · rw [h1] at ht'
      have h0 := hm.2.1.2
      rw [ht'.2] at h0
      exact absurd h0 (by norm_num)

end FaithfulUnitDistance
