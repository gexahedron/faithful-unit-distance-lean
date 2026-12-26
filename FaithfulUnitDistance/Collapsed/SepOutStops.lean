module

public import FaithfulUnitDistance.Collapsed.SepOutLabels

@[expose] public section

/-!
# Theorem 3.11(b): there is no exceptional isolate

The three kinds of stops (`stop_cases`), the rigid case (`case_rigid`) and the non-rigid case
(`case_nonrigid`, with the sub-cases `R = {v}` and `R = {v, w'}`), and `core`, the contradiction
in the proof of Theorem 3.11(b). As in Theorem 3.10 the cycles of the paper are replaced by the
forest bound (`forest_contra`).
-/

namespace FaithfulUnitDistance.Sep

open SimpleGraph Finset Complex
open scoped ComplexConjugate InnerProductSpace

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
  {A : Finset V}

section OutStops

namespace OutData

variable {T' : Finset V} {u : V → ℂ} {t x : V} {c : V → V → ℝ}
variable (D : OutData G A T' u t x c)
include D

theorem reach {R₀ : Finset V}
    (hR₀ : ∀ v ∈ R₀, IsSource G A v ∧ (actAt G A T' c v).Nonempty) {v : V}
    (h : PropReach G A (actI G A T' c) ↑R₀ v) :
    IsRigid G A v ∧ (actAt G A T' c v).Nonempty ∧ (IsSource G A v ∨ IsRelay G A v) := by
  refine ⟨?_, ?_, propagation_mem D.hG D.hA _ (fun v hv => Or.inl (hR₀ v hv).1) h⟩
  · cases h with
    | base hv => exact (hR₀ _ hv).1.1
    | step _ _ _ _ hr _ _ => exact hr
  · cases h with
    | base hv => exact (hR₀ _ hv).2
    | step _ _ _ _ _ _ h2 => exact ⟨_, h2⟩

theorem outgoing_unique {R₀ : Finset V}
    (hR₀ : ∀ v ∈ R₀, IsSource G A v ∧ (actAt G A T' c v).Nonempty) {v v' s : V}
    (hv : PropReach G A (actI G A T' c) ↑R₀ v) (hv' : PropReach G A (actI G A T' c) ↑R₀ v')
    (h1 : IsOutgoing G A v s) (h2 : IsOutgoing G A v' s) : v = v' := by
  by_contra hne
  obtain ⟨hr, _, hsr⟩ := D.reach hR₀ hv
  obtain ⟨hr', _, _⟩ := D.reach hR₀ hv'
  have hvN : v ∈ N G A s := mem_N_of_adj h1.sep_adj.symm hr.1
  have hvN' : v' ∈ N G A s := mem_N_of_adj h2.sep_adj.symm hr'.1
  obtain ⟨b, hbv, hN⟩ := h1.sep_isTerminal.sep_N_eq_pair D.hG hvN
  have hb : v' = b := by
    rw [hN] at hvN'
    simp only [mem_insert, mem_singleton] at hvN'
    rcases hvN' with h | h
    · exact absurd h.symm hne
    · exact h
  subst hb
  have hentry := locks_b D.hG D.hA h1.sep_isTerminal hne hN hr hr' (by
    rcases hsr with hs | hs
    · exact Or.inl hs.sep_exists_isolate
    · exact Or.inr ⟨hs, h1⟩)
  exact hentry.sep_not_isOutgoing h2

/-- The three kinds of stops in the proof of Theorem 3.11. -/
theorem stop_cases {R₀ : Finset V}
    (hR₀ : ∀ v ∈ R₀, IsSource G A v ∧ (actAt G A T' c v).Nonempty)
    {s v : V} (hs : IsStop G A (actI G A T' c) ↑R₀ s v) :
    (s ∉ actAt G A T' c v ∧ v = x ∧ IsRigid G A x ∧ G.Adj x s) ∨
    (s ≠ t ∧ IsTerminal G A s ∧ s ∈ actAt G A T' c v ∧ s ∈ actAt G A T' c x ∧
      N G A s = {v, x} ∧ v ≠ x ∧ ¬ IsRigid G A x) ∨
    (s = t ∧ IsTerminal G A t ∧ t ∈ actAt G A T' c v ∧
      ∃ w, w ≠ v ∧ N G A t = {v, w} ∧ t ∉ actAt G A T' c w) := by
  obtain ⟨hv, hout, w, hwN, hwv, hcond⟩ := hs
  obtain ⟨hvr, hva, _⟩ := D.reach hR₀ hv
  have hvN : v ∈ N G A s := mem_N_of_adj hout.sep_adj.symm hvr.1
  by_cases hI : s ∈ actAt G A T' c v
  · obtain ⟨b, hbv, hN⟩ := hout.sep_isTerminal.sep_N_eq_pair D.hG hvN
    have hwb : w = b := by
      rw [hN] at hwN
      simp only [mem_insert, mem_singleton] at hwN
      rcases hwN with h | h
      · exact absurd h hwv
      · exact h
    subst hwb
    have hsT := actAt_subset hI
    by_cases hst : s = t
    · right; right
      refine ⟨hst, hst ▸ hout.sep_isTerminal, hst ▸ hI, w, hwv, hst ▸ hN, ?_⟩
      intro hw
      rw [← hst] at hw
      rcases hcond with h | h | h
      · have hwx : w ≠ x := fun h' => D.hxN (by rw [← h', ← hst]; exact hwN)
        exact h (D.act_ne (mem_A_of_mem_N hwN) hwx ⟨s, hw⟩).2.1
      · exact h hI
      · exact h hw
    · right; left
      have hw : s ∈ actAt G A T' c w := mem_actAt.2 ⟨hsT, hwN,
        hout.sep_isTerminal.sep_active_other D.hG (D.sum0 s hsT hst) hN hwv.symm (mem_actAt.1 hI).2.2⟩
      have hnr : ¬ IsRigid G A w := by
        rcases hcond with h | h | h
        · exact h
        · exact absurd hI h
        · exact absurd hw h
      have hwx := D.nonrigid_eq (mem_A_of_mem_N hwN) ⟨s, hw⟩ hnr
      subst hwx
      exact ⟨hst, hout.sep_isTerminal, hI, hw, hN, hwv.symm, hnr⟩
  · left
    have hvx : v = x := by
      by_contra hvx
      exact hI ((D.act_ne hvr.1 hvx hva).2.2 s hout.sep_adj)
    subst hvx
    exact ⟨hI, rfl, hvr, hout.sep_adj⟩

theorem stop_inj {R₀ : Finset V}
    (hR₀ : ∀ v ∈ R₀, IsSource G A v ∧ (actAt G A T' c v).Nonempty) :
    Set.InjOn Prod.fst (stopF G A T' c R₀ : Set (V × V)) := by
  intro p hp q hq h
  rw [mem_coe, mem_stopF] at hp hq
  have h2 : p.2 = q.2 := D.outgoing_unique hR₀ hp.1 hq.1 hp.2.1 (h ▸ hq.2.1)
  exact Prod.ext h h2

theorem stops_eq {R₀ : Finset V} (hR₀ : ∀ v ∈ R₀, IsSource G A v) :
    (stopF G A T' c R₀).card = (reachF G A T' c R₀).card + R₀.card := by
  classical
  have h := propagation_card_sources D.hG D.hA (actI G A T' c) (R₀ := (↑R₀ : Set V))
    (fun v hv => hR₀ v hv)
  have e1 : {p : V × V | IsStop G A (actI G A T' c) ↑R₀ p.1 p.2} =
      ↑(stopF G A T' c R₀) := by
    ext p; simp [mem_stopF]
  have e2 : {v | PropReach G A (actI G A T' c) ↑R₀ v} = ↑(reachF G A T' c R₀) := by
    ext v; simp [mem_reachF]
  rw [e1, e2, Set.ncard_coe_finset, Set.ncard_coe_finset, Set.ncard_coe_finset] at h
  exact h

/-- **No full isolate, `x` rigid.** -/
theorem case_rigid (hrx : IsRigid G A x) {g : V} (hg : IsFull G A T' c g) : False := by
  classical
  obtain ⟨v, hvN, hvs⟩ := D.full_source hg
  have hR₀ : ∀ w ∈ ({v} : Finset V), IsSource G A w ∧ (actAt G A T' c w).Nonempty := by
    intro w hw
    rw [mem_singleton] at hw
    subst hw
    exact ⟨hvs, ⟨g, D.full_active hg hvN⟩⟩
  have heq := D.stops_eq (R₀ := {v}) (fun w hw => (hR₀ w hw).1)
  rw [card_singleton] at heq
  set Inact := G.neighborFinset x \ actAt G A T' c x with hIdef
  have hI : Inact.card ≤ 1 := by
    rw [hIdef, card_sdiff_of_subset actAt_subset_nbrs, D.hG.sep_card_nbrs]
    have := D.act_x.1
    omega
  have hkind : ∀ p ∈ stopF G A T' c {v}, (p.1 ∈ Inact ∧ p.2 = x) ∨ (p.1 = t ∧ p.2 ≠ x) := by
    intro p hp
    rw [mem_stopF] at hp
    rcases D.stop_cases hR₀ hp with h | h | h
    · left
      refine ⟨mem_sdiff.2 ⟨(mem_neighborFinset _ _ _).2 h.2.2.2, ?_⟩, h.2.1⟩
      rw [← h.2.1]; exact h.1
    · exact absurd hrx h.2.2.2.2.2.2
    · right
      obtain ⟨h1, _, h3, _⟩ := h
      refine ⟨h1, fun hx => D.hxN ?_⟩
      rw [← hx]
      exact (mem_actAt.1 h3).2.1
  have hle : ∀ K : Finset V, (∀ p ∈ stopF G A T' c {v}, p.1 ∈ K) →
      (stopF G A T' c {v}).card ≤ K.card := fun K hK =>
    card_le_card_of_injOn Prod.fst (fun p hp => hK p hp) (D.stop_inj hR₀)
  have h2 := hle (insert t Inact) (fun p hp => by
    rcases hkind p hp with h | h
    · exact mem_insert_of_mem h.1
    · rw [h.1]; exact mem_insert_self _ _)
  have hti := card_insert_le t Inact
  have hR1 : (reachF G A T' c {v}).card = 1 := by
    have := card_le_card (subset_reachF (G := G) (A := A) (T' := T') (c := c) (R₀ := {v}))
    rw [card_singleton] at this
    omega
  have hRv : reachF G A T' c {v} = {v} := by
    obtain ⟨r, hr⟩ := card_eq_one.1 hR1
    have : v ∈ reachF G A T' c {v} := subset_reachF (mem_singleton_self v)
    rw [hr, mem_singleton] at this
    rw [hr, this]
  have hsnd : ∀ p ∈ stopF G A T' c {v}, p.2 = v := by
    intro p hp
    have : p.2 ∈ reachF G A T' c {v} := mem_reachF.2 (mem_stopF.1 hp).1
    rw [hRv, mem_singleton] at this
    exact this
  by_cases hvx : v = x
  · have := hle Inact (fun p hp => by
      rcases hkind p hp with h | h
      · exact h.1
      · exact absurd (hsnd p hp ▸ hvx) h.2)
    omega
  · have := hle {t} (fun p hp => by
      rcases hkind p hp with h | h
      · exact absurd (hsnd p hp ▸ h.2).symm (Ne.symm hvx)
      · rw [h.1]; exact mem_singleton_self _)
    rw [card_singleton] at this
    omega

/-- **No full isolate, `x` not rigid.** -/
theorem case_nonrigid (hrx : ¬ IsRigid G A x) {g : V} (hg : IsFull G A T' c g) : False := by
  classical
  have hx2 := (D.act_x.2 hrx).1
  let srcOf : V → V := fun g => if h : IsFull G A T' c g then
    Classical.choose (D.full_source h) else g
  have hsrc : ∀ g, IsFull G A T' c g → srcOf g ∈ N G A g ∧ IsSource G A (srcOf g) := by
    intro g hg
    simp only [srcOf, dif_pos hg]
    exact Classical.choose_spec (D.full_source hg)
  set FI := T'.filter (fun g => IsFull G A T' c g) with hFI
  set R₀ := FI.image srcOf with hR₀def
  have hR₀ : ∀ w ∈ R₀, IsSource G A w ∧ (actAt G A T' c w).Nonempty := by
    intro w hw
    obtain ⟨g', hg', rfl⟩ := mem_image.1 hw
    have hf := (mem_filter.1 hg').2
    exact ⟨(hsrc g' hf).2, ⟨g', D.full_active hf (hsrc g' hf).1⟩⟩
  have hinj : Set.InjOn srcOf FI := by
    intro g1 hg1 g2 hg2 h
    have hf1 := (mem_filter.1 hg1).2
    have hf2 := (mem_filter.1 hg2).2
    have h1 := hsrc g1 hf1
    have h2 := hsrc g2 hf2
    rw [h] at h1
    exact h2.2.sep_isolate_unique (adj_of_mem_N h1.1).symm hf1.2.1 (adj_of_mem_N h2.1).symm hf2.2.1
  have hR₀card : R₀.card = FI.card := card_image_of_injOn hinj
  have hgFI : g ∈ FI := mem_filter.2 ⟨hg.1, hg⟩
  have heq := D.stops_eq (R₀ := R₀) (fun w hw => (hR₀ w hw).1)
  set R := reachF G A T' c R₀ with hRdef
  set St := stopF G A T' c R₀ with hStdef
  have hRrig : ∀ r ∈ R, IsRigid G A r := fun r hr => (D.reach hR₀ (mem_reachF.1 hr)).1
  have hRx : ∀ r ∈ R, r ≠ x := fun r hr h => hrx (h ▸ hRrig r hr)
  -- kinds 2 and 3
  have hkind : ∀ p ∈ St, (p.1 ≠ t ∧ IsTerminal G A p.1 ∧ p.1 ∈ actAt G A T' c p.2 ∧
      p.1 ∈ actAt G A T' c x ∧ N G A p.1 = {p.2, x} ∧ p.2 ≠ x) ∨
      (p.1 = t ∧ IsTerminal G A t ∧ t ∈ actAt G A T' c p.2 ∧
        ∃ w, w ≠ p.2 ∧ N G A t = {p.2, w} ∧ t ∉ actAt G A T' c w) := by
    intro p hp
    rw [hStdef, mem_stopF] at hp
    rcases D.stop_cases hR₀ hp with h | h | h
    · exact absurd (h.2.1 ▸ h.2.2.1) hrx
    · exact Or.inl ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1, h.2.2.2.2.2.1⟩
    · exact Or.inr h
  set K2 := St.filter (fun p => p.1 ≠ t) with hK2
  set K3 := St.filter (fun p => p.1 = t) with hK3
  have hK : K3.card + K2.card = St.card :=
    card_filter_add_card_filter_not (s := St) (fun p : V × V => p.1 = t)
  have hK3le : K3.card ≤ 1 := by
    have := card_le_card_of_injOn (s := K3) (t := ({t} : Finset V)) Prod.fst
      (fun p hp => by
        rw [mem_coe, hK3, mem_filter] at hp
        rw [mem_coe, hp.2]
        exact mem_singleton_self _)
      ((D.stop_inj hR₀).mono (coe_subset.2 (filter_subset _ _)))
    rwa [card_singleton] at this
  have hK2snd : Set.InjOn Prod.snd (K2 : Set (V × V)) := by
    intro p hp q hq h
    rw [mem_coe, hK2, mem_filter] at hp hq
    rcases hkind p hp.1 with hp' | hp'
    · rcases hkind q hq.1 with hq' | hq'
      · have hf : p.1 = q.1 := eq_of_two_common D.hG hp'.2.2.2.2.2
          (by rw [hp'.2.2.2.2.1]; simp) (by rw [hq'.2.2.2.2.1, ← h]; simp)
          (by rw [hp'.2.2.2.2.1]; simp) (by rw [hq'.2.2.2.2.1]; simp)
        exact Prod.ext hf h
      · exact absurd hq'.1 hq.2
    · exact absurd hp'.1 hp.2
  have hK2R : K2.card ≤ R.card :=
    card_le_card_of_injOn Prod.snd (fun p hp => by
      rw [mem_coe, hK2, mem_filter] at hp
      rw [mem_coe, hRdef, mem_reachF]
      exact (mem_stopF.1 hp.1).1) hK2snd
  have hK2x : K2.card ≤ (actAt G A T' c x).card := by
    refine card_le_card_of_injOn Prod.fst (fun p hp => ?_)
      ((D.stop_inj hR₀).mono (coe_subset.2 (filter_subset _ _)))
    rw [mem_coe, hK2, mem_filter] at hp
    rcases hkind p hp.1 with h | h
    · exact h.2.2.2.1
    · exact absurd h.1 hp.2
  have hR₀R : R₀.card ≤ R.card := card_le_card subset_reachF
  have hFI1 : 1 ≤ FI.card := card_pos.2 ⟨g, hgFI⟩
  have hR₀1 : R₀.card = 1 := by omega
  have hK31 : K3.card = 1 := by omega
  have hK2eq : K2.card = R.card := by omega
  have hR2 : R.card ≤ 2 := by omega
  have huniq : ∀ g', IsFull G A T' c g' → g' = g := by
    intro g' hg'
    have h1 : FI.card = 1 := by omega
    obtain ⟨g0, hg0⟩ := card_eq_one.1 h1
    have e1 : g ∈ FI := hgFI
    have e2 : g' ∈ FI := mem_filter.2 ⟨hg'.1, hg'⟩
    rw [hg0, mem_singleton] at e1 e2
    rw [e1, e2]
  set v := srcOf g with hvdef
  have hvR₀ : v ∈ R₀ := mem_image_of_mem _ hgFI
  have hR₀eq : R₀ = {v} := by
    obtain ⟨r, hr⟩ := card_eq_one.1 hR₀1
    rw [hr, mem_singleton] at hvR₀
    rw [hr, hvR₀]
  have hvN := (hsrc g hg).1
  have hvR : v ∈ R := subset_reachF hvR₀
  -- (F1) every element of `R` is joined to `x` by a terminal
  have hF1 : ∀ r ∈ R, ∃ f, f ≠ t ∧ IsTerminal G A f ∧ f ∈ actAt G A T' c r ∧
      f ∈ actAt G A T' c x ∧ N G A f = {r, x} := by
    have himg : K2.image Prod.snd = R := by
      refine eq_of_subset_of_card_le (fun r hr => ?_) ?_
      · obtain ⟨p, hp, rfl⟩ := mem_image.1 hr
        rw [hRdef, mem_reachF]
        exact (mem_stopF.1 (mem_filter.1 hp).1).1
      · rw [card_image_of_injOn hK2snd, hK2eq]
    intro r hr
    rw [← himg] at hr
    obtain ⟨p, hp, rfl⟩ := mem_image.1 hr
    rw [hK2, mem_filter] at hp
    rcases hkind p hp.1 with h | h
    · exact ⟨p.1, h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1⟩
    · exact absurd h.1 hp.2
  -- (F2) the stop at `t`
  obtain ⟨p3, hp3⟩ := card_pos.1 (by omega : 0 < K3.card)
  rw [hK3, mem_filter] at hp3
  have hp3R : p3.2 ∈ R := by
    rw [hRdef, mem_reachF]; exact (mem_stopF.1 hp3.1).1
  obtain ⟨_, httm, hta3, wt, hwt, hNt, htwt⟩ : p3.1 = t ∧ IsTerminal G A t ∧
      t ∈ actAt G A T' c p3.2 ∧ ∃ w, w ≠ p3.2 ∧ N G A t = {p3.2, w} ∧
        t ∉ actAt G A T' c w := by
    rcases hkind p3 hp3.1 with h | h
    · exact absurd hp3.2 h.1
    · exact h
  set a3 := p3.2 with ha3
  have htB : ∀ B : Finset V, a3 ∈ B → actN G A c t ⊆ B := by
    intro B hB b hb
    have hbN := actN_subset hb
    rw [hNt] at hbN
    simp only [mem_insert, mem_singleton] at hbN
    rcases hbN with rfl | rfl
    · exact hB
    · exact absurd ((mem_actAt_iff D.htT).2 hb) htwt
  have hgiso := hg.2.1
  obtain ⟨fv, hfvt, hfvT, hfvv, hfvx, hNfv⟩ := hF1 v hvR
  have hvx : v ≠ x := hRx v hvR
  have hxg : x ∉ N G A g := by
    intro hxg
    have := eq_of_two_common D.hG hvx hvN (by rw [hNfv]; simp) hxg (by rw [hNfv]; simp)
    exact hfvT.sep_not_isIsolate (this ▸ hgiso)
  have hgv : g ∈ actAt G A T' c v := D.full_active hg hvN
  have hvA : v ∈ A := mem_A_of_mem_N hvN
  have hv3 := D.card3 hvA hvx ⟨g, hgv⟩
  rcases (show R.card = 1 ∨ R.card = 2 by have := card_pos.2 ⟨v, hvR⟩; omega) with hR1 | hR2'
  · -- `R = {v}`
    have hRv : R = {v} := by
      obtain ⟨r, hr⟩ := card_eq_one.1 hR1
      have := hvR
      rw [hr, mem_singleton] at this
      rw [hr, this]
    have ha3v : a3 = v := by
      have := hp3R
      rw [hRv, mem_singleton] at this
      exact this
    have htv : t ∈ actAt G A T' c v := ha3v ▸ hta3
    have hgt : g ≠ t := fun h => httm.sep_not_isIsolate (h ▸ hgiso)
    have hgf : g ≠ fv := fun h => hfvT.sep_not_isIsolate (h ▸ hgiso)
    have htf : t ≠ fv := fun h => D.hxN (by rw [h, hNfv]; simp)
    have hactv : actAt G A T' c v = {g, t, fv} := by
      refine (eq_of_subset_of_card_le (fun s hs => ?_) ?_).symm
      · simp only [mem_insert, mem_singleton] at hs
        rcases hs with rfl | rfl | rfl
        · exact hgv
        · exact htv
        · exact hfvv
      · rw [hv3, card_insert_of_notMem (by simp [hgt, hgf]), card_pair htf]
    refine D.forest_contra hg huniq {v} ((actAt G A T' c x).erase fv) (mem_singleton_self v)
      hvN (fun b hb hbv => absurd (mem_singleton.1 hb) hbv) hxg (by simp [hvx.symm])
      (htB {v} (by rw [ha3v]; exact mem_singleton_self v)) ?_ (erase_subset _ _) ?_
    · rw [card_erase_of_mem hfvx, hx2]
    · intro s hsT hst hsf hsX b hb hbs
      have hsfv : s = fv := by
        rcases mem_insert.1 hb with hbx | hbv
        · by_contra h'
          exact hsX (mem_erase.2 ⟨h', (mem_actAt_iff hsT).2 (hbx ▸ hbs)⟩)
        · rw [mem_singleton] at hbv
          have : s ∈ actAt G A T' c v := (mem_actAt_iff hsT).2 (hbv ▸ hbs)
          rw [hactv] at this
          simp only [mem_insert, mem_singleton] at this
          rcases this with rfl | rfl | rfl
          · exact absurd hg hsf
          · exact absurd rfl hst
          · rfl
      rw [hsfv]
      intro a ha
      have := actN_subset ha
      rw [hNfv] at this
      simp only [mem_insert, mem_singleton] at this
      rcases this with h | h <;> simp [h]
  · -- `R = {v, w'}`
    obtain ⟨w', hw'v, hRvw⟩ : ∃ w', w' ≠ v ∧ R = {v, w'} := by
      obtain ⟨p, q, hpq, he⟩ := card_eq_two.1 hR2'
      have := hvR
      rw [he] at this
      simp only [mem_insert, mem_singleton] at this
      rcases this with rfl | rfl
      · exact ⟨q, hpq.symm, he⟩
      · exact ⟨p, hpq, by rw [he, pair_comm]⟩
    have hw'R : w' ∈ R := by rw [hRvw]; simp
    have hw'x : w' ≠ x := hRx w' hw'R
    obtain ⟨fw, hfwt, hfwT, hfww, hfwx, hNfw⟩ := hF1 w' hw'R
    -- `w'` is reached from `v` along a terminal `t₁`
    obtain ⟨t₁, hout, hw'N, ht₁v, ht₁w⟩ : ∃ t₁, IsOutgoing G A v t₁ ∧ w' ∈ N G A t₁ ∧
        t₁ ∈ actAt G A T' c v ∧ t₁ ∈ actAt G A T' c w' := by
      rcases (mem_reachF.1 hw'R).sep_cases with h | ⟨v'', t₁, hv'', hout, hwN, hne, _, h1, h2⟩
      · rw [mem_coe, hR₀eq, mem_singleton] at h
        exact absurd h hw'v
      · have hv''R : v'' ∈ R := mem_reachF.2 hv''
        rw [hRvw] at hv''R
        simp only [mem_insert, mem_singleton] at hv''R
        rcases hv''R with rfl | rfl
        · exact ⟨t₁, hout, hwN, h1, h2⟩
        · exact absurd rfl hne
    have ht₁T := hout.sep_isTerminal
    have hvN₁ : v ∈ N G A t₁ := mem_N_of_adj hout.sep_adj.symm hvA
    have hN₁ : N G A t₁ = {v, w'} := by
      obtain ⟨b, hbv, hN⟩ := ht₁T.sep_N_eq_pair D.hG hvN₁
      have : w' = b := by
        rw [hN] at hw'N
        simp only [mem_insert, mem_singleton] at hw'N
        rcases hw'N with h | h
        · exact absurd h hw'v
        · exact h
      rw [hN, this]
    have hxN₁ : x ∉ N G A t₁ := by
      rw [hN₁]; simp [hvx.symm, hw'x.symm]
    have hgf : g ≠ fv := fun h => hfvT.sep_not_isIsolate (h ▸ hgiso)
    have hgt₁ : g ≠ t₁ := fun h => ht₁T.sep_not_isIsolate (h ▸ hgiso)
    have hfvt₁ : fv ≠ t₁ := fun h => hxN₁ (by rw [← h, hNfv]; simp)
    have hactv : actAt G A T' c v = {g, fv, t₁} := by
      refine (eq_of_subset_of_card_le (fun s hs => ?_) ?_).symm
      · simp only [mem_insert, mem_singleton] at hs
        rcases hs with rfl | rfl | rfl
        · exact hgv
        · exact hfvv
        · exact ht₁v
      · rw [hv3, card_insert_of_notMem (by simp [hgf, hgt₁]), card_pair hfvt₁]
    -- the stop at `t` starts at `w'`
    have ha3w : a3 = w' := by
      have := hp3R
      rw [hRvw] at this
      simp only [mem_insert, mem_singleton] at this
      rcases this with h | h
      · exfalso
        have htv : t ∈ actAt G A T' c v := h ▸ hta3
        rw [hactv] at htv
        simp only [mem_insert, mem_singleton] at htv
        rcases htv with h' | h' | h'
        · exact httm.sep_not_isIsolate (h' ▸ hgiso)
        · exact D.hxN (by rw [h', hNfv]; simp)
        · have : wt = w' := by
            rw [h', hN₁, h] at hNt
            have hw : wt ∈ ({v, w'} : Finset V) := by rw [hNt]; simp
            simp only [mem_insert, mem_singleton] at hw
            rcases hw with hw | hw
            · exact absurd (hw.trans h.symm) hwt
            · exact hw
          rw [this, h'] at htwt
          exact htwt ht₁w
      · exact h
    have htw' : t ∈ actAt G A T' c w' := ha3w ▸ hta3
    have hw'A : w' ∈ A := mem_A_of_mem_N hw'N
    have hw'3 := D.card3 hw'A hw'x ⟨t, htw'⟩
    have hfwt₁ : fw ≠ t₁ := fun h => hxN₁ (by rw [← h, hNfw]; simp)
    have hfwt' : fw ≠ t := fun h => D.hxN (by rw [← h, hNfw]; simp)
    have ht₁t : t₁ ≠ t := by
      intro h
      rw [← h, hN₁, ha3w] at hNt
      have hw : wt ∈ ({v, w'} : Finset V) := by rw [hNt]; simp
      simp only [mem_insert, mem_singleton] at hw
      rcases hw with hw | hw
      · rw [hw, ← h] at htwt
        exact htwt ht₁v
      · exact absurd (hw.trans ha3w.symm) hwt
    have hactw : actAt G A T' c w' = {fw, t₁, t} := by
      refine (eq_of_subset_of_card_le (fun s hs => ?_) ?_).symm
      · simp only [mem_insert, mem_singleton] at hs
        rcases hs with rfl | rfl | rfl
        · exact hfww
        · exact ht₁w
        · exact htw'
      · rw [hw'3, card_insert_of_notMem (by simp [hfwt₁, hfwt']), card_pair ht₁t]
    have hfvfw : fv ≠ fw := by
      intro h
      have : w' ∈ N G A fv := by rw [h, hNfw]; simp
      rw [hNfv] at this
      simp only [mem_insert, mem_singleton] at this
      rcases this with h' | h'
      · exact hw'v h'
      · exact hw'x h'
    have hactx : actAt G A T' c x = {fv, fw} :=
      (eq_of_subset_of_card_le (fun s hs => by
        simp only [mem_insert, mem_singleton] at hs
        rcases hs with rfl | rfl
        · exact hfvx
        · exact hfwx) (by rw [hx2, card_pair hfvfw])).symm
    have hw'g : w' ∉ N G A g := by
      intro hw'g
      have := eq_of_two_common D.hG hw'v.symm hvN₁ hvN hw'N hw'g
      exact ht₁T.sep_not_isIsolate (this ▸ hgiso)
    refine D.forest_contra hg huniq {v, w'} ∅ (mem_insert_self v {w'}) hvN (fun b hb hbv => by
      simp only [mem_insert, mem_singleton] at hb
      rcases hb with rfl | rfl
      · exact absurd rfl hbv
      · exact hw'g) hxg (by simp [hvx.symm, hw'x.symm]) (htB {v, w'} (by rw [ha3w]; simp))
      (by simp) (empty_subset _) ?_
    intro s hsT hst hsf _ b hb hbs
    have hsl : s ∈ actAt G A T' c b := (mem_actAt_iff hsT).2 hbs
    have key : ∀ f, f = fv ∨ f = fw ∨ f = t₁ → actN G A c f ⊆ insert x {v, w'} := by
      intro f hf a ha
      have := actN_subset ha
      rcases hf with rfl | rfl | rfl
      · rw [hNfv] at this
        simp only [mem_insert, mem_singleton] at this
        rcases this with h | h <;> simp [h]
      · rw [hNfw] at this
        simp only [mem_insert, mem_singleton] at this
        rcases this with h | h <;> simp [h]
      · rw [hN₁] at this
        simp only [mem_insert, mem_singleton] at this
        rcases this with h | h <;> simp [h]
    simp only [mem_insert, mem_singleton] at hb
    rcases hb with rfl | rfl | rfl
    · rw [hactx] at hsl
      simp only [mem_insert, mem_singleton] at hsl
      rcases hsl with rfl | rfl
      · exact key _ (Or.inl rfl)
      · exact key _ (Or.inr (Or.inl rfl))
    · rw [hactv] at hsl
      simp only [mem_insert, mem_singleton] at hsl
      rcases hsl with rfl | rfl | rfl
      · exact absurd hg hsf
      · exact key _ (Or.inl rfl)
      · exact key _ (Or.inr (Or.inr rfl))
    · rw [hactw] at hsl
      simp only [mem_insert, mem_singleton] at hsl
      rcases hsl with rfl | rfl | rfl
      · exact key _ (Or.inr (Or.inl rfl))
      · exact key _ (Or.inr (Or.inr rfl))
      · exact absurd rfl hst

theorem no_full (g : V) : ¬ IsFull G A T' c g := fun hg => by
  by_cases hrx : IsRigid G A x
  · exact D.case_rigid hrx hg
  · exact D.case_nonrigid hrx hg

/-- **The core of Theorem 3.11(b).** -/
theorem core (h : ¬ ∃ Q, IsPacket G A Q ∧ ContainsPacket G T' Q ∧ x ∈ Q ∧
    2 ≤ (Q ∩ N G A t).card) : False :=
  h (D.out_packet D.no_full)

end OutData

end OutStops

end FaithfulUnitDistance.Sep
