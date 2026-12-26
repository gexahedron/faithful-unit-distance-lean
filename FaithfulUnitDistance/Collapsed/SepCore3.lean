module

public import FaithfulUnitDistance.Collapsed.SepCore2

@[expose] public section

/-!
# Theorem 3.10(b): Case 3 (neither `x` nor `y` rigid) and the absence of full isolates

`case3a` treats `x`, `y` without a common neighbour in `T` (the graph on `R ∪ {x, y}` with the
label `*`), `case3b` the case of a common neighbour `t₀`, with the sub-cases `R₀ = ∅` (the path
`x, z, y`) and `R₀ ≠ ∅`. `no_full` combines Cases 1–3, and `only_edges` is (13).
-/

namespace FaithfulUnitDistance.Sep

open SimpleGraph Finset Complex
open scoped ComplexConjugate

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
  {A : Finset V}

theorem card_N_le_three (hG : IsCubicGirthFive G) (t : V) : (N G A t).card ≤ 3 := by
  rw [← hG.sep_card_nbrs t]; exact card_le_card (filter_subset _ _)

section SepCore3

namespace SepData

variable {T' : Finset V} {u : V → ℂ} {x y : V} {n : ℂ} {c : V → V → ℝ}
variable (D : SepData G A T' u x y n c)
include D

/-! ### Case 3: neither `x` nor `y` is rigid -/

/-- Case 3, `x` and `y` without a common neighbour in `T`. -/
theorem case3a (hrx : ¬ IsRigid G A x) (hry : ¬ IsRigid G A y)
    (hnc : ∀ t, G.Adj x t → G.Adj y t → ¬ InT G A t) {g : V} (hg : IsFull G A T' c g) :
    False := by
  classical
  obtain ⟨v, hvN, hvs⟩ := D.full_source hg (fun h =>
    hnc g (adj_of_mem_N h.1).symm (adj_of_mem_N h.2.1).symm hg.2.1.sep_inT)
  have hR₀ : ∀ w ∈ ({v} : Finset V), IsSource G A w ∧ (actAt G A T' c w).Nonempty := by
    intro w hw
    rw [mem_singleton] at hw
    subst hw
    exact ⟨hvs, ⟨g, D.full_active hg hvN⟩⟩
  set R := reachF G A T' c {v} with hRdef
  have hvR : v ∈ R := subset_reachF (mem_singleton_self v)
  have hRxy : ∀ r ∈ R, r ≠ x ∧ r ≠ y := by
    intro r hr
    have := (D.reach hR₀ (mem_reachF.1 hr)).1
    exact ⟨fun h => hrx (h ▸ this), fun h => hry (h ▸ this)⟩
  set out : V → Finset V := fun r => (G.neighborFinset r).filter (IsOutgoing G A r) with houtdef
  set E := R.biUnion out with hEdef
  set S := insert x (insert y R) with hSdef
  have hxS : x ∈ S := mem_insert_self _ _
  have hyS : y ∈ S := mem_insert_of_mem (mem_insert_self _ _)
  have hRS : ∀ r ∈ R, r ∈ S := fun r hr => mem_insert_of_mem (mem_insert_of_mem hr)
  have hEdge : ∀ t ∈ E, t ∈ T' ∧ ∃ a ∈ S, ∃ b ∈ S, a ≠ b ∧ actN G A c t = {a, b} := by
    intro t ht
    rw [hEdef, mem_biUnion] at ht
    obtain ⟨r, hr, htr⟩ := ht
    rw [houtdef, mem_filter] at htr
    have hout := htr.2
    have hrR := mem_reachF.1 hr
    obtain ⟨hrr, _, _⟩ := D.reach hR₀ hrR
    have hrN : r ∈ N G A t := mem_N_of_adj hout.sep_adj.symm hrr.1
    obtain ⟨w, hwr, hN⟩ := hout.sep_isTerminal.sep_N_eq_pair D.hG hrN
    by_cases hst : IsStop G A (actI G A T' c) ↑({v} : Finset V) t r
    · rcases D.stop_cases hR₀ hst with ⟨_, h2, h3, _⟩ | ⟨h1, w', hw'r, hN', hw', _, hwa⟩
      · exfalso
        rcases h2 with rfl | rfl
        · exact hrx h3
        · exact hry h3
      · have hww : w' = w := by
          have : w' ∈ N G A t := by rw [hN']; simp
          rw [hN] at this
          simp only [mem_insert, mem_singleton] at this
          rcases this with h | h
          · exact absurd h hw'r
          · exact h
        subst hww
        refine ⟨actAt_subset h1, r, hRS r hr, w', ?_, hwr.symm,
          D.actN_eq_of_pair (actAt_subset h1) hN h1 hwa⟩
        rcases hw' with rfl | rfl
        · exact hxS
        · exact hyS
    · have hcond : IsRigid G A w ∧ actI G A T' c t r ∧ actI G A T' c t w := by
        by_contra h
        apply hst
        refine ⟨hrR, hout, w, by rw [hN]; simp, hwr, ?_⟩
        tauto
      obtain ⟨hwr', h1, h2⟩ := hcond
      have hwR : w ∈ R := mem_reachF.2
        (PropReach.step hrR hout (by rw [hN]; simp) hwr hwr' h1 h2)
      exact ⟨actAt_subset h1, r, hRS r hr, w, hRS w hwR, hwr.symm,
        D.actN_eq_of_pair (actAt_subset h1) hN h1 h2⟩
  have hSA : S ⊆ A := by
    intro a ha
    rw [hSdef, mem_insert, mem_insert] at ha
    rcases ha with rfl | rfl | ha
    · exact D.hx
    · exact D.hy
    · exact (D.reach hR₀ (mem_reachF.1 ha)).1.1
  have hf := D.forest S E true hSA ⟨x, hxS⟩ hEdge (fun _ => ⟨hxS, hyS⟩) ?_ ?_
  · simp only [if_true] at hf
    have hEc : 2 * R.card ≤ E.card := by
      rw [hEdef, card_biUnion]
      · calc 2 * R.card = ∑ r ∈ R, 2 := by rw [sum_const, smul_eq_mul, mul_comm]
          _ ≤ ∑ r ∈ R, (out r).card := sum_le_sum fun r hr => by
              obtain ⟨t, t', htt', h1, h2⟩ :=
                exists_two_outgoing D.hG (D.reach hR₀ (mem_reachF.1 hr)).2.2
              have hsub : ({t, t'} : Finset V) ⊆ out r := by
                intro s hs
                simp only [mem_insert, mem_singleton] at hs
                rw [houtdef, mem_filter, mem_neighborFinset]
                rcases hs with rfl | rfl
                · exact ⟨h1.sep_adj, h1⟩
                · exact ⟨h2.sep_adj, h2⟩
              have := card_le_card hsub
              rwa [card_pair htt'] at this
      · intro r hr r' hr' hne
        simp only [Function.onFun]
        rw [Finset.disjoint_left]
        intro t h1 h2
        rw [houtdef, mem_filter] at h1 h2
        exact hne (D.outgoing_unique hR₀ (mem_reachF.1 hr) (mem_reachF.1 hr') h1.2 h2.2)
    have hSc : S.card ≤ R.card + 2 := by
      rw [hSdef]
      have h1 := card_insert_le x (insert y R)
      have h2 := card_insert_le y R
      omega
    have hR1 : 1 ≤ R.card := card_pos.2 ⟨v, hvR⟩
    omega
  · intro a ha _
    rw [hSdef, mem_insert, mem_insert] at ha
    rcases ha with rfl | rfl | ha
    · rw [if_pos (Or.inl rfl), ((D.act_xy (Or.inl rfl)).2 hrx).1]
    · rw [if_pos (Or.inr rfl), ((D.act_xy (Or.inr rfl)).2 hry).1]
    · obtain ⟨h1, h2⟩ := hRxy a ha
      obtain ⟨hr, hact, _⟩ := D.reach hR₀ (mem_reachF.1 ha)
      rw [if_neg (by tauto), D.card3_of_ne hr.1 h1 h2 hact]
  · intro _ _ _ _ t ht hxa hya
    exact hnc t (adj_of_mem_N (actN_subset hxa)).symm (adj_of_mem_N (actN_subset hya)).symm
      (mem_Tset.1 (D.hT ht))

/-- Case 3, `x` and `y` with a common neighbour `t₀` in `T`. -/
theorem case3b (hrx : ¬ IsRigid G A x) (hry : ¬ IsRigid G A y) {t₀ : V}
    (h0x : G.Adj x t₀) (h0y : G.Adj y t₀) (h0T : InT G A t₀) {g : V}
    (hg : IsFull G A T' c g) : False := by
  have hx2 := (D.act_xy (Or.inl rfl)).2 hrx
  have hy2 := (D.act_xy (Or.inr rfl)).2 hry
  have h0ax : t₀ ∈ actAt G A T' c x := hx2.2.2 t₀ h0x h0T
  have h0ay : t₀ ∈ actAt G A T' c y := hy2.2.2 t₀ h0y h0T
  have h0T' : t₀ ∈ T' := actAt_subset h0ax
  obtain ⟨fx, hfx0, hfx⟩ := eq_pair_of_card_two_of_mem hx2.1 h0ax
  obtain ⟨fy, hfy0, hfy⟩ := eq_pair_of_card_two_of_mem hy2.1 h0ay
  have hfxa : fx ∈ actAt G A T' c x := by rw [hfx]; simp
  have hfya : fy ∈ actAt G A T' c y := by rw [hfy]; simp
  have hadj : ∀ {a s : V}, s ∈ actAt G A T' c a → G.Adj a s := fun h =>
    (mem_neighborFinset _ _ _).1 (actAt_subset_nbrs h)
  have hfxy : fx ≠ fy := by
    intro h
    have hb : G.Adj y fx := h ▸ hadj hfya
    exact hfx0 (D.hG.common_neighbour_unique D.hxy (hadj hfxa) hb h0x h0y)
  have hx0N : x ∈ N G A t₀ := mem_N_of_adj h0x.symm D.hx
  have hy0N : y ∈ N G A t₀ := mem_N_of_adj h0y.symm D.hy
  -- the terminals of stops
  have hstop : ∀ {R₀ : Finset V},
      (∀ v ∈ R₀, IsSource G A v ∧ (actAt G A T' c v).Nonempty) →
      ∀ p ∈ stopF G A T' c R₀, p.1 ∈ actAt G A T' c p.2 ∧
        ((p.1 = fx ∧ N G A p.1 = {p.2, x}) ∨ (p.1 = fy ∧ N G A p.1 = {p.2, y})) := by
    intro R₀ hR₀ p hp
    have hp2r := (D.reach hR₀ (mem_stopF.1 hp).1).1
    rcases D.stop_cases hR₀ (mem_stopF.1 hp) with ⟨_, h2, h3, _⟩ | ⟨h1, w, _, hN, hw, _, hwa⟩
    · exfalso
      rcases h2 with h2 | h2
      · exact hrx (h2 ▸ h3)
      · exact hry (h2 ▸ h3)
    · refine ⟨h1, ?_⟩
      rcases hw with rfl | rfl
      · left
        rw [hfx, mem_insert, mem_singleton] at hwa
        rcases hwa with h | h
        · exfalso
          have : y ∈ N G A p.1 := h ▸ hy0N
          rw [hN] at this
          simp only [mem_insert, mem_singleton] at this
          rcases this with h' | h'
          · exact hry (h' ▸ hp2r)
          · exact D.hxy h'.symm
        · exact ⟨h, hN⟩
      · right
        rw [hfy, mem_insert, mem_singleton] at hwa
        rcases hwa with h | h
        · exfalso
          have : x ∈ N G A p.1 := h ▸ hx0N
          rw [hN] at this
          simp only [mem_insert, mem_singleton] at this
          rcases this with h' | h'
          · exact hrx (h' ▸ hp2r)
          · exact D.hxy h'
        · exact ⟨h, hN⟩
  have hbound : ∀ {R₀ : Finset V},
      (∀ v ∈ R₀, IsSource G A v ∧ (actAt G A T' c v).Nonempty) →
      (stopF G A T' c R₀).card ≤ 2 := by
    intro R₀ hR₀
    calc _ ≤ ({fx, fy} : Finset V).card := by
          apply card_le_card_of_injOn Prod.fst _ (D.stop_inj hR₀)
          intro p hp
          rcases (hstop hR₀ p (mem_coe.1 hp)).2 with h | h
          · rw [mem_coe, h.1]; simp
          · rw [mem_coe, h.1]; simp
      _ = 2 := card_pair hfxy
  by_cases hA' : ∃ g', IsFull G A T' c g' ∧ g' ≠ t₀
  · obtain ⟨g', hg', hg't⟩ := hA'
    have hsrc : ∀ {g''}, IsFull G A T' c g'' → g'' ≠ t₀ → ∃ v ∈ N G A g'', IsSource G A v := by
      intro g'' hg'' hne
      refine D.full_source hg'' (fun h => hne ?_)
      exact D.hG.common_neighbour_unique D.hxy (adj_of_mem_N h.1).symm
        (adj_of_mem_N h.2.1).symm h0x h0y
    obtain ⟨v, hvN, hvs⟩ := hsrc hg' hg't
    have hR₀ : ∀ w ∈ ({v} : Finset V), IsSource G A w ∧ (actAt G A T' c w).Nonempty := by
      intro w hw
      rw [mem_singleton] at hw
      subst hw
      exact ⟨hvs, ⟨g', D.full_active hg' hvN⟩⟩
    have heq := D.stops_eq (R₀ := {v}) (fun w hw => (hR₀ w hw).1)
    rw [card_singleton] at heq
    have hb := hbound hR₀
    set R := reachF G A T' c {v} with hRdef
    have hvR : v ∈ R := subset_reachF (mem_singleton_self v)
    have hRc : R.card = 1 := by have := card_pos.2 ⟨v, hvR⟩; omega
    have hReq : R = {v} := eq_singleton_of_card_one_mem hRc hvR
    have hst2 : (stopF G A T' c {v}).card = 2 := by omega
    have huniq : ∀ g'', IsFull G A T' c g'' → g'' ≠ t₀ → g'' = g' := by
      intro g'' hg'' hne
      by_contra hne'
      obtain ⟨v', hv'N, hv's⟩ := hsrc hg'' hne
      have hvv' : v ≠ v' := by
        rintro rfl
        exact hne' (hvs.sep_isolate_unique (adj_of_mem_N hv'N).symm hg''.2.1
          (adj_of_mem_N hvN).symm hg'.2.1)
      have hR₀' : ∀ w ∈ ({v, v'} : Finset V), IsSource G A w ∧ (actAt G A T' c w).Nonempty := by
        intro w hw
        simp only [mem_insert, mem_singleton] at hw
        rcases hw with rfl | rfl
        · exact ⟨hvs, ⟨g', D.full_active hg' hvN⟩⟩
        · exact ⟨hv's, ⟨g'', D.full_active hg'' hv'N⟩⟩
      have heq' := D.stops_eq (R₀ := {v, v'}) (fun w hw => (hR₀' w hw).1)
      have hb' := hbound hR₀'
      have hsub := card_le_card (subset_reachF (G := G) (A := A) (T' := T') (c := c)
        (R₀ := {v, v'}))
      rw [card_pair hvv'] at heq' hsub
      omega
    -- both `fx` and `fy` are terminals of stops at `v`
    have himg : (stopF G A T' c {v}).image Prod.fst = {fx, fy} := by
      refine eq_of_subset_of_card_le ?_ ?_
      · intro s hs
        rw [mem_image] at hs
        obtain ⟨p, hp, rfl⟩ := hs
        rcases (hstop hR₀ p hp).2 with h | h
        · rw [h.1]; simp
        · rw [h.1]; simp
      · rw [card_image_of_injOn (D.stop_inj hR₀), hst2, card_pair hfxy]
    have hstv : ∀ p ∈ stopF G A T' c {v}, p.2 = v := by
      intro p hp
      have := mem_reachF.2 (mem_stopF.1 hp).1
      rw [← hRdef, hReq, mem_singleton] at this
      exact this
    have hfxs : fx ∈ actAt G A T' c v ∧ N G A fx = {v, x} := by
      have : fx ∈ (stopF G A T' c {v}).image Prod.fst := by rw [himg]; simp
      rw [mem_image] at this
      obtain ⟨p, hp, hpf⟩ := this
      have h := hstop hR₀ p hp
      rw [hstv p hp, hpf] at h
      rcases h.2 with h' | h'
      · exact ⟨h.1, h'.2⟩
      · exact absurd h'.1 hfxy
    have hfys : fy ∈ actAt G A T' c v ∧ N G A fy = {v, y} := by
      have : fy ∈ (stopF G A T' c {v}).image Prod.fst := by rw [himg]; simp
      rw [mem_image] at this
      obtain ⟨p, hp, hpf⟩ := this
      have h := hstop hR₀ p hp
      rw [hstv p hp, hpf] at h
      rcases h.2 with h' | h'
      · exact absurd h'.1.symm hfxy
      · exact ⟨h.1, h'.2⟩
    have hvx : v ≠ x := fun h => hrx (h ▸ hvs.sep_isRigid)
    have hvy : v ≠ y := fun h => hry (h ▸ hvs.sep_isRigid)
    have hg'fx : g' ≠ fx := ne_of_card_N_ne (by
      rw [D.full_N_card hg', D.N_card_of_pair hvx hfxs.2]; omega)
    have hg'fy : g' ≠ fy := ne_of_card_N_ne (by
      rw [D.full_N_card hg', D.N_card_of_pair hvy hfys.2]; omega)
    have hav : actAt G A T' c v ⊆ {g', fx, fy} := by
      have hsub : ({g', fx, fy} : Finset V) ⊆ actAt G A T' c v := by
        intro s hs
        simp only [mem_insert, mem_singleton] at hs
        rcases hs with rfl | rfl | rfl
        · exact D.full_active hg' hvN
        · exact hfxs.1
        · exact hfys.1
      have hc : ({g', fx, fy} : Finset V).card = 3 := by
        rw [card_insert_of_notMem (by simp [hg'fx, hg'fy]), card_pair hfxy]
      rw [← eq_of_subset_of_card_le hsub (by
        rw [hc, D.card3_of_ne (mem_A_of_mem_N hvN) hvx hvy ⟨g', D.full_active hg' hvN⟩])]
    have hxg : x ∉ N G A g' := fun h => hg'fx (eq_of_two_common D.hG hvx hvN
      (by rw [hfxs.2]; simp) h (by rw [hfxs.2]; simp))
    have hyg : y ∉ N G A g' := fun h => hg'fy (eq_of_two_common D.hG hvy hvN
      (by rw [hfys.2]; simp) h (by rw [hfys.2]; simp))
    set S := actSet G A T' c \ {v, x, y} with hSdef
    have hmemS : ∀ a, a ∈ S ↔ a ∈ A ∧ (actAt G A T' c a).Nonempty ∧
        a ∉ ({v, x, y} : Finset V) := fun a => D.mem_actSet_sdiff
    have hvS : v ∉ S := fun h => ((hmemS v).1 h).2.2 (by simp)
    have hxS : x ∉ S := fun h => ((hmemS x).1 h).2.2 (by simp)
    have hyS : y ∉ S := fun h => ((hmemS y).1 h).2.2 (by simp)
    have hgS : (N G A g').erase v ⊆ S := by
      intro a ha
      rw [mem_erase] at ha
      refine (hmemS a).2 ⟨mem_A_of_mem_N ha.2, ⟨g', D.full_active hg' ha.2⟩, ?_⟩
      simp only [mem_insert, mem_singleton, not_or]
      exact ⟨ha.1, fun h => hxg (h ▸ ha.2), fun h => hyg (h ▸ ha.2)⟩
    have hgcard : ((N G A g').erase v).card = 2 := by
      rw [card_erase_of_mem hvN, D.full_N_card hg']
    have hSne : S.Nonempty := by
      obtain ⟨a, ha⟩ := card_pos.1 (by rw [hgcard]; omega : 0 < ((N G A g').erase v).card)
      exact ⟨a, hgS ha⟩
    have hKI := D.KI0 S (fun a ha => ((hmemS a).1 ha).1) hSne
      (fun a ha => ((hmemS a).1 ha).2.1) hxS hyS
    have hb3 : bdry G A T' c S ≤ 3 := by
      refine (bdry_le T' c S {g', t₀} ?_).trans ?_
      · intro t' ht' hne hnot
        rcases D.label ht' with h | h | h
        · rw [h, empty_inter] at hne; exact absurd hne (by simp)
        · have : ¬ actN G A c t' ⊆ S := fun h' => hnot ⟨h, h'⟩
          obtain ⟨b, hb, hbS⟩ := not_subset.1 this
          have hbact := D.mem_actSet_of_actN ht' hb
          have hbX : b = v ∨ b = x ∨ b = y := by
            by_contra hbX
            refine hbS ((hmemS b).2 ⟨(mem_actSet.1 hbact).1, (mem_actSet.1 hbact).2, ?_⟩)
            simpa using hbX
          have hbt : t' ∈ actAt G A T' c b := (mem_actAt_iff ht').2 hb
          rcases hbX with rfl | rfl | rfl
          · have := hav hbt
            simp only [mem_insert, mem_singleton] at this
            rcases this with rfl | rfl | rfl
            · simp
            · exact absurd hne (actN_inter_empty_of_N_pair hfxs.2 hvS hxS)
            · exact absurd hne (actN_inter_empty_of_N_pair hfys.2 hvS hyS)
          · rw [hfx, mem_insert, mem_singleton] at hbt
            rcases hbt with rfl | rfl
            · simp
            · exact absurd hne (actN_inter_empty_of_N_pair hfxs.2 hvS hxS)
          · rw [hfy, mem_insert, mem_singleton] at hbt
            rcases hbt with rfl | rfl
            · simp
            · exact absurd hne (actN_inter_empty_of_N_pair hfys.2 hvS hyS)
        · by_cases ht0 : t' = t₀
          · rw [ht0]; simp
          · rw [huniq t' h ht0]; simp
      · rw [sum_pair hg't]
        have h1 := D.card_actN_inter_le (c := c) hvN hvS
        rw [D.full_N_card hg'] at h1
        have h2 : (actN G A c t₀ ∩ S).card ≤ 1 := by
          have hsub : actN G A c t₀ ∩ S ⊆ ((N G A t₀).erase x).erase y := by
            intro a ha
            rw [mem_inter] at ha
            refine mem_erase.2 ⟨fun h => hyS (h ▸ ha.2),
              mem_erase.2 ⟨fun h => hxS (h ▸ ha.2), actN_subset ha.1⟩⟩
          have := card_le_card hsub
          rw [card_erase_of_mem (mem_erase.2 ⟨D.hxy.symm, hy0N⟩), card_erase_of_mem hx0N] at this
          have := card_N_le_three (A := A) D.hG t₀
          omega
        omega
    have hS2 : 2 ≤ S.card := by rw [← hgcard]; exact card_le_card hgS
    omega
  · push_neg at hA'
    have hgt : g = t₀ := hA' g hg
    subst hgt
    set S := actSet G A T' c with hSdef
    have hNS : N G A g ⊆ S := fun a ha =>
      mem_actSet.2 ⟨mem_A_of_mem_N ha, ⟨g, D.full_active hg ha⟩⟩
    have hxS : x ∈ S := mem_actSet.2 ⟨D.hx, D.x_active⟩
    have hdeg : ∀ (E : Finset V), E ⊆ edgesIn G A T' c S →
        (E.filter (fun t => x ∈ actN G A c t)).card ≤ 1 := by
      intro E hE
      rw [card_le_one]
      intro a ha b hb
      rw [mem_filter] at ha hb
      have hae := hE ha.1
      have hbe := hE hb.1
      rw [edgesIn, mem_filter] at hae hbe
      have h1 : a ∈ actAt G A T' c x := (mem_actAt_iff hae.1).2 ha.2
      have h2 : b ∈ actAt G A T' c x := (mem_actAt_iff hbe.1).2 hb.2
      rw [hfx, mem_insert, mem_singleton] at h1 h2
      have hna : a ≠ g := fun h => by
        have := hae.2.1; rw [h, D.full_card hg] at this; omega
      have hnb : b ≠ g := fun h => by
        have := hbe.2.1; rw [h, D.full_card hg] at this; omega
      rcases h1 with h1 | h1
      · exact absurd h1 hna
      rcases h2 with h2 | h2
      · exact absurd h2 hnb
      rw [h1, h2]
    have hKI := D.KI S (filter_subset _ _) ⟨x, hxS⟩ (fun a ha => (mem_actSet.1 ha).2)
      (fun a _ h => by
        rcases h with rfl | rfl
        · exact hx2.1
        · exact hy2.1)
      (fun _ _ h2 => by
        have := hdeg (edgesIn G A T' c S) (subset_refl _)
        unfold sdeg at h2
        simp only [Bool.false_eq_true, false_and, if_false, add_zero] at h2
        omega)
    have hf2 : (S.filter (fun a => a = x ∨ a = y)).card ≤ 2 := by
      refine (card_le_card (s := S.filter (fun a => a = x ∨ a = y)) (t := {x, y}) ?_).trans
        (card_le_two)
      intro a ha
      rw [mem_filter] at ha
      rcases ha.2 with rfl | rfl <;> simp
    have hb3 : bdry G A T' c S ≤ 3 := by
      refine (bdry_le T' c S {g} ?_).trans ?_
      · intro t' ht' hne hnot
        rcases D.label ht' with h | h | h
        · rw [h, empty_inter] at hne; exact absurd hne (by simp)
        · exfalso
          apply hnot
          refine ⟨h, fun a ha => D.mem_actSet_of_actN ht' ha⟩
        · rw [hA' t' h]; simp
      · rw [sum_singleton]
        have := card_le_card (inter_subset_left : actN G A c g ∩ S ⊆ actN G A c g)
        rw [D.full_card hg] at this
        exact this
    have hSeq : S = N G A g := by
      refine (eq_of_subset_of_card_le hNS ?_).symm
      rw [D.full_N_card hg]; omega
    -- the label `fx`
    have hfxT : fx ∈ T' := actAt_subset hfxa
    have hxfx : x ∈ actN G A c fx := (mem_actAt_iff hfxT).1 hfxa
    have hfx2 : (actN G A c fx).card = 2 :=
      D.edge_of_not_full hfxT ⟨x, hxfx⟩ (fun h => hfx0 (hA' fx h))
    obtain ⟨b, hbx, hfxN⟩ := eq_pair_of_card_two_of_mem hfx2 hxfx
    have hb : b ∈ actN G A c fx := by rw [hfxN]; simp
    have hbS : b ∈ S := D.mem_actSet_of_actN hfxT hb
    rw [hSeq] at hbS
    exact hfx0 (eq_of_two_common D.hG hbx.symm (actN_subset hxfx) hx0N (actN_subset hb) hbS)

/-! ### There is no full isolate -/

theorem no_full {g : V} (hg : IsFull G A T' c g) : False := by
  by_cases hrx : IsRigid G A x <;> by_cases hry : IsRigid G A y
  · exact D.case1 hrx hry hg
  · exact D.case2 hrx hry hg
  · exact D.swap.case2 hry hrx hg
  · by_cases hc : ∃ t, G.Adj x t ∧ G.Adj y t ∧ InT G A t
    · obtain ⟨t, h1, h2, h3⟩ := hc
      exact D.case3b hrx hry h1 h2 h3 hg
    · push_neg at hc
      exact D.case3a hrx hry (fun t h1 h2 h3 => hc t h1 h2 h3) hg

/-- (13): every active label in `T'` is an edge label. -/
theorem only_edges {t : V} (ht : t ∈ T') (hne : (actN G A c t).Nonempty) :
    (actN G A c t).card = 2 :=
  D.edge_of_not_full ht hne (fun h => D.no_full h)

end SepData

end SepCore3

end FaithfulUnitDistance.Sep
