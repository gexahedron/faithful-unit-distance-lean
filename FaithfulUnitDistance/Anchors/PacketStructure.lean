module

public import FaithfulUnitDistance.Anchors.Exchange

@[expose] public section

/-!
# The structure of a packet (Lemma 3.10 of the paper)

We follow the proof of the paper. First no anchor of a packet `Q` is a relay: otherwise
propagation (Lemma 3.4) from that relay with all incidences active stays inside `Q` and has no
stops (`IsPacket.not_isRelay`). If some site is an isolate and some site is a terminal, an anchor
of `Q` sees both, and Lemma 3.3 (b) makes another anchor of `Q` a relay. If all sites are
terminals, Lemma 3.3 (a) at `t_ab` pairs the mates as claimed.

The facts on packets used throughout: the three neighbours of an anchor of `Q` are the sites
`t_ab` (`IsPacket.exists_site_of_adj`), a site has no third anchor in `Q`
(`IsPacket.eq_or_eq_of_site`), and sites of different pairs are different.
-/

namespace FaithfulUnitDistance

open SimpleGraph Finset

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
  {A : Finset V}

omit [Fintype V] in
/-- The three other members of a four-element set. -/
theorem exists_three_others {Q : Finset V} (hQ : Q.card = 4) {a : V} (ha : a ∈ Q) :
    ∃ b c d, b ∈ Q ∧ c ∈ Q ∧ d ∈ Q ∧ a ≠ b ∧ a ≠ c ∧ a ≠ d ∧ b ≠ c ∧ b ≠ d ∧ c ≠ d ∧
      ∀ e ∈ Q, e = a ∨ e = b ∨ e = c ∨ e = d := by
  have h3 : (Q.erase a).card = 3 := by rw [Finset.card_erase_of_mem ha, hQ]
  obtain ⟨b, c, d, hbc, hbd, hcd, he⟩ := Finset.card_eq_three.1 h3
  have hb : b ∈ Q.erase a := by rw [he]; simp
  have hc : c ∈ Q.erase a := by rw [he]; simp
  have hd : d ∈ Q.erase a := by rw [he]; simp
  rw [Finset.mem_erase] at hb hc hd
  refine ⟨b, c, d, hb.2, hc.2, hd.2, Ne.symm hb.1, Ne.symm hc.1, Ne.symm hd.1, hbc, hbd, hcd, ?_⟩
  intro e heQ
  by_cases hea : e = a
  · exact Or.inl hea
  have : e ∈ Q.erase a := Finset.mem_erase.2 ⟨hea, heQ⟩
  rw [he] at this
  simp only [Finset.mem_insert, Finset.mem_singleton] at this
  tauto

namespace IsPacket

variable {Q : Finset V}

omit [Fintype V] [DecidableRel G.Adj] in
/-- A site of a pair of anchors of `Q` is adjacent to no third anchor of `Q`. -/
theorem eq_or_eq_of_site (hQ : IsPacket G A Q) {a b c t : V} (ha : a ∈ Q) (hb : b ∈ Q)
    (hc : c ∈ Q) (hab : a ≠ b) (hat : G.Adj a t) (hbt : G.Adj b t) (hct : G.Adj c t) :
    c = a ∨ c = b := by
  by_contra h
  push Not at h
  have := hQ.distinct a ha b hb a ha c hc t hab (Ne.symm h.1) hat hbt hat hct
  have hb' : b ∈ ({a, c} : Finset V) := by rw [← this]; simp
  simp only [Finset.mem_insert, Finset.mem_singleton] at hb'
  rcases hb' with h' | h'
  · exact hab h'.symm
  · exact h.2 h'.symm

/-- Every neighbour of an anchor `a ∈ Q` is the site of `a` and another anchor of `Q`. -/
theorem exists_site_of_adj (hG : IsCubicGirthFive G) (hQ : IsPacket G A Q) {a w : V}
    (ha : a ∈ Q) (hw : G.Adj a w) : ∃ b ∈ Q, b ≠ a ∧ G.Adj b w := by
  obtain ⟨b, c, d, hb, hc, hd, hab, hac, had, hbc, hbd, hcd, -⟩ :=
    exists_three_others hQ.card ha
  obtain ⟨t₁, h₁a, h₁b⟩ := hQ.site a ha b hb hab
  obtain ⟨t₂, h₂a, h₂c⟩ := hQ.site a ha c hc hac
  obtain ⟨t₃, h₃a, h₃d⟩ := hQ.site a ha d hd had
  have h12 : t₁ ≠ t₂ := fun h => by
    rcases hQ.eq_or_eq_of_site ha hb hc hab h₁a h₁b (h ▸ h₂c) with h' | h'
    · exact hac h'.symm
    · exact hbc h'.symm
  have h13 : t₁ ≠ t₃ := fun h => by
    rcases hQ.eq_or_eq_of_site ha hb hd hab h₁a h₁b (h ▸ h₃d) with h' | h'
    · exact had h'.symm
    · exact hbd h'.symm
  have h23 : t₂ ≠ t₃ := fun h => by
    rcases hQ.eq_or_eq_of_site ha hc hd hac h₂a h₂c (h ▸ h₃d) with h' | h'
    · exact had h'.symm
    · exact hcd h'.symm
  rcases eq_of_three_nbrs hG.cubic h₁a h₂a h₃a h12 h13 h23 hw with h | h | h
  · exact ⟨b, hb, Ne.symm hab, h ▸ h₁b⟩
  · exact ⟨c, hc, Ne.symm hac, h ▸ h₂c⟩
  · exact ⟨d, hd, Ne.symm had, h ▸ h₃d⟩

end IsPacket

/-- The sites of a packet are in `T`, and the anchors of a packet are rigid. -/
theorem IsPacket.inT_site (hG : IsCubicGirthFive G) (hA : IsMinimumSet G A) {Q : Finset V}
    (hQ : IsPacket G A Q) {a b t : V} (ha : a ∈ Q) (hb : b ∈ Q) (hab : a ≠ b) (hat : G.Adj a t)
    (hbt : G.Adj b t) : InT G A t :=
  inT_of_two_anchors hG hA.1 (mem_N.2 ⟨hat.symm, hQ.subset ha⟩) (mem_N.2 ⟨hbt.symm, hQ.subset hb⟩)
    hab

theorem IsPacket.isRigid (hG : IsCubicGirthFive G) (hA : IsMinimumSet G A) {Q : Finset V}
    (hQ : IsPacket G A Q) {a : V} (ha : a ∈ Q) : IsRigid G A a := by
  refine ⟨hQ.subset ha, fun w hw => ?_⟩
  obtain ⟨b, hb, hba, hbw⟩ := hQ.exists_site_of_adj hG ha hw
  exact hQ.inT_site hG hA ha hb (Ne.symm hba) hw hbw

namespace IsPacket

variable {Q : Finset V}

/-- The anchors of a terminal site `t` of the pair `a, b` are `a` and `b`. -/
theorem N_eq_of_isTerminal (hG : IsCubicGirthFive G) (hQ : IsPacket G A Q) {a b t : V}
    (ha : a ∈ Q) (hb : b ∈ Q) (hab : a ≠ b) (hat : G.Adj a t) (hbt : G.Adj b t)
    (ht : IsTerminal G A t) : N G A t = {a, b} :=
  N_eq_pair hG ht (mem_N.2 ⟨hat.symm, hQ.subset ha⟩) (mem_N.2 ⟨hbt.symm, hQ.subset hb⟩) hab

/-- No anchor of a packet is a relay. -/
theorem not_isRelay (hG : IsCubicGirthFive G) (hA : IsMinimumSet G A) (hQ : IsPacket G A Q)
    {y : V} (hy : y ∈ Q) : ¬ IsRelay G A y := by
  intro hrel
  let I : V → V → Prop := fun _ _ => True
  have hR₀ : ∀ v ∈ ({y} : Set V), IsSource G A v ∨ IsRelay G A v := by
    intro v hv
    rw [Set.mem_singleton_iff] at hv
    exact Or.inr (hv ▸ hrel)
  -- the anchor across an outgoing terminal of an anchor of `Q` is in `Q`
  have hacross : ∀ v t w, v ∈ Q → IsOutgoing G A v t → w ∈ N G A t → w ≠ v → w ∈ Q := by
    intro v t w hv ht hw hwv
    obtain ⟨b, hb, hbv, hbt⟩ := hQ.exists_site_of_adj hG hv ht.1
    have hN := hQ.N_eq_of_isTerminal hG hv hb (Ne.symm hbv) ht.1 hbt ht.2.1
    rw [hN] at hw
    simp only [Finset.mem_insert, Finset.mem_singleton] at hw
    rcases hw with rfl | rfl
    · exact absurd rfl hwv
    · exact hb
  have hRQ : ∀ v, PropReach G A I {y} v → v ∈ Q := by
    intro v hv
    induction hv with
    | base h =>
      rw [Set.mem_singleton_iff] at h
      exact h ▸ hy
    | step _ ht hw hwv _ _ _ ih => exact hacross _ _ _ ih ht hw hwv
  have hS : {p : V × V | IsStop G A I {y} p.1 p.2} = ∅ := by
    ext p
    simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
    rintro ⟨hv, ht, w, hw, hwv, hbad⟩
    have hwQ := hacross _ _ _ (hRQ _ hv) ht hw hwv
    rcases hbad with h | h | h
    · exact h (hQ.isRigid hG hA hwQ)
    · exact h trivial
    · exact h trivial
  have hcard := propagation_card hG hA I hR₀
  rw [hS, Set.ncard_empty] at hcard
  have hpos : 0 < {v | PropReach G A I {y} v}.ncard :=
    (Set.ncard_pos (Set.toFinite _)).2 ⟨y, PropReach.base (Set.mem_singleton y)⟩
  omega

/-- An anchor of a packet is not adjacent to both an isolate and a terminal site. -/
theorem not_isolate_and_terminal (hG : IsCubicGirthFive G) (hA : IsMinimumSet G A)
    (hQ : IsPacket G A Q) {x y t w : V} (hx : x ∈ Q) (hy : y ∈ Q) (hxy : x ≠ y)
    (hxt : G.Adj x t) (hyt : G.Adj y t) (ht : IsTerminal G A t) (hxw : G.Adj x w)
    (hw : IsIsolate G A w) : False := by
  have hN := hQ.N_eq_of_isTerminal hG hx hy hxy hxt hyt ht
  have := locks_b hG hA ht hxy hN (hQ.isRigid hG hA hx) (hQ.isRigid hG hA hy)
    (Or.inl ⟨w, hxw, hw⟩)
  exact hQ.not_isRelay hG hA hy this.1

end IsPacket

/-- **Lemma 3.10.** Either the six sites of a packet are isolates, or they are terminals and
`t_ab`, `t_cd` are mates whenever `Q = {a, b, c, d}`. -/
theorem IsPacket.structure (hG : IsCubicGirthFive G) (hA : IsMinimumSet G A) {Q : Finset V}
    (hQ : IsPacket G A Q) :
    (∀ a ∈ Q, ∀ b ∈ Q, a ≠ b → ∀ t, G.Adj a t → G.Adj b t → IsIsolate G A t) ∨
    ((∀ a ∈ Q, ∀ b ∈ Q, a ≠ b → ∀ t, G.Adj a t → G.Adj b t → IsTerminal G A t) ∧
      ∀ a ∈ Q, ∀ b ∈ Q, ∀ c ∈ Q, ∀ d ∈ Q, a ≠ b → a ≠ c → a ≠ d → b ≠ c → b ≠ d → c ≠ d →
        ∀ t t', G.Adj a t → G.Adj b t → G.Adj c t' → G.Adj d t' → AreMates G A t t') := by
  have htype : ∀ a ∈ Q, ∀ b ∈ Q, a ≠ b → ∀ t, G.Adj a t → G.Adj b t →
      IsTerminal G A t ∨ IsIsolate G A t := fun a ha b hb hab t hat hbt =>
    (hQ.inT_site hG hA ha hb hab hat hbt).isTerminal_or_isIsolate
  by_cases hiso : ∀ a ∈ Q, ∀ b ∈ Q, a ≠ b → ∀ t, G.Adj a t → G.Adj b t → IsIsolate G A t
  · exact Or.inl hiso
  right
  push Not at hiso
  obtain ⟨a, ha, b, hb, hab, s, has, hbs, hs⟩ := hiso
  have hsT : IsTerminal G A s := (htype a ha b hb hab s has hbs).resolve_right hs
  -- all sites are terminals
  have hterm : ∀ c ∈ Q, ∀ d ∈ Q, c ≠ d → ∀ t, G.Adj c t → G.Adj d t → IsTerminal G A t := by
    intro c hc d hd hcd t hct hdt
    rcases htype c hc d hd hcd t hct hdt with h | hti
    · exact h
    exfalso
    -- the terminal `s` of the pair `a, b` and the isolate `t` of the pair `c, d`
    by_cases hca : c = a
    · subst hca
      exact hQ.not_isolate_and_terminal hG hA hc hb hab has hbs hsT hct hti
    by_cases hcb : c = b
    · subst hcb
      exact hQ.not_isolate_and_terminal hG hA hc ha (Ne.symm hab) hbs has hsT hct hti
    -- `c ∉ {a, b}`: look at the site of `a, c`
    obtain ⟨u, hau, hcu⟩ := hQ.site a ha c hc (Ne.symm hca)
    rcases htype a ha c hc (Ne.symm hca) u hau hcu with hu | hu
    · exact hQ.not_isolate_and_terminal hG hA hc ha hca hcu hau hu hct hti
    · exact hQ.not_isolate_and_terminal hG hA ha hb hab has hbs hsT hau hu
  refine ⟨hterm, ?_⟩
  -- the mates: Lemma 3.3 (a) at the site of `p, q`
  have hclaim : ∀ p ∈ Q, ∀ q ∈ Q, ∀ r ∈ Q, ∀ s ∈ Q, p ≠ q → p ≠ r → p ≠ s → q ≠ r → q ≠ s →
      r ≠ s → ∀ u u', G.Adj p u → G.Adj r u → G.Adj q u' → G.Adj s u' → AreMates G A u u' := by
    intro p hp q hq r hr s hs hpq hpr hps hqr hqs hrs u u' hpu hru hqu' hsu'
    obtain ⟨t₀, hpt₀, hqt₀⟩ := hQ.site p hp q hq hpq
    have ht₀ := hterm p hp q hq hpq t₀ hpt₀ hqt₀
    have hN := hQ.N_eq_of_isTerminal hG hp hq hpq hpt₀ hqt₀ ht₀
    rcases locks_a hG hA ht₀ hpq hN (hQ.isRigid hG hA hp) (hQ.isRigid hG hA hq) with
      (h | h) | ⟨-, -, hmate, -, -, -⟩
    · exact absurd h.1 (hQ.not_isRelay hG hA hp)
    · exact absurd h.1 (hQ.not_isRelay hG hA hq)
    have hut₀ : u ≠ t₀ := by
      intro h
      subst h
      rcases hQ.eq_or_eq_of_site hp hq hr hpq hpu hqt₀ hru with h | h
      · exact hpr h.symm
      · exact hqr h.symm
    obtain ⟨w', hqw', hw't₀, hm⟩ := hmate u hpu hut₀
    obtain ⟨b', hb', hb'q, hb'w'⟩ := hQ.exists_site_of_adj hG hq hqw'
    have hb'p : b' ≠ p := by
      intro h
      subst h
      exact hw't₀ (hG.common_neighbour_unique hpq hb'w' hqw' hpt₀ hqt₀)
    -- `b'` is `r` or `s`
    have hb'rs : b' = r ∨ b' = s := by
      have hmemQ : ∀ e ∈ Q, e = p ∨ e = q ∨ e = r ∨ e = s := by
        intro e he'
        by_contra hne
        push Not at hne
        have h5 := four_le_card_of_mem (s := Q.erase e) (Finset.mem_erase.2 ⟨Ne.symm hne.1, hp⟩)
          (Finset.mem_erase.2 ⟨Ne.symm hne.2.1, hq⟩) (Finset.mem_erase.2 ⟨Ne.symm hne.2.2.1, hr⟩)
          (Finset.mem_erase.2 ⟨Ne.symm hne.2.2.2, hs⟩) hpq hpr hps hqr hqs hrs
        rw [Finset.card_erase_of_mem he', hQ.card] at h5
        omega
      rcases hmemQ b' hb' with h | h | h | h
      · exact absurd h hb'p
      · exact absurd h hb'q
      · exact Or.inl h
      · exact Or.inr h
    rcases hb'rs with h | h
    · -- then `r` would be a relay
      subst h
      exfalso
      refine hQ.not_isRelay hG hA hr ⟨hQ.isRigid hG hA hr, fun w hw => ?_, u, w', hru, hb'w', hm⟩
      obtain ⟨c, hc, hcr, hcw⟩ := hQ.exists_site_of_adj hG hr hw
      exact hterm b' hr c hc (Ne.symm hcr) w hw hcw
    · subst h
      have := hG.common_neighbour_unique hqs hqw' hb'w' hqu' hsu'
      exact this ▸ hm
  intro a ha b hb c hc d hd hab hac had hbc hbd hcd t t' hat hbt hct hdt
  exact hclaim a ha c hc b hb d hd hac hab had (Ne.symm hbc) hcd hbd t t' hat hbt hct hdt

end FaithfulUnitDistance
