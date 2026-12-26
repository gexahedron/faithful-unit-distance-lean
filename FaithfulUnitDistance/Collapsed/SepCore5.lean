module

public import FaithfulUnitDistance.Collapsed.SepCore4

@[expose] public section

/-!
# Theorem 3.10(b): the conclusion

If `x` and `y` are joined by an edge label, the six labels joining the pairs of `M ∪ {x, y}`
form a packet contained in `T'` (`packet`). Otherwise the variation of `n` (`variation`) gives
`n₀ ≠ 0` with all coefficients zero, a contradiction (`core`).

**Deviation from the paper.** "The set of active incidences is the same for almost all `n`" is
made precise by writing the coefficients as `cos ψ • c₁ + sin ψ • c_I`, where `c₁` and `c_I` are
the coefficients for `n = 1` and `n = i`; the generic condition on `ψ` is that every incidence
with `(c₁, c_I) ≠ 0` is active. The vector `n₀` is then `-c_I(e, x) + c₁(e, x) i`.
-/

namespace FaithfulUnitDistance.Sep

open SimpleGraph Finset Complex
open scoped ComplexConjugate

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
  {A : Finset V}

section SepCore5

namespace SepData

variable {T' : Finset V} {u : V → ℂ} {x y : V} {n : ℂ} {c : V → V → ℝ}
variable (D : SepData G A T' u x y n c)
include D

/-- If an edge label joins `x` and `y`, there is a packet containing `x, y`. -/
theorem packet {t₀ : V} (ht₀ : t₀ ∈ T') (h0 : actN G A c t₀ = {x, y}) :
    ∃ Q, IsPacket G A Q ∧ ContainsPacket G T' Q ∧ x ∈ Q ∧ y ∈ Q := by
  have hOE : ∀ t ∈ T', (actN G A c t).Nonempty → (actN G A c t).card = 2 :=
    fun t ht hne => D.only_edges ht hne
  obtain ⟨M, hMdef⟩ : ∃ M, M = actSet G A T' c \ {x, y} := ⟨_, rfl⟩
  have hmemM : ∀ a, a ∈ M ↔ a ∈ A ∧ (actAt G A T' c a).Nonempty ∧ a ≠ x ∧ a ≠ y := by
    intro a; rw [hMdef]; exact D.mem_M
  have hMsub : M ⊆ actSet G A T' c \ {x, y} := by rw [hMdef]
  have hMne : M.Nonempty := by rw [hMdef]; exact D.M_nonempty hOE
  have hcl : IsClosedM G A T' c x y M := by
    intro _ _ _ _ _ _ _ hq; rw [hMdef]; exact hq
  have hxM : x ∉ M := fun h => ((hmemM x).1 h).2.2.1 rfl
  have hyM : y ∉ M := fun h => ((hmemM y).1 h).2.2.2 rfl
  have hKI := D.KI0 M (fun a ha => ((hmemM a).1 ha).1) hMne (fun a ha => ((hmemM a).1 ha).2.1)
    hxM hyM
  have hb := D.bdry_closed hOE hMsub hcl
  have ht₀x : t₀ ∈ actAt G A T' c x := (mem_actAt_iff ht₀).2 (by rw [h0]; simp)
  have ht₀y : t₀ ∈ actAt G A T' c y := (mem_actAt_iff ht₀).2 (by rw [h0]; simp)
  have hnot0 : ∀ w, t₀ ∉ labTo G A T' c w M := by
    intro w h
    rw [labTo, mem_filter] at h
    obtain ⟨a, ha⟩ := h.2.2.2
    rw [mem_inter, h0] at ha
    simp only [mem_insert, mem_singleton] at ha
    rcases ha.1 with rfl | rfl
    · exact hxM ha.2
    · exact hyM ha.2
  have hl : ∀ w, t₀ ∈ actAt G A T' c w → (labTo G A T' c w M).card ≤ 2 := by
    intro w hw
    have hsub : labTo G A T' c w M ⊆ (actAt G A T' c w).erase t₀ := fun t ht =>
      mem_erase.2 ⟨fun h => hnot0 w (h ▸ ht), D.labTo_sub ht⟩
    have := card_le_card hsub
    rw [card_erase_of_mem hw] at this
    have := card_actAt_le (A := A) (F := T') (c := c) (a := w) D.hG
    omega
  have hlx := hl x ht₀x
  have hly := hl y ht₀y
  have hlxM := D.labTo_card_le (Or.inl rfl) hMsub
  have hlyM := D.labTo_card_le (Or.inr rfl) hMsub
  have hMc : M.card = 2 := by omega
  have hLx : (labTo G A T' c x M).card = 2 := by omega
  have hLy : (labTo G A T' c y M).card = 2 := by omega
  have hto : ∀ w, (w = x ∨ w = y) → (labTo G A T' c w M).card = 2 →
      ∀ m ∈ M, ∃ t ∈ T', actN G A c t = {m, w} := by
    intro w hw hc m hm
    by_contra hno
    push_neg at hno
    have hne : ∀ z ∈ M, z ≠ w := fun z hz => by
      obtain ⟨_, _, h1, h2⟩ := (hmemM z).1 hz
      rcases hw with rfl | rfl
      · exact h1
      · exact h2
    have := D.card_labels_le (w := w) (labTo G A T' c w M) (M.erase m)
      (fun t ht => ⟨(mem_filter.1 ht).1, (mem_filter.1 ht).2.2.1⟩)
      (fun p hp => hne p (mem_of_mem_erase hp)) (fun t ht => ?_)
    · rw [card_erase_of_mem hm, hMc] at this; omega
    · rw [labTo, mem_filter] at ht
      obtain ⟨p, hp⟩ := ht.2.2.2
      rw [mem_inter] at hp
      refine ⟨p, mem_erase.2 ⟨fun hpm => ?_, hp.2⟩, hp.1⟩
      rw [hpm] at hp
      apply hno t ht.1
      refine (eq_of_subset_of_card_le (s := {m, w}) ?_ ?_).symm
      · intro a ha
        simp only [mem_insert, mem_singleton] at ha
        rcases ha with rfl | rfl
        · exact hp.1
        · exact ht.2.2.1
      · rw [ht.2.1, card_pair (hne m hm)]
  obtain ⟨p, q, hpq, hMpq⟩ := card_eq_two.1 hMc
  have hpM : p ∈ M := by rw [hMpq]; simp
  have hqM : q ∈ M := by rw [hMpq]; simp
  obtain ⟨_, hpact, hpx, hpy⟩ := (hmemM p).1 hpM
  obtain ⟨_, _, hqx, hqy⟩ := (hmemM q).1 hqM
  obtain ⟨lxp, hlxpT, hlxp⟩ := hto x (Or.inl rfl) hLx p hpM
  obtain ⟨lxq, hlxqT, hlxq⟩ := hto x (Or.inl rfl) hLx q hqM
  obtain ⟨lyp, hlypT, hlyp⟩ := hto y (Or.inr rfl) hLy p hpM
  obtain ⟨lyq, hlyqT, hlyq⟩ := hto y (Or.inr rfl) hLy q hqM
  -- the third label at `p`
  have hp3 := D.card3_of_ne (mem_A_of_mem_N (actN_subset (show p ∈ actN G A c lxp by
    rw [hlxp]; simp))) hpx hpy hpact
  obtain ⟨f, hf, hfn⟩ := exists_mem_notMem_of_card_lt_card (s := {lxp, lyp})
    (t := actAt G A T' c p) (by have := card_le_two (a := lxp) (b := lyp); omega)
  have hfT := actAt_subset hf
  have hpf := (mem_actAt_iff hfT).1 hf
  obtain ⟨r, hrp, hfN⟩ := eq_pair_of_card_two_of_mem (D.only_edges hfT ⟨p, hpf⟩) hpf
  have hr : r ∈ actN G A c f := by rw [hfN]; simp
  have hrA := D.mem_actSet_of_actN hfT hr
  have hrx : r ≠ x := by
    rintro rfl
    apply hfn
    simp only [mem_insert, mem_singleton]
    left
    exact eq_of_two_common D.hG hpx (actN_subset hpf) (actN_subset (by rw [hlxp]; simp))
      (actN_subset hr) (actN_subset (by rw [hlxp]; simp))
  have hry : r ≠ y := by
    rintro rfl
    apply hfn
    simp only [mem_insert, mem_singleton]
    right
    exact eq_of_two_common D.hG hpy (actN_subset hpf) (actN_subset (by rw [hlyp]; simp))
      (actN_subset hr) (actN_subset (by rw [hlyp]; simp))
  have hrM : r ∈ M := (hmemM r).2 ⟨(mem_actSet.1 hrA).1, (mem_actSet.1 hrA).2, hrx, hry⟩
  have hrq : r = q := by
    rw [hMpq] at hrM
    simp only [mem_insert, mem_singleton] at hrM
    rcases hrM with h | h
    · exact absurd h hrp
    · exact h
  rw [hrq] at hfN
  -- the packet
  have Psymm : ∀ {a b : V}, (∃ s ∈ T', actN G A c s = {a, b}) →
      ∃ s ∈ T', actN G A c s = {b, a} := fun ⟨s, hs, h⟩ => ⟨s, hs, by rw [h, pair_comm]⟩
  have Pxy : ∃ s ∈ T', actN G A c s = {x, y} := ⟨t₀, ht₀, h0⟩
  have Ppx : ∃ s ∈ T', actN G A c s = {p, x} := ⟨lxp, hlxpT, hlxp⟩
  have Pqx : ∃ s ∈ T', actN G A c s = {q, x} := ⟨lxq, hlxqT, hlxq⟩
  have Ppy : ∃ s ∈ T', actN G A c s = {p, y} := ⟨lyp, hlypT, hlyp⟩
  have Pqy : ∃ s ∈ T', actN G A c s = {q, y} := ⟨lyq, hlyqT, hlyq⟩
  have Ppq : ∃ s ∈ T', actN G A c s = {p, q} := ⟨f, hfT, hfN⟩
  have hP : ∀ a ∈ ({x, y, p, q} : Finset V), ∀ b ∈ ({x, y, p, q} : Finset V), a ≠ b →
      ∃ s ∈ T', actN G A c s = {a, b} := by
    intro a ha b hb hab
    simp only [mem_insert, mem_singleton] at ha hb
    rcases ha with rfl | rfl | rfl | rfl <;> rcases hb with rfl | rfl | rfl | rfl <;>
      first
      | exact absurd rfl hab
      | exact Pxy | exact Psymm Pxy | exact Ppx | exact Psymm Ppx | exact Pqx
      | exact Psymm Pqx | exact Ppy | exact Psymm Ppy | exact Pqy | exact Psymm Pqy
      | exact Ppq | exact Psymm Ppq
  have hQA : ({x, y, p, q} : Finset V) ⊆ A := by
    intro a ha
    simp only [mem_insert, mem_singleton] at ha
    rcases ha with rfl | rfl | rfl | rfl
    · exact D.hx
    · exact D.hy
    · exact ((hmemM _).1 hpM).1
    · exact ((hmemM _).1 hqM).1
  have hQ4 : ({x, y, p, q} : Finset V).card = 4 := by
    rw [card_insert_of_notMem (by simp [D.hxy, hpx.symm, hqx.symm]),
      card_insert_of_notMem (by simp [hpy.symm, hqy.symm]), card_pair hpq]
  have hQ := packet_of_sig D.hG (T' := T') hQA hQ4 (actN G A c) (fun a ha b hb hab => by
    obtain ⟨s, hs, h⟩ := hP a ha b hb hab
    refine ⟨s, hs, (adj_of_mem_N (actN_subset (show a ∈ actN G A c s by rw [h]; simp))).symm,
      (adj_of_mem_N (actN_subset (show b ∈ actN G A c s by rw [h]; simp))).symm, h⟩)
  exact ⟨_, hQ.1, hQ.2, by simp, by simp⟩

/-- The coefficients of an edge label are opposite, also for a family `c0` whose support is
contained in that of `c`. -/
theorem edge_opp (c0 : V → V → ℝ) (h0sum : ∀ t ∈ T', ∑ a ∈ N G A t, c0 t a = 0)
    (h0supp : ∀ t ∈ T', ∀ a ∈ N G A t, c t a = 0 → c0 t a = 0) {t a b : V} (ht : t ∈ T')
    (hab : a ≠ b) (hN : actN G A c t = {a, b}) : c0 t b = -c0 t a := by
  have h := h0sum t ht
  rw [← sum_subset (actN_subset (c := c) (t := t)) (fun a' ha' hna' =>
    h0supp t ht a' ha' (by by_contra h'; exact hna' (mem_actN.2 ⟨ha', h'⟩))), hN,
    sum_pair hab] at h
  linarith

/-- At an anchor of `M`, a family `c0` with the support condition and zero load vanishes as soon
as it vanishes at one of the three active labels. -/
theorem zero_at (c0 : V → V → ℝ)
    (h0bal : ∀ a ∈ A, a ≠ x → a ≠ y →
      ∑ t ∈ T'.filter (fun t => a ∈ N G A t), c0 t a • u t = 0)
    (h0supp : ∀ t ∈ T', ∀ a ∈ N G A t, c t a = 0 → c0 t a = 0) {p e : V}
    (hpM : p ∈ actSet G A T' c \ {x, y}) (he : e ∈ actAt G A T' c p) (he0 : c0 e p = 0) :
    ∀ s ∈ T', p ∈ N G A s → c0 s p = 0 := by
  obtain ⟨hpA, hpact, hpx, hpy⟩ := D.mem_M.1 hpM
  have hb := h0bal p hpA hpx hpy
  rw [sum_eq_sum_actAt] at hb
  have hsub : actAt G A T' c0 p ⊆ (actAt G A T' c p).erase e := by
    intro s hs
    rw [mem_actAt] at hs
    refine mem_erase.2 ⟨fun h => hs.2.2 (h ▸ he0), mem_actAt.2 ⟨hs.1, hs.2.1, fun h => ?_⟩⟩
    exact hs.2.2 (h0supp s hs.1 p hs.2.1 h)
  have hc := card_le_card hsub
  rw [card_erase_of_mem he, D.card3_of_ne hpA hpx hpy hpact] at hc
  rcases card_zero_or_three_le (F := actAt G A T' c0 p) (r := fun s => c0 s p) (d := u)
    (fun i hi j hj hij => D.par i (actAt_subset hi) j (actAt_subset hj) hij)
    (fun i hi => D.unit i (actAt_subset hi)) (fun i hi => (mem_actAt.1 hi).2.2) hb with h | h
  · intro s hs hpN
    by_contra hne
    have : s ∈ actAt G A T' c0 p := mem_actAt.2 ⟨hs, hpN, hne⟩
    rw [card_eq_zero.1 h] at this
    exact notMem_empty _ this
  · omega

/-- **The variation of `n`.** -/
theorem variation (hno : ¬ ∃ t₀ ∈ T', actN G A c t₀ = {x, y}) (c0 : V → V → ℝ) {n0 : ℂ}
    (hn0 : n0 ≠ 0) (h0sum : ∀ t ∈ T', ∑ a ∈ N G A t, c0 t a = 0)
    (h0bal : ∀ a ∈ A, ∑ t ∈ T'.filter (fun t => a ∈ N G A t), c0 t a • u t =
      single x n0 a - single y n0 a)
    (h0supp : ∀ t ∈ T', ∀ a ∈ N G A t, c t a = 0 → c0 t a = 0) {e : V}
    (he : e ∈ actAt G A T' c x) (he0 : c0 e x = 0) : False := by
  have hOE : ∀ t ∈ T', (actN G A c t).Nonempty → (actN G A c t).card = 2 :=
    fun t ht hne => D.only_edges ht hne
  have h0bal' : ∀ a ∈ A, a ≠ x → a ≠ y →
      ∑ t ∈ T'.filter (fun t => a ∈ N G A t), c0 t a • u t = 0 := by
    intro a ha hax hay
    rw [h0bal a ha]; simp [single, hax, hay]
  set M := actSet G A T' c \ {x, y} with hMdef
  -- the other anchor of a label at `x`
  have hother : ∀ t ∈ actAt G A T' c x, ∃ q ∈ M, actN G A c t = {x, q} := by
    intro t ht
    have htT := actAt_subset ht
    have hxt := (mem_actAt_iff htT).1 ht
    obtain ⟨q, hqx, hq⟩ := eq_pair_of_card_two_of_mem (hOE t htT ⟨x, hxt⟩) hxt
    have hqa : q ∈ actN G A c t := by rw [hq]; simp
    have hqy : q ≠ y := by
      rintro rfl
      exact hno ⟨t, htT, hq⟩
    exact ⟨q, D.mem_M.2 ⟨mem_A_of_mem_N (actN_subset hqa), D.active_of_actN htT hqa, hqx,
      hqy⟩, hq⟩
  set Z := M.filter (fun p => ∀ s ∈ T', p ∈ N G A s → c0 s p = 0) with hZdef
  have hZM : Z ⊆ M := filter_subset _ _
  have hZne : Z.Nonempty := by
    obtain ⟨p, hpM, hN⟩ := hother e he
    have heT := actAt_subset he
    have hpx : x ≠ p := (D.mem_M.1 hpM).2.2.1.symm
    have h1 := D.edge_opp c0 h0sum h0supp heT hpx hN
    rw [he0, neg_zero] at h1
    have hep : e ∈ actAt G A T' c p := (mem_actAt_iff heT).2 (by rw [hN]; simp)
    exact ⟨p, mem_filter.2 ⟨hpM, D.zero_at c0 h0bal' h0supp hpM hep h1⟩⟩
  have hZcl : IsClosedM G A T' c x y Z := by
    intro t ht a ha b hb haZ hbM
    by_cases hab : a = b
    · rw [← hab]; exact haZ
    have hN : actN G A c t = {a, b} := (eq_of_subset_of_card_le (s := {a, b})
      (by
        intro z hz
        simp only [mem_insert, mem_singleton] at hz
        rcases hz with rfl | rfl
        · exact ha
        · exact hb)
      (by rw [hOE t ht ⟨a, ha⟩, card_pair hab])).symm
    have h1 := D.edge_opp c0 h0sum h0supp ht hab hN
    rw [(mem_filter.1 haZ).2 t ht (actN_subset ha), neg_zero] at h1
    exact mem_filter.2 ⟨hbM, D.zero_at c0 h0bal' h0supp hbM ((mem_actAt_iff ht).2 hb) h1⟩
  have hZeq := D.closed_eq hOE hZM hZne hZcl
  -- all coefficients at `x` vanish
  have hx0 : ∀ t ∈ T', x ∈ N G A t → c0 t x = 0 := by
    intro t ht hxt
    by_cases hc : c t x = 0
    · exact h0supp t ht x hxt hc
    · have hta : t ∈ actAt G A T' c x := mem_actAt.2 ⟨ht, hxt, hc⟩
      obtain ⟨q, hqM, hN⟩ := hother t hta
      have hxq : x ≠ q := (D.mem_M.1 hqM).2.2.1.symm
      have h1 := D.edge_opp c0 h0sum h0supp ht hxq hN
      have hqZ : q ∈ Z := by rw [hZeq]; exact hqM
      rw [(mem_filter.1 hqZ).2 t ht (actN_subset (by rw [hN]; simp))] at h1
      linarith
  have hbx := h0bal x D.hx
  rw [sum_eq_zero (fun t ht => by
    rw [mem_filter] at ht; rw [hx0 t ht.1 ht.2, zero_smul])] at hbx
  simp [single, D.hxy] at hbx
  exact hn0 hbx.symm

/-- **The core of Theorem 3.10(b).** -/
theorem core (h : ¬ ∃ Q, IsPacket G A Q ∧ ContainsPacket G T' Q ∧ x ∈ Q ∧ y ∈ Q)
    (c1 cI : V → V → ℝ) (hc : ∀ t a, c t a = n.re * c1 t a + n.im * cI t a)
    (hfam : ∀ m : ℂ, (∀ t ∈ T', ∑ a ∈ N G A t, (m.re * c1 t a + m.im * cI t a) = 0) ∧
      ∀ a ∈ A, ∑ t ∈ T'.filter (fun t => a ∈ N G A t), (m.re * c1 t a + m.im * cI t a) • u t =
        single x m a - single y m a)
    (hpat : ∀ t ∈ T', ∀ a ∈ N G A t, (c1 t a ≠ 0 ∨ cI t a ≠ 0) → c t a ≠ 0) : False := by
  by_cases hxy : ∃ t₀ ∈ T', actN G A c t₀ = {x, y}
  · obtain ⟨t₀, ht₀, h0⟩ := hxy
    exact h (D.packet ht₀ h0)
  obtain ⟨e, he⟩ := D.x_active
  have heT := actAt_subset he
  have hex := mem_actAt.1 he
  have hαβ : c1 e x ≠ 0 ∨ cI e x ≠ 0 := by
    by_contra h'
    push_neg at h'
    apply hex.2.2
    rw [hc, h'.1, h'.2, mul_zero, mul_zero, add_zero]
  have hn0 : (⟨-(cI e x), c1 e x⟩ : ℂ) ≠ 0 := by
    intro h'
    have h1 := congrArg Complex.re h'
    have h2 := congrArg Complex.im h'
    simp only [zero_re, zero_im, neg_eq_zero] at h1 h2
    rcases hαβ with h3 | h3
    · exact h3 h2
    · exact h3 h1
  refine D.variation hxy (fun t a => (⟨-(cI e x), c1 e x⟩ : ℂ).re * c1 t a +
    (⟨-(cI e x), c1 e x⟩ : ℂ).im * cI t a) hn0 (hfam _).1 (hfam _).2
    (fun t ht a ha hca => ?_) he ?_
  · have : ¬ (c1 t a ≠ 0 ∨ cI t a ≠ 0) := fun h' => hpat t ht a ha h' hca
    push_neg at this
    simp [this.1, this.2]
  · simp only
    ring

end SepData

end SepCore5

end FaithfulUnitDistance.Sep
