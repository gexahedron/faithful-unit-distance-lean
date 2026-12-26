module

public import FaithfulUnitDistance.Collapsed.LocShift

@[expose] public section

/-!
# Removal of an isolate (Lemma 3.15 of the paper)

* Active incidences of a combination of rows (`locActAt`), and the facts of the paragraph after
  (8) of the paper: with pairwise non-parallel directions an active anchor at which the load
  vanishes has three active incidences (`locActAt_eq_neighborFinset`).
* `isolate_obstruction`: the main step of the proof of Lemma 3.15 (the special load (16) with
  three non-zero coefficients is impossible); it uses Lemma 3.3(c) and Lemma 3.4.
* `remove_isolate`: **Lemma 3.15**, in the generic form described below.

**Formulation.** The parameters are `x : (components ⊕ κ) → ℝ`; the phases are
`fun C => x (Sum.inl C)`, and the load `L x` does not depend on the coordinate of the component of
the isolate `t` (hypothesis `hL`). If `L` vanishes on `K(T')` for generic parameters, it vanishes
on `K(T' \ {t})` for generic parameters.

**Deviation from the paper.** "Almost all phases of `t`" is replaced by "a dense set of phases of
`t`" (`Generic.slice_update`), and the spanning argument for the spaces `D_w` by the dual
statement `core_removal` with three phases of `t` (see `LocBasic`).
-/

namespace FaithfulUnitDistance

open SimpleGraph Finset Complex
open scoped InnerProductSpace ComplexConjugate

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
  {A : Finset V}

/-! ## Small facts on `cdet` and on loads -/

theorem cdet_smul_right (z w : ℂ) (r : ℝ) : cdet z (r • w) = r * cdet z w := by
  simp only [cdet, Complex.smul_re, Complex.smul_im, smul_eq_mul]; ring

theorem cdet_smul_left (z w : ℂ) (r : ℝ) : cdet (r • z) w = r * cdet z w := by
  simp only [cdet, Complex.smul_re, Complex.smul_im, smul_eq_mul]; ring

theorem cdet_add_right (z w w' : ℂ) : cdet z (w + w') = cdet z w + cdet z w' := by
  simp only [cdet, Complex.add_re, Complex.add_im]; ring

theorem cdet_swap (z w : ℂ) : cdet z w = -cdet w z := by
  simp only [cdet]; ring

theorem cdet_eq_zero_of_smul_eq {r γ : ℝ} {z n : ℂ} (hγ : γ ≠ 0) (h : r • z = γ • n) :
    cdet z n = 0 := by
  have h1 : cdet z (γ • n) = 0 := by rw [← h, cdet_smul_right, cdet_self, mul_zero]
  rw [cdet_smul_right] at h1
  exact (mul_eq_zero.1 h1).resolve_left hγ

omit [Fintype V] in
theorem single_smul' (x : V) (r : ℝ) (z : ℂ) : single x (r • z) = r • single x z := by
  funext d
  simp only [single, Pi.smul_apply, Pi.single_apply]
  split_ifs <;> simp

omit [Fintype V] in
theorem single_zero' (x : V) : single x (0 : ℂ) = 0 := by
  funext d; simp [single]

omit [Fintype V] in
theorem single_neg' (x : V) (z : ℂ) : single x (-z) = -single x z := by
  funext d
  simp only [single, Pi.neg_apply, Pi.single_apply]
  split_ifs <;> simp

/-- A sum of at most two non-zero multiples of pairwise non-parallel non-zero vectors is zero only
if it is empty. -/
theorem eq_empty_of_sum_eq_zero {S : Finset V} (hS : S.card ≤ 2) {k : V → ℝ} {u : V → ℂ}
    (hk : ∀ s ∈ S, k s ≠ 0) (hu : ∀ s ∈ S, u s ≠ 0)
    (hpar : ∀ s ∈ S, ∀ s' ∈ S, s ≠ s' → cdet (u s) (u s') ≠ 0)
    (hsum : ∑ s ∈ S, k s • u s = 0) : S = ∅ := by
  rcases Nat.lt_or_ge S.card 1 with h | h
  · exact Finset.card_eq_zero.1 (by omega)
  exfalso
  rcases (show S.card = 1 ∨ S.card = 2 by omega) with h1 | h2
  · obtain ⟨s, rfl⟩ := Finset.card_eq_one.1 h1
    rw [Finset.sum_singleton] at hsum
    rcases smul_eq_zero.1 hsum with h | h
    · exact hk s (Finset.mem_singleton_self s) h
    · exact hu s (Finset.mem_singleton_self s) h
  · obtain ⟨s, s', hss', rfl⟩ := Finset.card_eq_two.1 h2
    rw [Finset.sum_pair hss'] at hsum
    apply hpar s (by simp) s' (by simp) hss'
    have h1 : cdet (u s) (k s • u s + k s' • u s') = 0 := by rw [hsum]; simp [cdet]
    rw [cdet_add_right, cdet_smul_right, cdet_smul_right, cdet_self, mul_zero, zero_add] at h1
    exact (mul_eq_zero.1 h1).resolve_left (hk s' (by simp))

/-- Three elements of a two-element set, the first different from the other two: the other two
coincide. -/
theorem eq_of_mem_card_two {E : Finset V} (hE : E.card = 2) {x y z : V} (hx : x ∈ E)
    (hy : y ∈ E) (hz : z ∈ E) (hxy : x ≠ y) (hxz : x ≠ z) : y = z := by
  obtain ⟨e₁, e₂, _, rfl⟩ := Finset.card_eq_two.1 hE
  simp only [Finset.mem_insert, Finset.mem_singleton] at hx hy hz
  rcases hx with rfl | rfl <;> rcases hy with rfl | rfl <;> rcases hz with rfl | rfl <;>
    first | rfl | exact absurd rfl hxy | exact absurd rfl hxz

theorem locN_eq_pair (hG : IsCubicGirthFive G) {s x y : V} (hs : IsTerminal G A s)
    (hx : x ∈ N G A s) (hy : y ∈ N G A s) (hxy : x ≠ y) : N G A s = {x, y} := by
  symm
  apply Finset.eq_of_subset_of_card_le
  · intro z hz
    simp only [Finset.mem_insert, Finset.mem_singleton] at hz
    rcases hz with rfl | rfl <;> assumption
  · exact ((card_N_of_isTerminal hG hs).trans (Finset.card_pair hxy).symm).le

/-- The row `u_t[x] - u_t[y]` of an element `t` of `T'` with `x, y ∈ N_t`. -/
theorem pair_row_mem {u : V → ℂ} {T' : Finset V} {t x y : V} (ht : t ∈ T') (hx : x ∈ N G A t)
    (hy : y ∈ N G A t) (hxy : x ≠ y) : single x (u t) - single y (u t) ∈ combSpace G A u T' := by
  classical
  have hins : insert t (T'.erase t) = T' := Finset.insert_erase ht
  rw [← hins, mem_combSpace_insert (Finset.notMem_erase t T')]
  refine ⟨fun d => if d = x then 1 else if d = y then -1 else 0, ?_, ?_⟩
  · rw [← Finset.add_sum_erase _ _ hx, ← Finset.add_sum_erase _ _ (Finset.mem_erase.2 ⟨hxy.symm, hy⟩)]
    rw [Finset.sum_eq_zero]
    · simp [hxy.symm]
    · intro d hd
      have hd1 := (Finset.mem_erase.1 hd).1
      have hd2 := (Finset.mem_erase.1 (Finset.mem_erase.1 hd).2).1
      simp [hd1, hd2]
  · have : single x (u t) - single y (u t) -
        rowLoad (u t) (N G A t) (fun d => if d = x then 1 else if d = y then -1 else 0) = 0 := by
      funext d
      simp only [single, rowLoad, Pi.sub_apply, Pi.single_apply, Pi.zero_apply]
      by_cases hdx : d = x
      · subst hdx; simp [hx, hxy]
      · by_cases hdy : d = y
        · subst hdy; simp [hy, hdx]
        · simp [hdx, hdy]
    rw [this]
    exact Submodule.zero_mem _

/-! ## Active incidences -/

section Active

variable (G A)

/-- The labels in `T''` that are active at the anchor `d` for the coefficients `k`. -/
noncomputable def locActAt (T'' : Finset V) (k : V → V → ℝ) (d : V) : Finset V :=
  (T''.filter (fun s => d ∈ N G A s)).filter (fun s => k s d ≠ 0)

variable {G A}

theorem mem_locActAt {T'' : Finset V} {k : V → V → ℝ} {d s : V} :
    s ∈ locActAt G A T'' k d ↔ s ∈ T'' ∧ d ∈ N G A s ∧ k s d ≠ 0 := by
  unfold locActAt
  simp only [Finset.mem_filter, and_assoc]

theorem locActAt_sum {u : V → ℂ} {T'' : Finset V} {k : V → V → ℝ} {L : V → ℂ}
    (hk : IsWitness G A u T'' k L) {d : V} (hd : d ∈ A) :
    ∑ s ∈ locActAt G A T'' k d, k s d • u s = L d := by
  rw [← hk.2 d hd]
  unfold locActAt
  exact Finset.sum_filter_of_ne fun s _ h => fun h0 => h (by rw [h0, zero_smul])

theorem locActAt_subset {T'' : Finset V} {k : V → V → ℝ} {d : V} :
    locActAt G A T'' k d ⊆ G.neighborFinset d := by
  intro s hs
  rw [SimpleGraph.mem_neighborFinset]
  exact (loc_mem_N_iff.1 (mem_locActAt.1 hs).2.1).1.symm

/-- With pairwise non-parallel directions, an active anchor at which the load vanishes has three
active incidences. -/
theorem locActAt_eq_neighborFinset (hG : IsCubicGirthFive G) {u : V → ℂ} {T'' : Finset V}
    {k : V → V → ℝ} {L : V → ℂ} (hk : IsWitness G A u T'' k L) (hu : ∀ s ∈ T'', u s ≠ 0)
    (hpar : ∀ s ∈ T'', ∀ s' ∈ T'', s ≠ s' → cdet (u s) (u s') ≠ 0) {d : V} (hd : d ∈ A)
    (hL : L d = 0) (hne : (locActAt G A T'' k d).Nonempty) :
    locActAt G A T'' k d = G.neighborFinset d := by
  have hsum := locActAt_sum hk hd
  rw [hL] at hsum
  by_contra hneq
  have hsub : locActAt G A T'' k d ⊆ G.neighborFinset d := locActAt_subset
  have hcard : (locActAt G A T'' k d).card ≤ 2 := by
    have hlt := Finset.card_lt_card (Finset.ssubset_iff_subset_ne.2 ⟨hsub, hneq⟩)
    rw [SimpleGraph.card_neighborFinset_eq_degree, hG.cubic d] at hlt
    omega
  have h0 := eq_empty_of_sum_eq_zero hcard (fun s hs => (mem_locActAt.1 hs).2.2)
    (fun s hs => hu s (mem_locActAt.1 hs).1)
    (fun s hs s' hs' h => hpar s (mem_locActAt.1 hs).1 s' (mem_locActAt.1 hs').1 h) hsum
  rw [h0] at hne
  exact Finset.not_nonempty_empty hne

end Active

/-! ## The obstruction in the proof of Lemma 3.15 -/

/-- **The main step of Lemma 3.15.** For an isolate `t ∉ T''` with `N_t = {a, b, c}` and pairwise
non-parallel non-zero directions on `T''`, the special load (16)
`γ_a n₀[a] + γ_b n₀[b] + γ_c n₀[c]` with three non-zero coefficients of sum zero is not a
combination of the rows of `T''`. -/
theorem isolate_obstruction (hG : IsCubicGirthFive G) (hA : IsMinimumSet G A)
    {T'' : Finset V} (hT'' : T'' ⊆ Tset G A) {t : V} (hti : IsIsolate G A t) (htT : t ∉ T'')
    {a b c : V} (hN : N G A t = {a, b, c}) (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    {u : V → ℂ} (hu : ∀ s ∈ T'', u s ≠ 0)
    (hpar : ∀ s ∈ T'', ∀ s' ∈ T'', s ≠ s' → cdet (u s) (u s') ≠ 0)
    {n₀ : ℂ} (hn₀ : n₀ ≠ 0) {γa γb : ℝ} (hγa : γa ≠ 0) (hγb : γb ≠ 0) (hγc : γa + γb ≠ 0)
    (hmem : muIso a b c (γa • n₀, γb • n₀) ∈ combSpace G A u T'') : False := by
  classical
  obtain ⟨k, hk⟩ := hmem
  set ℓ := muIso a b c (γa • n₀, γb • n₀) with hℓ
  have hTA : ∀ s ∈ T'', InT G A s := fun s hs => (Finset.mem_filter.1 (hT'' hs)).2
  -- the values of the load
  have hℓout : ∀ d, d ∉ N G A t → ℓ d = 0 := by
    intro d hd
    rw [hN] at hd
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hd
    simp [hℓ, muIso_apply, single, Pi.single_apply, hd.1, hd.2.1, hd.2.2]
  have hℓin : ∀ d ∈ N G A t, ∃ γ : ℝ, γ ≠ 0 ∧ ℓ d = γ • n₀ := by
    intro d hd
    rw [hN] at hd
    simp only [Finset.mem_insert, Finset.mem_singleton] at hd
    rcases hd with rfl | rfl | rfl
    · exact ⟨γa, hγa, by simp [hℓ, muIso_apply, single, Pi.single_apply, hab, hac]⟩
    · exact ⟨γb, hγb, by simp [hℓ, muIso_apply, single, Pi.single_apply, hab.symm, hbc]⟩
    · refine ⟨-(γa + γb), neg_ne_zero.2 hγc, ?_⟩
      simp [hℓ, muIso_apply, single, Pi.single_apply, hac.symm, hbc.symm, add_smul, neg_smul]
  have hsumd : ∀ d ∈ A, ∑ s ∈ locActAt G A T'' k d, k s d • u s = ℓ d :=
    fun d hd => locActAt_sum hk hd
  have hNA : ∀ d ∈ N G A t, d ∈ A := fun d hd => (loc_mem_N_iff.1 hd).2
  have hadj_t : ∀ d ∈ N G A t, G.Adj d t := fun d hd => (loc_mem_N_iff.1 hd).1.symm
  -- active anchors outside `N_t`
  have hfull : ∀ d ∈ A, d ∉ N G A t → (locActAt G A T'' k d).Nonempty →
      ∀ w, G.Adj d w → w ∈ T'' ∧ k w d ≠ 0 := by
    intro d hd hdN hne w hw
    have heq := locActAt_eq_neighborFinset hG hk hu hpar hd (hℓout d hdN) hne
    have hw' : w ∈ locActAt G A T'' k d := by rw [heq, SimpleGraph.mem_neighborFinset]; exact hw
    exact ⟨(mem_locActAt.1 hw').1, (mem_locActAt.1 hw').2.2⟩
  have hfullRigid : ∀ d ∈ A, d ∉ N G A t → (locActAt G A T'' k d).Nonempty → IsRigid G A d :=
    fun d hd hdN hne => ⟨hd, fun w hw => hTA w (hfull d hd hdN hne w hw).1⟩
  -- the anchors of `t`
  have hsubE : ∀ d ∈ N G A t, locActAt G A T'' k d ⊆ (G.neighborFinset d).erase t := by
    intro d hd s hs
    have hs' := mem_locActAt.1 hs
    refine Finset.mem_erase.2 ⟨fun h => htT (h ▸ hs'.1), ?_⟩
    rw [SimpleGraph.mem_neighborFinset]
    exact (loc_mem_N_iff.1 hs'.2.1).1.symm
  have hcardE : ∀ d ∈ N G A t, ((G.neighborFinset d).erase t).card = 2 := by
    intro d hd
    rw [Finset.card_erase_of_mem (by rw [SimpleGraph.mem_neighborFinset]; exact hadj_t d hd),
      SimpleGraph.card_neighborFinset_eq_degree, hG.cubic d]
  have hneN : ∀ d ∈ N G A t, (locActAt G A T'' k d).Nonempty := by
    intro d hd
    rw [← Finset.ne_empty_iff_nonempty]
    intro h0
    obtain ⟨γ, hγ, hγd⟩ := hℓin d hd
    have h1 := hsumd d (hNA d hd)
    rw [h0, Finset.sum_empty, hγd] at h1
    exact smul_ne_zero hγ hn₀ h1.symm
  have hrigidN : ∀ d ∈ N G A t, (locActAt G A T'' k d).card ≠ 1 → IsRigid G A d := by
    intro d hd h1
    have hc2 : (locActAt G A T'' k d).card = 2 := by
      have h1' := (hneN d hd).card_pos
      have h2' := Finset.card_le_card (hsubE d hd)
      rw [hcardE d hd] at h2'
      omega
    have heq : locActAt G A T'' k d = (G.neighborFinset d).erase t :=
      Finset.eq_of_subset_of_card_le (hsubE d hd) (by rw [hc2, hcardE d hd])
    refine ⟨hNA d hd, fun w hw => ?_⟩
    by_cases hwt : w = t
    · rw [hwt]; exact ⟨hti.1, by rw [hti.2]; omega⟩
    · have hw' : w ∈ locActAt G A T'' k d := by
        rw [heq]
        exact Finset.mem_erase.2 ⟨hwt, by rw [SimpleGraph.mem_neighborFinset]; exact hw⟩
      exact hTA w (mem_locActAt.1 hw').1
  have hparN : ∀ d ∈ N G A t, (locActAt G A T'' k d).card = 1 →
      ∃ s, locActAt G A T'' k d = {s} ∧ cdet (u s) n₀ = 0 := by
    intro d hd h1
    obtain ⟨s, hs⟩ := Finset.card_eq_one.1 h1
    refine ⟨s, hs, ?_⟩
    obtain ⟨γ, hγ, hγd⟩ := hℓin d hd
    have h2 := hsumd d (hNA d hd)
    rw [hs, Finset.sum_singleton, hγd] at h2
    exact cdet_eq_zero_of_smul_eq hγ h2
  have huniq : ∀ d₁ ∈ N G A t, ∀ d₂ ∈ N G A t, (locActAt G A T'' k d₁).card = 1 →
      (locActAt G A T'' k d₂).card = 1 → d₁ = d₂ := by
    intro d₁ hd₁ d₂ hd₂ h1 h2
    by_contra hne
    obtain ⟨s₁, hs₁, hp₁⟩ := hparN d₁ hd₁ h1
    obtain ⟨s₂, hs₂, hp₂⟩ := hparN d₂ hd₂ h2
    have hm₁' : s₁ ∈ locActAt G A T'' k d₁ := by rw [hs₁]; exact Finset.mem_singleton_self s₁
    have hm₂' : s₂ ∈ locActAt G A T'' k d₂ := by rw [hs₂]; exact Finset.mem_singleton_self s₂
    have hm₁ := mem_locActAt.1 hm₁'
    have hm₂ := mem_locActAt.1 hm₂'
    have hs12 : s₁ ≠ s₂ := by
      intro h
      have h3 : G.Adj d₂ s₁ := by rw [h]; exact (loc_mem_N_iff.1 hm₂.2.1).1.symm
      have h4 := hG.common_neighbour_unique hne (loc_mem_N_iff.1 hm₁.2.1).1.symm h3
        (hadj_t d₁ hd₁) (hadj_t d₂ hd₂)
      exact htT (by rw [← h4]; exact hm₁.1)
    exact hpar s₁ hm₁.1 s₂ hm₂.1 hs12 (cdet_eq_zero_of_parallel hn₀ hp₁ hp₂)
  have hinner : ∀ d ∈ N G A t, (locActAt G A T'' k d).card = 1 →
      ((G.neighborFinset d).filter (IsInner G A)).card ≤ 1 := by
    intro d hd h1
    obtain ⟨s, hs⟩ := Finset.card_eq_one.1 h1
    have hsm : s ∈ locActAt G A T'' k d := by rw [hs]; exact Finset.mem_singleton_self s
    have hsE : s ∈ (G.neighborFinset d).erase t := hsubE d hd hsm
    have hsub : (G.neighborFinset d).filter (IsInner G A) ⊆
        ((G.neighborFinset d).erase t).erase s := by
      intro w hw
      obtain ⟨hw1, hw2⟩ := Finset.mem_filter.1 hw
      refine Finset.mem_erase.2 ⟨?_, Finset.mem_erase.2 ⟨?_, hw1⟩⟩
      · intro hws
        have h3 := (hTA s (mem_locActAt.1 hsm).1).2
        have h4 := hw2.2
        rw [hws] at h4
        omega
      · intro hwt
        have h4 := hw2.2
        rw [hwt, hti.2] at h4
        omega
    calc _ ≤ _ := Finset.card_le_card hsub
      _ = 1 := by rw [Finset.card_erase_of_mem hsE, hcardE d hd]
  -- a source in `N_t` (Lemma 3.3(c))
  obtain ⟨v, hvN, hvS⟩ : ∃ v ∈ N G A t, IsSource G A v := by
    by_cases hex : ∃ r ∈ N G A t, (locActAt G A T'' k r).card = 1
    · obtain ⟨r, hr, hr1⟩ := hex
      exact locks_c hG hA hti hr
        (fun d hd hdr => hrigidN d hd fun h1 => hdr (huniq d hd r hr h1 hr1)) (hinner r hr hr1)
    · push Not at hex
      have ha : a ∈ N G A t := by rw [hN]; simp
      refine locks_c hG hA hti ha (fun d hd _ => hrigidN d hd (hex d hd)) ?_
      have hrig := hrigidN a ha (hex a ha)
      have h0 : (G.neighborFinset a).filter (IsInner G A) = ∅ := by
        refine Finset.filter_eq_empty_iff.2 fun w hw hin => ?_
        rw [SimpleGraph.mem_neighborFinset] at hw
        have h5 := (hrig.2 w hw).2
        rw [hin.2] at h5
        omega
      rw [h0]
      simp
  -- propagation (Lemma 3.4)
  let I : V → V → Prop := fun s d => s ∈ T'' ∧ k s d ≠ 0
  have hR₀ : ∀ x ∈ ({v} : Set V), IsSource G A x := fun x hx => by
    rw [Set.mem_singleton_iff.1 hx]; exact hvS
  have hR₀' : ∀ x ∈ ({v} : Set V), IsSource G A x ∨ IsRelay G A x :=
    fun x hx => Or.inl (hR₀ x hx)
  have hpair : ∀ s ∈ T'', ∀ x y, N G A s = {x, y} → x ≠ y → k s x ≠ 0 → k s y ≠ 0 := by
    intro s hs x y hN' hxy hkx hky
    have h1 := hk.1 s hs
    rw [hN', Finset.sum_pair hxy, hky, add_zero] at h1
    exact hkx h1
  have hreach : ∀ w, PropReach G A I {v} w →
      w = v ∨ (IsRelay G A w ∧ ∃ s, w ∈ N G A s ∧ I s w) := by
    intro w hw
    cases hw with
    | base h => exact Or.inl (Set.mem_singleton_iff.1 h)
    | @step v' s _ hv' hout hwN hne hrig _ hI2 =>
      right
      refine ⟨?_, s, hwN, hI2⟩
      have hmem := propagation_mem hG hA I hR₀' hv'
      have hv'rig : IsRigid G A v' := hmem.elim (fun h => h.1) (fun h => h.1)
      have hsT : IsTerminal G A s := hout.2.1
      have hv'N : v' ∈ N G A s := loc_mem_N_iff.2 ⟨hout.1.symm, hv'rig.1⟩
      have hNs : N G A s = {v', w} := locN_eq_pair hG hsT hv'N hwN hne.symm
      have hb := locks_b hG hA hsT hne.symm hNs hv'rig hrig (by
        rcases hmem with h | h
        · left
          obtain ⟨x, hx⟩ := Finset.card_pos.1
            (by rw [h.2]; omega : 0 < ((G.neighborFinset v').filter (IsIsolate G A)).card)
          obtain ⟨hx1, hx2⟩ := Finset.mem_filter.1 hx
          rw [SimpleGraph.mem_neighborFinset] at hx1
          exact ⟨x, hx1, hx2⟩
        · right; exact ⟨h, hout⟩)
      exact hb.1
  have hrelayN : ∀ w, IsRelay G A w → w ∉ N G A t := by
    intro w hw hwN
    have h1 := (hw.2.1 t (hadj_t w hwN)).2
    rw [hti.2] at h1
    omega
  -- the two kinds of stops
  have hstop : ∀ s v', IsStop G A I {v} s v' →
      (v' = v ∧ (locActAt G A T'' k v).card = 1 ∧ s ∈ (G.neighborFinset v).erase t ∧
        s ∉ locActAt G A T'' k v) ∨
      (∃ w ∈ N G A t, (locActAt G A T'' k w).card = 1 ∧ ¬ IsRigid G A w ∧
        s ∈ locActAt G A T'' k w ∧ v' ∈ N G A s ∧ v' ≠ w ∧ IsTerminal G A s) := by
    rintro s v' ⟨hv', hout, w, hwN, hwv, hbad⟩
    have hmem := propagation_mem hG hA I hR₀' hv'
    have hv'rig : IsRigid G A v' := hmem.elim (fun h => h.1) (fun h => h.1)
    have hsT : IsTerminal G A s := hout.2.1
    have hv'N : v' ∈ N G A s := loc_mem_N_iff.2 ⟨hout.1.symm, hv'rig.1⟩
    have hNs : N G A s = {v', w} := locN_eq_pair hG hsT hv'N hwN hwv.symm
    have hwA : w ∈ A := (loc_mem_N_iff.1 hwN).2
    have cont : I s v' → ∃ w ∈ N G A t, (locActAt G A T'' k w).card = 1 ∧ ¬ IsRigid G A w ∧
        s ∈ locActAt G A T'' k w ∧ v' ∈ N G A s ∧ v' ≠ w ∧ IsTerminal G A s := by
      intro hI
      have hkw : k s w ≠ 0 := hpair s hI.1 v' w hNs hwv.symm hI.2
      have hrw : ¬ IsRigid G A w := by
        rcases hbad with h | h | h
        · exact h
        · exact absurd hI h
        · exact absurd ⟨hI.1, hkw⟩ h
      have hwact : s ∈ locActAt G A T'' k w := mem_locActAt.2 ⟨hI.1, hwN, hkw⟩
      have hwNt : w ∈ N G A t := by
        by_contra hwNt
        exact hrw (hfullRigid w hwA hwNt ⟨s, hwact⟩)
      have hw1 : (locActAt G A T'' k w).card = 1 := by
        by_contra h1
        exact hrw (hrigidN w hwNt h1)
      exact ⟨w, hwNt, hw1, hrw, hwact, hv'N, hwv.symm, hsT⟩
    rcases hreach v' hv' with heq | ⟨hrel, s', hs'N, hI'⟩
    · by_cases hI : I s v'
      · exact Or.inr (cont hI)
      · left
        have hsE : s ∈ (G.neighborFinset v).erase t := by
          refine Finset.mem_erase.2 ⟨?_, ?_⟩
          · intro hst
            have h1 := hsT.2
            rw [hst, hti.2] at h1
            omega
          · rw [SimpleGraph.mem_neighborFinset, ← heq]; exact hout.1
        have hsnot : s ∉ locActAt G A T'' k v := by
          intro hm
          exact hI ⟨(mem_locActAt.1 hm).1, by rw [heq]; exact (mem_locActAt.1 hm).2.2⟩
        have hc1 : (locActAt G A T'' k v).card = 1 := by
          have hsub : locActAt G A T'' k v ⊆ ((G.neighborFinset v).erase t).erase s :=
            fun x hx => Finset.mem_erase.2
              ⟨fun h => hsnot (by rw [← h]; exact hx), hsubE v hvN hx⟩
          have h1 := Finset.card_le_card hsub
          rw [Finset.card_erase_of_mem hsE, hcardE v hvN] at h1
          have h2 := (hneN v hvN).card_pos
          omega
        exact ⟨heq, hc1, hsE, hsnot⟩
    · right
      have hv'Nt : v' ∉ N G A t := hrelayN v' hrel
      have hv'act : (locActAt G A T'' k v').Nonempty := ⟨s', mem_locActAt.2 ⟨hI'.1, hs'N, hI'.2⟩⟩
      exact cont (hfull v' hv'rig.1 hv'Nt hv'act s hout.1)
  -- at most one stop
  have hSt : ∀ p ∈ {p : V × V | IsStop G A I {v} p.1 p.2},
      ∀ q ∈ {p : V × V | IsStop G A I {v} p.1 p.2}, p = q := by
    rintro ⟨s₁, v₁⟩ hp ⟨s₂, v₂⟩ hq
    have hvrig : IsRigid G A v := hvS.1
    rcases hstop s₁ v₁ hp with ⟨e1, c1, m1, n1⟩ | ⟨w₁, hw₁N, c1, r1, a1, v1N, v1w, t1⟩ <;>
      rcases hstop s₂ v₂ hq with ⟨e2, c2, m2, n2⟩ | ⟨w₂, hw₂N, c2, r2, a2, v2N, v2w, t2⟩
    · obtain ⟨x, hx⟩ := hneN v hvN
      have hs : s₁ = s₂ := eq_of_mem_card_two (hcardE v hvN) (hsubE v hvN hx) m1 m2
        (fun h => n1 (h ▸ hx)) (fun h => n2 (h ▸ hx))
      rw [hs, e1, e2]
    · exact absurd (huniq v hvN w₂ hw₂N c1 c2) (fun h => r2 (h ▸ hvrig))
    · exact absurd (huniq v hvN w₁ hw₁N c2 c1) (fun h => r1 (h ▸ hvrig))
    · have hw : w₁ = w₂ := huniq w₁ hw₁N w₂ hw₂N c1 c2
      subst hw
      have hs : s₁ = s₂ := Finset.card_le_one.1 (le_of_eq c1) s₁ a1 s₂ a2
      subst hs
      have hv : v₁ = v₂ := eq_of_mem_card_two (card_N_of_isTerminal hG t1)
        (mem_locActAt.1 a1).2.1 v1N v2N (Ne.symm v1w) (Ne.symm v2w)
      rw [hv]
  have hle : {p : V × V | IsStop G A I {v} p.1 p.2}.ncard ≤ 1 :=
    (Set.ncard_le_one (Set.toFinite _)).2 hSt
  have heq := propagation_card_sources hG hA I hR₀
  have hpos : 0 < {w | PropReach G A I {v} w}.ncard :=
    (Set.ncard_pos (Set.toFinite _)).2 ⟨v, PropReach.base (Set.mem_singleton v)⟩
  rw [Set.ncard_singleton] at heq
  omega

/-! ## Lemma 3.15 -/

/-- **Lemma 3.15 (removal of an isolate).** Let the walks satisfy (4), let `T' ⊆ T` contain no
packet, and let `t ∈ T'` be an isolate. Let `L` be a load depending on parameters
`x : (components ⊕ κ) → ℝ`, independently of the coordinate of the component of `t`. If `L x`
vanishes on `K(T')` for generic `x`, then it vanishes on `K(T' \ {t})` for generic `x`. -/
theorem remove_isolate (hG : IsCubicGirthFive G) (hA : IsMinimumSet G A) (W : HexWalk G A)
    (hW : W.Nonparallel) {T' : Finset V} (hT' : T' ⊆ Tset G A)
    (hnp : ∀ Q, IsPacket G A Q → ¬ ContainsPacket G T' Q) {t : V} (ht : t ∈ T')
    (hti : IsIsolate G A t) {κ : Type} [Fintype κ]
    (L : (((forestGraph G A).ConnectedComponent ⊕ κ) → ℝ) → V → ℂ)
    (hL : ∀ x y, (∀ i, i ≠ Sum.inl (comp G A t) → x i = y i) → L x = L y)
    (hvan : Generic (fun x => VanishesOn A (L x)
      (Kspace G A (W.dir (fun C => x (Sum.inl C))) T'))) :
    Generic (fun x => VanishesOn A (L x)
      (Kspace G A (W.dir (fun C => x (Sum.inl C))) (T'.erase t))) := by
  classical
  have hTA : ∀ s ∈ T', InT G A s := fun s hs => (Finset.mem_filter.1 (hT' hs)).2
  have hT'A : ∀ s ∈ T', s ∉ A := fun s hs => (hTA s hs).1
  obtain ⟨a, b, c, hab, hac, hbc, hN⟩ := Finset.card_eq_three.1 (card_N_of_isIsolate hG hti)
  have haN : a ∈ N G A t := by rw [hN]; simp
  have hbN : b ∈ N G A t := by rw [hN]; simp
  have hcN : c ∈ N G A t := by rw [hN]; simp
  have haA : a ∈ A := (loc_mem_N_iff.1 haN).2
  have hbA : b ∈ A := (loc_mem_N_iff.1 hbN).2
  have hcA : c ∈ A := (loc_mem_N_iff.1 hcN).2
  have htE : t ∉ T'.erase t := Finset.notMem_erase t T'
  have hins : insert t (T'.erase t) = T' := Finset.insert_erase ht
  have hsep : ∀ x ∈ A, ∀ y ∈ A, x ≠ y →
      Generic (fun z : ((forestGraph G A).ConnectedComponent ⊕ κ) → ℝ =>
        ∃ U ∈ Kspace G A (W.dir (fun C => z (Sum.inl C))) T', U x ≠ U y) := by
    intro x hx y hy hxy
    exact (separation hG hA W hW hT' hx hy hxy
      (fun ⟨Q, hQ, hQT, _, _⟩ => hnp Q hQ hQT)).inl
  have hP : Generic (fun z : ((forestGraph G A).ConnectedComponent ⊕ κ) → ℝ =>
      RowsIndep G A (W.dir (fun C => z (Sum.inl C))) T' ∧
      VanishesOn A (L z) (Kspace G A (W.dir (fun C => z (Sum.inl C))) T') ∧
      ((∃ U ∈ Kspace G A (W.dir (fun C => z (Sum.inl C))) T', U a ≠ U b) ∧
       (∃ U ∈ Kspace G A (W.dir (fun C => z (Sum.inl C))) T', U a ≠ U c) ∧
       (∃ U ∈ Kspace G A (W.dir (fun C => z (Sum.inl C))) T', U b ≠ U c)) ∧
      ∀ s ∈ T', ∀ s' ∈ T', s ≠ s' →
        cdet (W.dir (fun C => z (Sum.inl C)) s) (W.dir (fun C => z (Sum.inl C)) s') ≠ 0) :=
    ((rowsIndep_generic hG hA W hW).inl.mono fun z hz => hz.mono hT').and
      (hvan.and (((hsep a haA b hbA hab).and ((hsep a haA c hcA hac).and
        (hsep b hbA c hcA hbc))).and (generic_pairwise_cdet W hW hT')))
  refine (Generic.slice_update (Sum.inl (comp G A t)) hP).mono fun x hx => ?_
  obtain ⟨ψ₁, h₁, ψ₂, h₂, ψ₃, h₃, s₁₂, s₁₃, s₂₃⟩ := exists_three_phases hx
  simp only [Set.mem_setOf_eq] at h₁ h₂ h₃
  obtain ⟨hR1, hV1, ⟨hab1, hac1, hbc1⟩, hpar1⟩ := h₁
  obtain ⟨-, hV2, ⟨hab2, hac2, hbc2⟩, -⟩ := h₂
  obtain ⟨-, hV3, -, -⟩ := h₃
  -- directions after changing the phase of `t`
  have hcomp : ∀ s ∈ T'.erase t, comp G A s ≠ comp G A t := by
    intro s hs h
    exact (Finset.mem_erase.1 hs).1 (eq_of_comp_eq_of_isolate hti.2 h.symm).symm
  have hdir_ne : ∀ ψ : ℝ, ∀ s, comp G A s ≠ comp G A t →
      W.dir (fun C => Function.update x (Sum.inl (comp G A t)) ψ (Sum.inl C)) s =
        W.dir (fun C => x (Sum.inl C)) s := by
    intro ψ s hs
    simp only [HexWalk.dir, Function.update_of_ne
      (show (Sum.inl (comp G A s) : (forestGraph G A).ConnectedComponent ⊕ κ) ≠
        Sum.inl (comp G A t) by simpa using hs)]
  have hdir_t : ∀ ψ : ℝ,
      W.dir (fun C => Function.update x (Sum.inl (comp G A t)) ψ (Sum.inl C)) t =
        Complex.exp (↑ψ * Complex.I) * W.u t := by
    intro ψ
    simp only [HexWalk.dir, Function.update_self]
  have hLx : ∀ ψ : ℝ, L (Function.update x (Sum.inl (comp G A t)) ψ) = L x := fun ψ =>
    hL _ _ fun i hi => Function.update_of_ne hi _ _
  set R := combSpace G A (W.dir (fun C => x (Sum.inl C))) (T'.erase t) with hR
  have hRk : ∀ ψ : ℝ, combSpace G A
      (W.dir (fun C => Function.update x (Sum.inl (comp G A t)) ψ (Sum.inl C))) (T'.erase t) =
        R := fun ψ => combSpace_congr fun s hs => hdir_ne ψ s (hcomp s hs)
  have hut : W.u t ≠ 0 := W.loc_u_ne_zero hti.1
  -- the loads of `t` at the three phases
  have hLk : ∀ ψ : ℝ, VanishesOn A (L (Function.update x (Sum.inl (comp G A t)) ψ))
      (Kspace G A (W.dir (fun C => Function.update x (Sum.inl (comp G A t)) ψ (Sum.inl C))) T') →
      ∃ α β : ℝ, L x - muIso a b c (α • (Complex.exp (↑ψ * Complex.I) * W.u t),
          β • (Complex.exp (↑ψ * Complex.I) * W.u t)) ∈ R := by
    intro ψ hψ
    have h1 := (vanishesOn_iff_mem_combSpace hT'A _).1 hψ
    rw [hLx, ← hins, mem_combSpace_insert_iso htE hN hab hac hbc, hdir_t] at h1
    rw [← hRk ψ]
    exact h1
  -- a pair load `n₀[x'] - n₀[y']` is not in `R`
  have hpairF : ∀ n₀ : ℂ, n₀ ≠ 0 → ∀ x' ∈ N G A t, ∀ y' ∈ N G A t, x' ≠ y' →
      (∃ U ∈ Kspace G A (W.dir (fun C => Function.update x (Sum.inl (comp G A t)) ψ₁
        (Sum.inl C))) T', U x' ≠ U y') →
      (∃ U ∈ Kspace G A (W.dir (fun C => Function.update x (Sum.inl (comp G A t)) ψ₂
        (Sum.inl C))) T', U x' ≠ U y') →
      ∀ r : ℝ, r ≠ 0 → r • (single x' n₀ - single y' n₀) ∈ R → False := by
    intro n₀ hn₀ x' hx'N y' hy'N hx'y' hs1 hs2 r hr hmem
    have hmem' : single x' n₀ - single y' n₀ ∈ R := by
      have := R.smul_mem r⁻¹ hmem
      rwa [inv_smul_smul₀ hr] at this
    have hsepψ : ∀ ψ : ℝ, (∃ U ∈ Kspace G A (W.dir (fun C =>
          Function.update x (Sum.inl (comp G A t)) ψ (Sum.inl C))) T', U x' ≠ U y') →
        cdet n₀ (Complex.exp (↑ψ * Complex.I) * W.u t) ≠ 0 → False := by
      intro ψ hsepxy hcd
      refine not_sep_of_two (loc_mem_N_iff.1 hx'N).2 (loc_mem_N_iff.1 hy'N).2 hsepxy hcd ?_ ?_
      · rw [← hins]
        refine combSpace_le_insert htE ?_
        rw [hRk ψ]
        exact hmem'
      · rw [← hdir_t ψ]
        exact pair_row_mem ht hx'N hy'N hx'y'
    by_cases hc1 : cdet n₀ (Complex.exp (↑ψ₁ * Complex.I) * W.u t) = 0
    · by_cases hc2 : cdet n₀ (Complex.exp (↑ψ₂ * Complex.I) * W.u t) = 0
      · apply cdet_exp_ne_zero hut s₁₂
        refine cdet_eq_zero_of_parallel hn₀ ?_ ?_
        · rw [cdet_swap, hc1, neg_zero]
        · rw [cdet_swap, hc2, neg_zero]
      · exact hsepψ ψ₂ hs2 hc2
    · exact hsepψ ψ₁ hs1 hc1
  -- `hZ2`: `dim Z ≤ 1`
  have hZ2 : ∀ ζ ζ' : ℂ × ℂ, muIso a b c ζ ∈ R → muIso a b c ζ' ∈ R →
      ζ = 0 ∨ ∃ s : ℝ, ζ' = s • ζ := by
    intro ζ ζ' hζ hζ'
    have hu₁ : Complex.exp (↑ψ₁ * Complex.I) * W.u t ≠ 0 :=
      mul_ne_zero (Complex.exp_ne_zero _) hut
    refine dep_of_inf_sup (R.comap (muIso a b c)) hu₁ ?_ ?_ hζ hζ'
    · intro α β hαβ
      rw [Submodule.mem_comap] at hαβ
      set c₀ : V → ℝ := fun d => if d = a then α else if d = b then β else -(α + β) with hc₀
      have e1 : c₀ a = α := by simp [c₀]
      have e2 : c₀ b = β := by simp [c₀, hab.symm]
      have e3 : c₀ c = -(α + β) := by simp [c₀, hac.symm, hbc.symm]
      have hsum : ∑ d ∈ N G A t, c₀ d = 0 := by
        rw [hN, Finset.sum_insert (by simp [hab, hac]), Finset.sum_pair hbc, e1, e2, e3]
        ring
      have hrow : rowLoad (W.dir (fun C => Function.update x (Sum.inl (comp G A t)) ψ₁
          (Sum.inl C)) t) (N G A t) c₀ = muIso a b c (α • (Complex.exp (↑ψ₁ * Complex.I) *
            W.u t), β • (Complex.exp (↑ψ₁ * Complex.I) * W.u t)) := by
        rw [hN, rowLoad_triple hab hac hbc (by rw [e1, e2, e3]), e1, e2, muIso_apply, hdir_t]
      have hz := hR1
      rw [← hins] at hz
      have := hz.coeff_insert htE hsum (by rw [hrow, hRk ψ₁]; exact hαβ)
      exact ⟨e1 ▸ this a haN, e2 ▸ this b hbN⟩
    · obtain ⟨n, hn⟩ := exists_not_mem_combSpace haA hcA hac1
      refine ⟨n, fun α β hmem => hn ?_⟩
      rw [Submodule.mem_comap, map_sub] at hmem
      have hμn : muIso a b c (n, 0) = single a n - single c n := by
        rw [muIso_apply]; simp [single_zero']
      rw [hμn] at hmem
      rw [← hins, mem_combSpace_insert_iso htE hN hab hac hbc]
      refine ⟨α, β, ?_⟩
      rw [hdir_t, hRk ψ₁]
      exact hmem
  -- `hZ1`: the claim of the paper (`v₁, v₂` are linearly independent)
  have hZ1 : ∀ ζ : ℂ × ℂ, muIso a b c ζ ∈ R → ζ ≠ 0 → cdet ζ.1 ζ.2 ≠ 0 := by
    rintro ⟨z₁, z₂⟩ hζ hne hcd
    obtain ⟨n₀, γa, γb, hn₀, hγ, rfl, rfl⟩ : ∃ n₀ : ℂ, ∃ γa γb : ℝ, n₀ ≠ 0 ∧
        (γa ≠ 0 ∨ γb ≠ 0) ∧ z₁ = γa • n₀ ∧ z₂ = γb • n₀ := by
      by_cases h1 : z₁ = 0
      · have h2 : z₂ ≠ 0 := fun h2 => hne (by rw [h1, h2]; rfl)
        exact ⟨z₂, 0, 1, h2, Or.inr one_ne_zero, by rw [h1, zero_smul], by rw [one_smul]⟩
      · obtain ⟨γ, hγ⟩ := eq_smul_of_cdet_eq_zero h1 hcd
        exact ⟨z₁, 1, γ, h1, Or.inl one_ne_zero, by rw [one_smul], hγ⟩
    by_cases hγa : γa = 0
    · subst hγa
      have hγb : γb ≠ 0 := hγ.resolve_left (fun h => h rfl)
      refine hpairF n₀ hn₀ b hbN c hcN hbc hbc1 hbc2 γb hγb ?_
      have e : ((0 : ℝ) • n₀, γb • n₀) = γb • ((0 : ℂ), n₀) := by ext <;> simp
      have e2 : muIso a b c ((0 : ℂ), n₀) = single b n₀ - single c n₀ := by
        rw [muIso_apply]; simp [single_zero']
      rw [e, map_smul, e2] at hζ
      exact hζ
    by_cases hγb : γb = 0
    · subst hγb
      refine hpairF n₀ hn₀ a haN c hcN hac hac1 hac2 γa hγa ?_
      have e : (γa • n₀, (0 : ℝ) • n₀) = γa • (n₀, (0 : ℂ)) := by ext <;> simp
      have e2 : muIso a b c (n₀, (0 : ℂ)) = single a n₀ - single c n₀ := by
        rw [muIso_apply]; simp [single_zero']
      rw [e, map_smul, e2] at hζ
      exact hζ
    by_cases hγc : γa + γb = 0
    · have hγb' : γb = -γa := by linarith
      refine hpairF n₀ hn₀ a haN b hbN hab hab1 hab2 γa hγa ?_
      have e : (γa • n₀, γb • n₀) = γa • (n₀, -n₀) := by ext <;> simp [hγb', neg_smul]
      have e2 : muIso a b c (n₀, -n₀) = single a n₀ - single b n₀ := by
        rw [muIso_apply]; simp [single_zero', single_neg', sub_eq_add_neg]
      rw [e, map_smul, e2] at hζ
      exact hζ
    -- all three coefficients non-zero
    refine isolate_obstruction hG hA (fun s hs => hT' (Finset.mem_of_mem_erase hs)) hti htE hN
      hab hac hbc (u := W.dir (fun C => x (Sum.inl C))) ?_ ?_ hn₀ hγa hγb hγc hζ
    · intro s hs
      unfold HexWalk.dir
      exact mul_ne_zero (Complex.exp_ne_zero _)
        (W.loc_u_ne_zero (hT'A s (Finset.mem_of_mem_erase hs)))
    · intro s hs s' hs' hss'
      have h := hpar1 s (Finset.mem_of_mem_erase hs) s' (Finset.mem_of_mem_erase hs') hss'
      rwa [hdir_ne ψ₁ s (hcomp s hs), hdir_ne ψ₁ s' (hcomp s' hs')] at h
  exact vanishesOn_of_mem_combSpace (core_removal R (muIso a b c) (L x) hZ1 hZ2
    (cdet_exp_ne_zero hut s₁₂) (cdet_exp_ne_zero hut s₁₃) (cdet_exp_ne_zero hut s₂₃)
    (hLk ψ₁ hV1) (hLk ψ₂ hV2) (hLk ψ₃ hV3))

end FaithfulUnitDistance
