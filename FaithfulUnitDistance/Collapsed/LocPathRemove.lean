module

public import FaithfulUnitDistance.Collapsed.LocPath

@[expose] public section

/-!
# Removal of a path component (Lemma 3.16 of the paper), the analytic part

* `path_obstruction`: the special load (17)
  `γ (n[i] - n[j]) + γ' ((ρ n)[k] - (ρ n)[l])` with `γ, γ' ≠ 0` is not a combination of the rows
  of `T' \ {e, f}`; the proof derives the hypotheses of `path_combinatorics` from such a
  combination.
* `remove_path`: **Lemma 3.16**.

See `LocPath` for the formulation and the deviations from the paper.
-/

namespace FaithfulUnitDistance

open SimpleGraph Finset Complex
open scoped InnerProductSpace ComplexConjugate

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
  {A : Finset V}

/-- **The main step of Lemma 3.16.** Let `e, f ∈ T'` be mates with `N_e = {i, j}`,
`N_f = {k, l}` and `u_f = ρ u_e`. If the directions of `T' \ {e, f}` are pairwise non-parallel,
and `ρ u_s ∦ u_{s'}` for elements of different components, then the special load (17) with
`γ, γ' ≠ 0` is not a combination of the rows of `T' \ {e, f}`. -/
theorem path_obstruction (hG : IsCubicGirthFive G) (hA : IsMinimumSet G A) (W : HexWalk G A)
    (hW : W.Compatible) {T' : Finset V}
    (hterm : ∀ s ∈ T', IsTerminal G A s) (hcl : ClosedUnderMates G A T')
    (hnp : ∀ Q, IsPacket G A Q → ¬ ContainsPacket G T' Q) {e f : V} (he : e ∈ T')
    (hf : f ∈ T') (hef : AreMates G A e f) {i j k l : V} (hNe : N G A e = {i, j})
    (hNf : N G A f = {k, l}) (hij : i ≠ j) (hkl : k ≠ l) {ρ : ℂ} (hρ : W.u f = ρ * W.u e)
    (hρim : ρ.im ≠ 0) (φ : Phase G A)
    (hpar : ∀ s ∈ (T'.erase e).erase f, ∀ s' ∈ (T'.erase e).erase f, s ≠ s' →
      cdet (W.dir φ s) (W.dir φ s') ≠ 0)
    (hrot : ∀ s ∈ (T'.erase e).erase f, ∀ s' ∈ (T'.erase e).erase f,
      comp G A s ≠ comp G A s' → cdet (ρ * W.dir φ s) (W.dir φ s') ≠ 0)
    {n : ℂ} (hn : n ≠ 0) {γ γ' : ℝ} (hγ : γ ≠ 0) (hγ' : γ' ≠ 0)
    (hmem : muPath i j k l ρ (γ • n, γ' • n) ∈
      combSpace G A (W.dir φ) ((T'.erase e).erase f)) : False := by
  classical
  obtain ⟨T'', hT''⟩ : ∃ T'' : Finset V, T'' = (T'.erase e).erase f := ⟨_, rfl⟩
  rw [← hT''] at hpar hrot hmem
  have hT''T : ∀ s ∈ T'', s ∈ T' := fun s hs => by
    rw [hT''] at hs; exact Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hs)
  have heT : e ∉ T'' := by
    rw [hT'']; intro h; exact (Finset.mem_erase.1 (Finset.mem_of_mem_erase h)).1 rfl
  have hfT : f ∉ T'' := by rw [hT'']; exact Finset.notMem_erase f _
  have hne_ef : e ≠ f := hef.2.2.1
  obtain ⟨c, hc⟩ := hmem
  set ℓ := muPath i j k l ρ (γ • n, γ' • n) with hℓ
  have hu : ∀ s ∈ T'', W.dir φ s ≠ 0 := fun s hs =>
    mul_ne_zero (Complex.exp_ne_zero _) (W.loc_u_ne_zero (hterm s (hT''T s hs)).1)
  have hρ0 : ρ ≠ 0 := fun h => hρim (by rw [h, Complex.zero_im])
  have hnρ : cdet n (ρ * n) ≠ 0 := by
    rw [cdet_mul_self]; exact mul_ne_zero (Complex.normSq_pos.2 hn).ne' hρim
  have hind : ∀ a b : ℝ, a • n + b • (ρ * n) = 0 → a = 0 ∧ b = 0 := by
    intro a b h
    have h1 : cdet n (a • n + b • (ρ * n)) = 0 := by rw [h]; simp [cdet]
    rw [cdet_add_right, cdet_smul_right, cdet_smul_right, cdet_self, mul_zero, zero_add] at h1
    have hb : b = 0 := (mul_eq_zero.1 h1).resolve_right hnρ
    subst hb
    rw [zero_smul, add_zero] at h
    exact ⟨(smul_eq_zero.1 h).resolve_right hn, rfl⟩
  -- the values of the load
  have hℓval : ∀ d, ∃ a b : ℝ, ℓ d = a • n + b • (ρ * n) ∧ (a ≠ 0 ↔ d ∈ N G A e) ∧
      (b ≠ 0 ↔ d ∈ N G A f) := by
    intro d
    refine ⟨(if d = i then γ else 0) - (if d = j then γ else 0),
      (if d = k then γ' else 0) - (if d = l then γ' else 0), ?_, ?_, ?_⟩
    · simp only [hℓ, muPath_apply, single, Pi.add_apply, Pi.sub_apply, Pi.single_apply,
        Complex.real_smul]
      split_ifs <;> push_cast <;> ring
    · rw [hNe, Finset.mem_insert, Finset.mem_singleton]
      by_cases h1 : d = i
      · rw [if_pos h1, if_neg (fun h => hij (h1.symm.trans h)), sub_zero]
        exact ⟨fun _ => Or.inl h1, fun _ => hγ⟩
      · by_cases h2 : d = j
        · rw [if_neg h1, if_pos h2, zero_sub]
          exact ⟨fun _ => Or.inr h2, fun _ => neg_ne_zero.2 hγ⟩
        · rw [if_neg h1, if_neg h2, sub_zero]
          exact ⟨fun h => absurd rfl h, fun h => False.elim (h.elim h1 h2)⟩
    · rw [hNf, Finset.mem_insert, Finset.mem_singleton]
      by_cases h1 : d = k
      · rw [if_pos h1, if_neg (fun h => hkl (h1.symm.trans h)), sub_zero]
        exact ⟨fun _ => Or.inl h1, fun _ => hγ'⟩
      · by_cases h2 : d = l
        · rw [if_neg h1, if_pos h2, zero_sub]
          exact ⟨fun _ => Or.inr h2, fun _ => neg_ne_zero.2 hγ'⟩
        · rw [if_neg h1, if_neg h2, sub_zero]
          exact ⟨fun h => absurd rfl h, fun h => False.elim (h.elim h1 h2)⟩
  have hℓe : ∀ d, d ∈ N G A e → d ∉ N G A f → ∃ r : ℝ, r ≠ 0 ∧ ℓ d = r • n := by
    intro d hde hdf
    obtain ⟨a, b, hℓd, ha, hb⟩ := hℓval d
    have hb0 : b = 0 := not_not.1 (mt hb.1 hdf)
    exact ⟨a, ha.2 hde, by rw [hℓd, hb0, zero_smul, add_zero]⟩
  have hℓf : ∀ d, d ∈ N G A f → d ∉ N G A e → ∃ r : ℝ, r ≠ 0 ∧ ℓ d = r • (ρ * n) := by
    intro d hdf hde
    obtain ⟨a, b, hℓd, ha, hb⟩ := hℓval d
    have ha0 : a = 0 := not_not.1 (mt ha.1 hde)
    exact ⟨b, hb.2 hdf, by rw [hℓd, ha0, zero_smul, zero_add]⟩
  -- the coefficients of a terminal row
  have hcoef : ∀ s ∈ T'', ∀ a ∈ N G A s, (c s a ≠ 0 ↔ ∃ b ∈ N G A s, c s b ≠ 0) := by
    intro s hs a ha
    refine ⟨fun h => ⟨a, ha, h⟩, fun ⟨b, hb, hcb⟩ => ?_⟩
    obtain ⟨a', haa', hNs⟩ := loc_exists_N_eq_pair hG (hterm s (hT''T s hs)) ha
    have hsum := hc.1 s hs
    rw [hNs, Finset.sum_pair haa'] at hsum
    rw [hNs, Finset.mem_insert, Finset.mem_singleton] at hb
    rcases hb with rfl | rfl
    · exact hcb
    · intro h0
      rw [h0, zero_add] at hsum
      exact hcb hsum
  -- the edges of the graph of active labels
  obtain ⟨E, hEdef⟩ : ∃ E : Finset V,
      E = insert e (insert f (T''.filter fun s => ∃ a ∈ N G A s, c s a ≠ 0)) := ⟨_, rfl⟩
  have memE : ∀ s, s ∈ E ↔ s = e ∨ s = f ∨ (s ∈ T'' ∧ ∃ a ∈ N G A s, c s a ≠ 0) := by
    intro s; rw [hEdef, Finset.mem_insert, Finset.mem_insert, Finset.mem_filter]
  have heE : e ∈ E := (memE e).2 (Or.inl rfl)
  have hfE : f ∈ E := (memE f).2 (Or.inr (Or.inl rfl))
  have hEsub : E ⊆ T' := by
    intro s hs
    rcases (memE s).1 hs with h | h | ⟨h, -⟩
    · rw [h]; exact he
    · rw [h]; exact hf
    · exact hT''T s h
  have hmemE : ∀ d s, (s ∈ E ∧ d ∈ N G A s) ↔
      (s ∈ locActAt G A T'' c d ∨ (s = e ∧ d ∈ N G A e) ∨ (s = f ∧ d ∈ N G A f)) := by
    intro d s
    rw [memE, mem_locActAt]
    constructor
    · rintro ⟨h | h | ⟨hs, hex⟩, hd⟩
      · exact Or.inr (Or.inl ⟨h, h ▸ hd⟩)
      · exact Or.inr (Or.inr ⟨h, h ▸ hd⟩)
      · exact Or.inl ⟨hs, hd, (hcoef s hs d hd).2 hex⟩
    · rintro (⟨hs, hd, hcd⟩ | ⟨h, hd⟩ | ⟨h, hd⟩)
      · exact ⟨Or.inr (Or.inr ⟨hs, d, hd, hcd⟩), hd⟩
      · exact ⟨Or.inl h, h ▸ hd⟩
      · exact ⟨Or.inr (Or.inl h), h ▸ hd⟩
  have hF0 : ∀ d, d ∉ N G A e → d ∉ N G A f →
      (E.filter fun s => d ∈ N G A s) = locActAt G A T'' c d := by
    intro d h1 h2
    ext s
    rw [Finset.mem_filter, hmemE]
    tauto
  have hFe : ∀ d, d ∈ N G A e → d ∉ N G A f →
      (E.filter fun s => d ∈ N G A s) = insert e (locActAt G A T'' c d) := by
    intro d h1 h2
    ext s
    rw [Finset.mem_filter, hmemE, Finset.mem_insert]
    tauto
  have hFf : ∀ d, d ∈ N G A f → d ∉ N G A e →
      (E.filter fun s => d ∈ N G A s) = insert f (locActAt G A T'' c d) := by
    intro d h1 h2
    ext s
    rw [Finset.mem_filter, hmemE, Finset.mem_insert]
    tauto
  have hFef : ∀ d, d ∈ N G A e → d ∈ N G A f →
      (E.filter fun s => d ∈ N G A s) = insert e (insert f (locActAt G A T'' c d)) := by
    intro d h1 h2
    ext s
    rw [Finset.mem_filter, hmemE, Finset.mem_insert, Finset.mem_insert]
    tauto
  have heA : ∀ d, e ∉ locActAt G A T'' c d := fun d h => heT (mem_locActAt.1 h).1
  have hfA : ∀ d, f ∉ locActAt G A T'' c d := fun d h => hfT (mem_locActAt.1 h).1
  -- degrees two and three
  have hdegP : ∀ d ∈ A, (∃ s ∈ E, d ∈ N G A s) →
      (E.filter fun s => d ∈ N G A s).card = 3 ∨
        ((E.filter fun s => d ∈ N G A s).card = 2 ∧
          ((d ∈ N G A e ∧ d ∉ N G A f) ∨ (d ∈ N G A f ∧ d ∉ N G A e))) := by
    rintro d hd ⟨s, hsE, hds⟩
    obtain ⟨a, b, hℓd, ha, hb⟩ := hℓval d
    have hsum := locActAt_sum hc hd
    have hnbr3 : (G.neighborFinset d).card = 3 := by
      rw [SimpleGraph.card_neighborFinset_eq_degree, hG.cubic d]
    have hsubN : locActAt G A T'' c d ⊆ G.neighborFinset d := locActAt_subset
    have hne_act : ℓ d ≠ 0 → (locActAt G A T'' c d).Nonempty := by
      intro h
      rw [← Finset.ne_empty_iff_nonempty]
      intro h0
      rw [h0, Finset.sum_empty] at hsum
      exact h hsum.symm
    have hadjN : ∀ t, d ∈ N G A t → t ∈ G.neighborFinset d := fun t h => by
      rw [SimpleGraph.mem_neighborFinset]; exact (loc_mem_N_iff.1 h).1.symm
    by_cases hde : d ∈ N G A e <;> by_cases hdf : d ∈ N G A f
    · left
      have hℓ0 : ℓ d ≠ 0 := fun h0 => by rw [hℓd] at h0; exact ha.2 hde (hind a b h0).1
      rw [hFef d hde hdf, Finset.card_insert_of_notMem (by simp [hne_ef, heA d]),
        Finset.card_insert_of_notMem (hfA d)]
      have hsub : locActAt G A T'' c d ⊆ ((G.neighborFinset d).erase e).erase f := fun s hs =>
        Finset.mem_erase.2 ⟨fun h => hfA d (h ▸ hs),
          Finset.mem_erase.2 ⟨fun h => heA d (h ▸ hs), hsubN hs⟩⟩
      have h1 := Finset.card_le_card hsub
      rw [Finset.card_erase_of_mem (Finset.mem_erase.2 ⟨Ne.symm hne_ef, hadjN f hdf⟩),
        Finset.card_erase_of_mem (hadjN e hde), hnbr3] at h1
      have h2 := (hne_act hℓ0).card_pos
      omega
    · have hℓ0 : ℓ d ≠ 0 := fun h0 => by rw [hℓd] at h0; exact ha.2 hde (hind a b h0).1
      rw [hFe d hde hdf, Finset.card_insert_of_notMem (heA d)]
      have hsub : locActAt G A T'' c d ⊆ (G.neighborFinset d).erase e := fun s hs =>
        Finset.mem_erase.2 ⟨fun h => heA d (h ▸ hs), hsubN hs⟩
      have h1 := Finset.card_le_card hsub
      rw [Finset.card_erase_of_mem (hadjN e hde), hnbr3] at h1
      have h2 := (hne_act hℓ0).card_pos
      rcases (show (locActAt G A T'' c d).card = 1 ∨ (locActAt G A T'' c d).card = 2 by omega) with
        h | h
      · right; exact ⟨by rw [h], Or.inl ⟨hde, hdf⟩⟩
      · left; rw [h]
    · have hℓ0 : ℓ d ≠ 0 := fun h0 => by rw [hℓd] at h0; exact hb.2 hdf (hind a b h0).2
      rw [hFf d hdf hde, Finset.card_insert_of_notMem (hfA d)]
      have hsub : locActAt G A T'' c d ⊆ (G.neighborFinset d).erase f := fun s hs =>
        Finset.mem_erase.2 ⟨fun h => hfA d (h ▸ hs), hsubN hs⟩
      have h1 := Finset.card_le_card hsub
      rw [Finset.card_erase_of_mem (hadjN f hdf), hnbr3] at h1
      have h2 := (hne_act hℓ0).card_pos
      rcases (show (locActAt G A T'' c d).card = 1 ∨ (locActAt G A T'' c d).card = 2 by omega) with
        h | h
      · right; exact ⟨by rw [h], Or.inr ⟨hdf, hde⟩⟩
      · left; rw [h]
    · left
      rw [hF0 d hde hdf]
      have hℓ0 : ℓ d = 0 := by
        rw [hℓd, show a = 0 from not_not.1 (mt ha.1 hde), show b = 0 from not_not.1 (mt hb.1 hdf),
          zero_smul, zero_smul, add_zero]
      have hact : (locActAt G A T'' c d).Nonempty := by
        rcases (hmemE d s).1 ⟨hsE, hds⟩ with h | ⟨-, h⟩ | ⟨-, h⟩
        · exact ⟨s, h⟩
        · exact absurd h hde
        · exact absurd h hdf
      rw [locActAt_eq_neighborFinset hG hc hu hpar hd hℓ0 hact, hnbr3]
  -- a vertex of degree two has one label besides `e` or `f`, parallel to `n` or `ρ n`
  have hdeg2 : ∀ (t : V) (w : ℂ) (d : V), d ∈ A → t ∉ T'' →
      (E.filter fun s => d ∈ N G A s) = insert t (locActAt G A T'' c d) →
      (E.filter fun s => d ∈ N G A s).card = 2 → (∃ r : ℝ, r ≠ 0 ∧ ℓ d = r • w) →
      ∃ s, locActAt G A T'' c d = {s} ∧ cdet (W.dir φ s) w = 0 := by
    rintro t w d hd htT hF h2 ⟨r, hr, hℓd⟩
    have htA : t ∉ locActAt G A T'' c d := fun h => htT (mem_locActAt.1 h).1
    rw [hF, Finset.card_insert_of_notMem htA] at h2
    obtain ⟨s, hs⟩ := Finset.card_eq_one.1 (by omega : (locActAt G A T'' c d).card = 1)
    refine ⟨s, hs, ?_⟩
    have hsum := locActAt_sum hc hd
    rw [hs, Finset.sum_singleton, hℓd] at hsum
    exact cdet_eq_zero_of_smul_eq hr hsum
  -- at most one vertex of degree two on each of `e, f`
  have hHgen : ∀ (t : V) (w : ℂ), t ∈ T' → t ∉ T'' → w ≠ 0 → ∀ d₁ d₂, d₁ ∈ N G A t →
      d₂ ∈ N G A t → (∃ s₁, locActAt G A T'' c d₁ = {s₁} ∧ cdet (W.dir φ s₁) w = 0) →
      (∃ s₂, locActAt G A T'' c d₂ = {s₂} ∧ cdet (W.dir φ s₂) w = 0) → d₁ = d₂ := by
    rintro t w ht htT hw d₁ d₂ h₁ h₂ ⟨s₁, hs₁, hc₁⟩ ⟨s₂, hs₂, hc₂⟩
    by_contra hne
    have hm₁ := mem_locActAt.1 (show s₁ ∈ locActAt G A T'' c d₁ by rw [hs₁]; exact Finset.mem_singleton_self _)
    have hm₂ := mem_locActAt.1 (show s₂ ∈ locActAt G A T'' c d₂ by rw [hs₂]; exact Finset.mem_singleton_self _)
    have h12 : s₁ = s₂ := by
      by_contra h
      exact hpar s₁ hm₁.1 s₂ hm₂.1 h (cdet_eq_zero_of_parallel hw hc₁ hc₂)
    rw [← h12] at hm₂
    have hTs := hterm s₁ (hT''T s₁ hm₁.1)
    have hN1 := locN_eq_pair hG hTs hm₁.2.1 hm₂.2.1 hne
    have hN2 := locN_eq_pair hG (hterm t ht) h₁ h₂ hne
    have := PiEdge.unique hG ⟨hterm t ht, hne, hN2⟩ ⟨hTs, hne, hN1⟩
    exact htT (by rw [this]; exact hm₁.1)
  have hHe : ∀ d₁ d₂, (E.filter fun s => d₁ ∈ N G A s).card = 2 →
      (E.filter fun s => d₂ ∈ N G A s).card = 2 → d₁ ∈ N G A e → d₂ ∈ N G A e →
      d₁ ∉ N G A f → d₂ ∉ N G A f → d₁ = d₂ := by
    intro d₁ d₂ h₁ h₂ he₁ he₂ hf₁ hf₂
    exact hHgen e n he heT hn d₁ d₂ he₁ he₂
      (hdeg2 e n d₁ (loc_mem_N_iff.1 he₁).2 heT (hFe d₁ he₁ hf₁) h₁ (hℓe d₁ he₁ hf₁))
      (hdeg2 e n d₂ (loc_mem_N_iff.1 he₂).2 heT (hFe d₂ he₂ hf₂) h₂ (hℓe d₂ he₂ hf₂))
  have hHf : ∀ d₁ d₂, (E.filter fun s => d₁ ∈ N G A s).card = 2 →
      (E.filter fun s => d₂ ∈ N G A s).card = 2 → d₁ ∈ N G A f → d₂ ∈ N G A f →
      d₁ ∉ N G A e → d₂ ∉ N G A e → d₁ = d₂ := by
    intro d₁ d₂ h₁ h₂ hf₁ hf₂ he₁ he₂
    exact hHgen f (ρ * n) hf hfT (mul_ne_zero hρ0 hn) d₁ d₂ hf₁ hf₂
      (hdeg2 f (ρ * n) d₁ (loc_mem_N_iff.1 hf₁).2 hfT (hFf d₁ hf₁ he₁) h₁ (hℓf d₁ hf₁ he₁))
      (hdeg2 f (ρ * n) d₂ (loc_mem_N_iff.1 hf₂).2 hfT (hFf d₂ hf₂ he₂) h₂ (hℓf d₂ hf₂ he₂))
  -- the second edges at the vertices of degree two are mates with equal shifts
  have hmateP : ∀ u v e' f', u ∈ N G A e → u ∉ N G A f → v ∈ N G A f → v ∉ N G A e →
      (E.filter fun s => u ∈ N G A s) = {e, e'} → (E.filter fun s => v ∈ N G A s) = {f, f'} →
      e' ≠ e → f' ≠ f → AreMates G A e' f' ∧ (IsPosShift W.u e f ↔ IsPosShift W.u e' f') := by
    intro u v e' f' hue huf hvf hve hEu hEv he'e hf'f
    have huA : u ∈ A := (loc_mem_N_iff.1 hue).2
    have hvA : v ∈ A := (loc_mem_N_iff.1 hvf).2
    have h2u : (E.filter fun s => u ∈ N G A s).card = 2 := by
      rw [hEu, Finset.card_pair (Ne.symm he'e)]
    have h2v : (E.filter fun s => v ∈ N G A s).card = 2 := by
      rw [hEv, Finset.card_pair (Ne.symm hf'f)]
    obtain ⟨s₁, hs₁, hc₁⟩ := hdeg2 e n u huA heT (hFe u hue huf) h2u (hℓe u hue huf)
    obtain ⟨s₂, hs₂, hc₂⟩ := hdeg2 f (ρ * n) v hvA hfT (hFf v hvf hve) h2v (hℓf v hvf hve)
    have he's : e' = s₁ := by
      have h : e' ∈ insert e (locActAt G A T'' c u) := by rw [← hFe u hue huf, hEu]; simp
      rw [Finset.mem_insert, hs₁, Finset.mem_singleton] at h
      exact h.resolve_left he'e
    have hf's : f' = s₂ := by
      have h : f' ∈ insert f (locActAt G A T'' c v) := by rw [← hFf v hvf hve, hEv]; simp
      rw [Finset.mem_insert, hs₂, Finset.mem_singleton] at h
      exact h.resolve_left hf'f
    rw [← he's] at hs₁ hc₁
    rw [← hf's] at hs₂ hc₂
    have he'T : e' ∈ T'' := (mem_locActAt.1 (show e' ∈ locActAt G A T'' c u by rw [hs₁]; simp)).1
    have hf'T : f' ∈ T'' := (mem_locActAt.1 (show f' ∈ locActAt G A T'' c v by rw [hs₂]; simp)).1
    have hdir_e' : W.dir φ e' ≠ 0 := hu e' he'T
    have hne' : e' ≠ f' := by
      intro h
      rw [← h] at hc₂
      apply hnρ
      refine cdet_eq_zero_of_parallel hdir_e' ?_ ?_
      · rw [cdet_swap, hc₁, neg_zero]
      · rw [cdet_swap, hc₂, neg_zero]
    obtain ⟨α, hα⟩ := eq_smul_of_cdet_eq_zero hn
      (show cdet n (W.dir φ e') = 0 by rw [cdet_swap, hc₁, neg_zero])
    have hρe' : ρ * W.dir φ e' = α • (ρ * n) := by rw [hα, mul_smul_comm]
    have hcd0 : cdet (ρ * W.dir φ e') (W.dir φ f') = 0 := by
      rw [hρe', cdet_smul_left, cdet_swap, hc₂, neg_zero, mul_zero]
    have hC : comp G A e' = comp G A f' := by
      by_contra hC
      exact hrot e' he'T f' hf'T hC hcd0
    have hTe' := hterm e' (hT''T e' he'T)
    have hTf' := hterm f' (hT''T f' hf'T)
    refine ⟨⟨hTe', hTf', hne', hC⟩, ?_⟩
    have hcd1 : cdet (ρ * W.u e') (W.u f') = 0 := by
      have h := hcd0
      unfold HexWalk.dir at h
      rw [← hC, mul_left_comm, cdet_exp_mul_exp_mul] at h
      exact h
    have hρu : ρ * W.u e' ≠ 0 := mul_ne_zero hρ0 (W.loc_u_ne_zero hTe'.1)
    obtain ⟨r, hr⟩ := eq_smul_of_cdet_eq_zero hρu hcd1
    have hnormρ : ‖ρ‖ = 1 := by
      have h := congrArg norm hρ
      rw [norm_mul, W.norm_u f hef.2.1.1, W.norm_u e hef.1.1, mul_one] at h
      exact h.symm
    have hr1 : r = 1 ∨ r = -1 := by
      have h := congrArg norm hr
      rw [W.norm_u f' hTf'.1, norm_smul, norm_mul, hnormρ, W.norm_u e' hTe'.1, mul_one,
        mul_one, Real.norm_eq_abs] at h
      exact (abs_eq zero_le_one).1 h.symm
    have hsh' : W.u f' = ρ * W.u e' ∨ W.u f' = -(ρ * W.u e') := by
      rcases hr1 with rfl | rfl
      · left; rw [hr, one_smul]
      · right; rw [hr, neg_smul, one_smul]
    rw [pos_iff_rho (W.loc_u_ne_zero hef.1.1) (Or.inl hρ), pos_iff_rho (W.loc_u_ne_zero hTe'.1) hsh']
  exact path_combinatorics hG hA W hW hterm hcl hnp hef hEsub heE hfE
    (fun d => (E.filter fun s => d ∈ N G A s).card) (fun _ => rfl) hdegP hHe hHf hmateP

/-! ## Lemma 3.16 -/

/-- **Lemma 3.16 (removal of a path component).** Let the walks be compatible, let `T' ⊆ T` be a
set of terminals that is closed under mates and contains no packet, and let `e, f ∈ T'` be mates.
Let `L` be a load depending on parameters `x : (components ⊕ κ) → ℝ`, independently of the
coordinate of the component of `e, f`. If `L x` vanishes on `K(T')` for generic `x`, then it
vanishes on `K(T' \ {e, f})` for generic `x`. -/
theorem remove_path (hG : IsCubicGirthFive G) (hA : IsMinimumSet G A) (W : HexWalk G A)
    (hW : W.Compatible) {T' : Finset V} (hT' : T' ⊆ Tset G A)
    (hterm : ∀ s ∈ T', IsTerminal G A s) (hcl : ClosedUnderMates G A T')
    (hnp : ∀ Q, IsPacket G A Q → ¬ ContainsPacket G T' Q) {e f : V} (he : e ∈ T')
    (hf : f ∈ T') (hef : AreMates G A e f) {κ : Type} [Fintype κ]
    (L : (((forestGraph G A).ConnectedComponent ⊕ κ) → ℝ) → V → ℂ)
    (hL : ∀ x y, (∀ i, i ≠ Sum.inl (comp G A e) → x i = y i) → L x = L y)
    (hvan : Generic (fun x => VanishesOn A (L x)
      (Kspace G A (W.dir (fun C => x (Sum.inl C))) T'))) :
    Generic (fun x => VanishesOn A (L x)
      (Kspace G A (W.dir (fun C => x (Sum.inl C))) ((T'.erase e).erase f))) := by
  classical
  have hTA : ∀ s ∈ T', InT G A s := fun s hs => (Finset.mem_filter.1 (hT' hs)).2
  have hT'A : ∀ s ∈ T', s ∉ A := fun s hs => (hTA s hs).1
  have hne : e ≠ f := hef.2.2.1
  obtain ⟨i, j, hij, hNe⟩ := Finset.card_eq_two.1 (card_N_of_isTerminal hG hef.1)
  obtain ⟨k, l, hkl, hNf⟩ := Finset.card_eq_two.1 (card_N_of_isTerminal hG hef.2.1)
  have hiN : i ∈ N G A e := by rw [hNe]; simp
  have hjN : j ∈ N G A e := by rw [hNe]; simp
  have hkN : k ∈ N G A f := by rw [hNf]; simp
  have hlN : l ∈ N G A f := by rw [hNf]; simp
  have hiA : i ∈ A := (loc_mem_N_iff.1 hiN).2
  have hjA : j ∈ A := (loc_mem_N_iff.1 hjN).2
  have hkA : k ∈ A := (loc_mem_N_iff.1 hkN).2
  have hlA : l ∈ A := (loc_mem_N_iff.1 hlN).2
  obtain ⟨T'', hT''⟩ : ∃ T'' : Finset V, T'' = (T'.erase e).erase f := ⟨_, rfl⟩
  rw [← hT'']
  have hfT'' : f ∉ T'' := by rw [hT'']; exact Finset.notMem_erase f _
  have heT'' : e ∉ insert f T'' := by
    rw [Finset.mem_insert, not_or, hT'']
    exact ⟨hne, fun h => (Finset.mem_erase.1 (Finset.mem_of_mem_erase h)).1 rfl⟩
  have hins : insert e (insert f T'') = T' := by
    rw [hT'', Finset.insert_erase (Finset.mem_erase.2 ⟨Ne.symm hne, hf⟩), Finset.insert_erase he]
  have hT''sub : ∀ s ∈ T'', s ∈ T' := fun s hs => by
    rw [hT''] at hs; exact Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hs)
  -- the rotation from `u_e` to `u_f`
  have hue : W.u e ≠ 0 := W.loc_u_ne_zero hef.1.1
  have huf : W.u f ≠ 0 := W.loc_u_ne_zero hef.2.1.1
  obtain ⟨ρ, hρ, hρim⟩ : ∃ ρ : ℂ, W.u f = ρ * W.u e ∧ ρ.im ≠ 0 := by
    have hs3 : Real.sqrt 3 / 2 ≠ 0 := by positivity
    rcases shift_dichotomy W hW.1 hef with (h | h) | (h | h)
    · exact ⟨ω, h, by rw [loc_omega_im]; exact hs3⟩
    · exact ⟨-ω, by rw [h, neg_mul], by rw [Complex.neg_im, loc_omega_im]; exact neg_ne_zero.2 hs3⟩
    · exact ⟨conj ω, h, by rw [Complex.conj_im, loc_omega_im]; exact neg_ne_zero.2 hs3⟩
    · exact ⟨-conj ω, by rw [h, neg_mul], by
        rw [Complex.neg_im, Complex.conj_im, loc_omega_im, neg_neg]; exact hs3⟩
  have hρ0 : ρ ≠ 0 := fun h => hρim (by rw [h, Complex.zero_im])
  -- the generic conditions
  have hsep : ∀ x ∈ A, ∀ y ∈ A, x ≠ y →
      Generic (fun z : ((forestGraph G A).ConnectedComponent ⊕ κ) → ℝ =>
        ∃ U ∈ Kspace G A (W.dir (fun C => z (Sum.inl C))) T', U x ≠ U y) := by
    intro x hx y hy hxy
    exact (separation hG hA W hW.1 hT' hx hy hxy
      (fun ⟨Q, hQ, hQT, _, _⟩ => hnp Q hQ hQT)).inl
  have hP : Generic (fun z : ((forestGraph G A).ConnectedComponent ⊕ κ) → ℝ =>
      RowsIndep G A (W.dir (fun C => z (Sum.inl C))) T' ∧
      VanishesOn A (L z) (Kspace G A (W.dir (fun C => z (Sum.inl C))) T') ∧
      ((∃ U ∈ Kspace G A (W.dir (fun C => z (Sum.inl C))) T', U i ≠ U j) ∧
       (∃ U ∈ Kspace G A (W.dir (fun C => z (Sum.inl C))) T', U k ≠ U l)) ∧
      (∀ s ∈ T', ∀ s' ∈ T', s ≠ s' →
        cdet (W.dir (fun C => z (Sum.inl C)) s) (W.dir (fun C => z (Sum.inl C)) s') ≠ 0) ∧
      ∀ s ∈ T', ∀ s' ∈ T', comp G A s ≠ comp G A s' →
        cdet (ρ * W.dir (fun C => z (Sum.inl C)) s) (W.dir (fun C => z (Sum.inl C)) s') ≠ 0) :=
    ((rowsIndep_generic hG hA W hW.1).inl.mono fun z hz => hz.mono hT').and
      (hvan.and (((hsep i hiA j hjA hij).and (hsep k hkA l hlA hkl)).and
        ((generic_pairwise_cdet W hW.1 hT').and (generic_rot W hT' hρ0))))
  refine (Generic.slice_update (Sum.inl (comp G A e)) hP).mono fun x hx => ?_
  obtain ⟨ψ₁, h₁, ψ₂, h₂, ψ₃, h₃, s₁₂, s₁₃, s₂₃⟩ := exists_three_phases hx
  simp only [Set.mem_setOf_eq] at h₁ h₂ h₃
  obtain ⟨hR1, hV1, ⟨hij1, hkl1⟩, hpar1, hrot1⟩ := h₁
  obtain ⟨-, hV2, ⟨hij2, hkl2⟩, -, -⟩ := h₂
  obtain ⟨-, hV3, -, -, -⟩ := h₃
  -- directions after changing the phase of `e, f`
  have hcomp : ∀ s ∈ T'', comp G A s ≠ comp G A e := by
    intro s hs h
    have hs' := hs
    rw [hT''] at hs'
    have hsf : s ≠ f := (Finset.mem_erase.1 hs').1
    have hse : s ≠ e := (Finset.mem_erase.1 (Finset.mem_of_mem_erase hs')).1
    exact hsf (unique_mate hG hA.1
      (loc_areMates_of_comp_eq (hTA e he) (hTA s (hT''sub s hs)) (Ne.symm hse) h.symm) hef)
  have hdir_ne : ∀ ψ : ℝ, ∀ s, comp G A s ≠ comp G A e →
      W.dir (fun C => Function.update x (Sum.inl (comp G A e)) ψ (Sum.inl C)) s =
        W.dir (fun C => x (Sum.inl C)) s := by
    intro ψ s hs
    simp only [HexWalk.dir, Function.update_of_ne
      (show (Sum.inl (comp G A s) : (forestGraph G A).ConnectedComponent ⊕ κ) ≠
        Sum.inl (comp G A e) by simpa using hs)]
  have hdir_t : ∀ ψ : ℝ,
      W.dir (fun C => Function.update x (Sum.inl (comp G A e)) ψ (Sum.inl C)) e =
        Complex.exp (↑ψ * Complex.I) * W.u e := by
    intro ψ
    simp only [HexWalk.dir, Function.update_self]
  have hdir_f : ∀ ψ : ℝ,
      W.dir (fun C => Function.update x (Sum.inl (comp G A e)) ψ (Sum.inl C)) f =
        Complex.exp (↑ψ * Complex.I) * W.u f := by
    intro ψ
    simp only [HexWalk.dir, ← hef.2.2.2, Function.update_self]
  have hdir_fe : ∀ ψ : ℝ,
      W.dir (fun C => Function.update x (Sum.inl (comp G A e)) ψ (Sum.inl C)) f =
        ρ * W.dir (fun C => Function.update x (Sum.inl (comp G A e)) ψ (Sum.inl C)) e := by
    intro ψ
    rw [hdir_f, hdir_t, hρ, mul_left_comm]
  have hLx : ∀ ψ : ℝ, L (Function.update x (Sum.inl (comp G A e)) ψ) = L x := fun ψ =>
    hL _ _ fun i hi => Function.update_of_ne hi _ _
  set R := combSpace G A (W.dir (fun C => x (Sum.inl C))) T'' with hR
  have hRk : ∀ ψ : ℝ, combSpace G A
      (W.dir (fun C => Function.update x (Sum.inl (comp G A e)) ψ (Sum.inl C))) T'' = R :=
    fun ψ => combSpace_congr fun s hs => hdir_ne ψ s (hcomp s hs)
  have hRle : ∀ ψ : ℝ, ∀ L' ∈ R, L' ∈ combSpace G A
      (W.dir (fun C => Function.update x (Sum.inl (comp G A e)) ψ (Sum.inl C))) T' := by
    intro ψ L' hL'
    rw [← hins]
    exact combSpace_le_insert heT'' (combSpace_le_insert hfT'' (by rw [hRk ψ]; exact hL'))
  -- the loads of `e, f` at the three phases
  have hLk : ∀ ψ : ℝ, VanishesOn A (L (Function.update x (Sum.inl (comp G A e)) ψ))
      (Kspace G A (W.dir (fun C => Function.update x (Sum.inl (comp G A e)) ψ (Sum.inl C))) T') →
      ∃ α β : ℝ, L x - muPath i j k l ρ (α • (Complex.exp (↑ψ * Complex.I) * W.u e),
          β • (Complex.exp (↑ψ * Complex.I) * W.u e)) ∈ R := by
    intro ψ hψ
    have h1 := (vanishesOn_iff_mem_combSpace hT'A _).1 hψ
    rw [hLx, ← hins, mem_combSpace_insert_path heT'' hfT'' hNe hNf hij hkl (hdir_fe ψ),
      hdir_t] at h1
    rw [← hRk ψ]
    exact h1
  -- a pair load `n₀[x'] - n₀[y']` of `e` or of `f` is not in `R`
  have hpairF : ∀ (t : V) (w : ℂ), t ∈ T' → w ≠ 0 →
      (∀ ψ : ℝ, W.dir (fun C => Function.update x (Sum.inl (comp G A e)) ψ (Sum.inl C)) t =
        Complex.exp (↑ψ * Complex.I) * w) →
      ∀ x' ∈ N G A t, ∀ y' ∈ N G A t, x' ≠ y' →
      (∃ U ∈ Kspace G A (W.dir (fun C => Function.update x (Sum.inl (comp G A e)) ψ₁
        (Sum.inl C))) T', U x' ≠ U y') →
      (∃ U ∈ Kspace G A (W.dir (fun C => Function.update x (Sum.inl (comp G A e)) ψ₂
        (Sum.inl C))) T', U x' ≠ U y') →
      ∀ n₀ : ℂ, n₀ ≠ 0 → single x' n₀ - single y' n₀ ∈ R → False := by
    intro t w ht hw hdt x' hx'N y' hy'N hx'y' hs1 hs2 n₀ hn₀ hmem
    have hsepψ : ∀ ψ : ℝ, (∃ U ∈ Kspace G A (W.dir (fun C =>
          Function.update x (Sum.inl (comp G A e)) ψ (Sum.inl C))) T', U x' ≠ U y') →
        cdet n₀ (Complex.exp (↑ψ * Complex.I) * w) ≠ 0 → False := by
      intro ψ hsepxy hcd
      refine not_sep_of_two (loc_mem_N_iff.1 hx'N).2 (loc_mem_N_iff.1 hy'N).2 hsepxy hcd
        (hRle ψ _ hmem) ?_
      rw [← hdt ψ]
      exact pair_row_mem ht hx'N hy'N hx'y'
    by_cases hc1 : cdet n₀ (Complex.exp (↑ψ₁ * Complex.I) * w) = 0
    · by_cases hc2 : cdet n₀ (Complex.exp (↑ψ₂ * Complex.I) * w) = 0
      · apply cdet_exp_ne_zero hw s₁₂
        refine cdet_eq_zero_of_parallel hn₀ ?_ ?_
        · rw [cdet_swap, hc1, neg_zero]
        · rw [cdet_swap, hc2, neg_zero]
      · exact hsepψ ψ₂ hs2 hc2
    · exact hsepψ ψ₁ hs1 hc1
  -- `hZ2`: `dim Z ≤ 1`
  have hu₁ : Complex.exp (↑ψ₁ * Complex.I) * W.u e ≠ 0 :=
    mul_ne_zero (Complex.exp_ne_zero _) hue
  have hZ2 : ∀ ζ ζ' : ℂ × ℂ, muPath i j k l ρ ζ ∈ R → muPath i j k l ρ ζ' ∈ R →
      ζ = 0 ∨ ∃ s : ℝ, ζ' = s • ζ := by
    intro ζ ζ' hζ hζ'
    refine dep_of_inf_sup (R.comap (muPath i j k l ρ)) hu₁ ?_ ?_ hζ hζ'
    · intro α β hαβ
      rw [Submodule.mem_comap] at hαβ
      have hRI := hR1
      rw [← hins] at hRI
      exact two_rows_indep hRI heT'' hfT'' hNe hNf hij hkl (hdir_fe ψ₁)
        (by rw [hdir_t, hRk ψ₁]; exact hαβ)
    · obtain ⟨n, hn⟩ := exists_not_mem_combSpace hiA hjA hij1
      refine ⟨n, fun α β hmem => hn ?_⟩
      rw [Submodule.mem_comap, map_sub] at hmem
      have hμn : muPath i j k l ρ (n, 0) = single i n - single j n := by
        rw [muPath_apply]; simp [single_zero']
      rw [hμn] at hmem
      have hrows : muPath i j k l ρ (α • (Complex.exp (↑ψ₁ * Complex.I) * W.u e),
          β • (Complex.exp (↑ψ₁ * Complex.I) * W.u e)) ∈ combSpace G A
            (W.dir (fun C => Function.update x (Sum.inl (comp G A e)) ψ₁ (Sum.inl C))) T' := by
        rw [← hins, mem_combSpace_insert_path heT'' hfT'' hNe hNf hij hkl (hdir_fe ψ₁)]
        exact ⟨α, β, by rw [hdir_t, sub_self]; exact Submodule.zero_mem _⟩
      have := Submodule.add_mem _ (hRle ψ₁ _ hmem) hrows
      rwa [sub_add_cancel] at this
  -- `hZ1`: the claim of the paper (a special pair (17) is impossible)
  have hZ1 : ∀ ζ : ℂ × ℂ, muPath i j k l ρ ζ ∈ R → ζ ≠ 0 → cdet ζ.1 ζ.2 ≠ 0 := by
    rintro ⟨z₁, z₂⟩ hζ hne' hcd
    by_cases h1 : z₁ = 0
    · have h2 : z₂ ≠ 0 := fun h2 => hne' (by rw [h1, h2]; rfl)
      have e2 : muPath i j k l ρ (z₁, z₂) = single k (ρ * z₂) - single l (ρ * z₂) := by
        rw [muPath_apply, h1]; simp [single_zero']
      rw [e2] at hζ
      exact hpairF f (W.u f) hf huf hdir_f k hkN l hlN hkl hkl1 hkl2 (ρ * z₂)
        (mul_ne_zero hρ0 h2) hζ
    · obtain ⟨γ', hγ'⟩ := eq_smul_of_cdet_eq_zero h1 hcd
      by_cases hγ0 : γ' = 0
      · have e2 : muPath i j k l ρ (z₁, z₂) = single i z₁ - single j z₁ := by
          rw [muPath_apply, hγ', hγ0, zero_smul]; simp [single_zero']
        rw [e2] at hζ
        exact hpairF e (W.u e) he hue hdir_t i hiN j hjN hij hij1 hij2 z₁ h1 hζ
      · refine path_obstruction hG hA W hW hterm hcl hnp he hf hef hNe hNf hij hkl hρ hρim
          (fun C => x (Sum.inl C)) ?_ ?_ h1 one_ne_zero hγ0 ?_
        · intro s hs s' hs' hss'
          rw [← hT''] at hs hs'
          have h := hpar1 s (hT''sub s hs) s' (hT''sub s' hs') hss'
          rwa [hdir_ne ψ₁ s (hcomp s hs), hdir_ne ψ₁ s' (hcomp s' hs')] at h
        · intro s hs s' hs' hC
          rw [← hT''] at hs hs'
          have h := hrot1 s (hT''sub s hs) s' (hT''sub s' hs') hC
          rwa [hdir_ne ψ₁ s (hcomp s hs), hdir_ne ψ₁ s' (hcomp s' hs')] at h
        · rw [← hT'', one_smul, ← hγ']
          exact hζ
  exact vanishesOn_of_mem_combSpace (core_removal R (muPath i j k l ρ) (L x) hZ1 hZ2
    (cdet_exp_ne_zero hue s₁₂) (cdet_exp_ne_zero hue s₁₃) (cdet_exp_ne_zero hue s₂₃)
    (hLk ψ₁ hV1) (hLk ψ₂ hV2) (hLk ψ₃ hV3))

end FaithfulUnitDistance
