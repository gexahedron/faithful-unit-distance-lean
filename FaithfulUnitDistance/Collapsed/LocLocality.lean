module

public import FaithfulUnitDistance.Collapsed.LocPathRemove
public import Mathlib.LinearAlgebra.LinearIndependent.Lemmas
public import Mathlib.LinearAlgebra.Dimension.Constructions
public import Mathlib.LinearAlgebra.FiniteDimensional.Basic
public import Mathlib.Data.Fin.VecNotation

@[expose] public section

/-!
# Theorem 3.17 of the paper (locality)

* `generic_not_mem_span`, `generic_span_dichotomy`: for analytic families of loads, "outside
  the span" is generic as soon as it holds at one point of independence, and in general
  either "outside the span" or "in the span" is generic (a point of maximal rank and an
  independent subfamily there). This replaces the paper's step "then `W` vanishes on `K(T')`
  whenever the rows are independent, hence for almost all phases and `θ`".
* `pairRows`, `mem_combSpace_iff_span`: for loads supported on `A`, the combinations of rows are
  the span of the pair rows `u_t[a] - u_t[b]`.
* `reduce_to_component`: the induction of the proof of Theorem 3.17; isolates are removed by
  `remove_isolate` (Lemma 3.15) and path components by `remove_path` (Lemma 3.16), until only the
  elements of `T'` in the component of `P` are left.
* `locality_a'`, `locality_a_span'`, `locality_b'`: Theorem 3.17 (a), (b).

**Formulation.** The load `W(φ_P, θ)` of the paper is `L φ_P θ`, with `θ ∈ ℝ^κ` (the paper's
connected analytic manifold is taken to be `ℝ^κ`); it is evaluated at `x : (components ⊕ κ) → ℝ`
as `L (x (inl (comp s₀))) (x ∘ inr)`. "For generic phases and generic `θ`" is `Generic` on
`(components ⊕ κ) → ℝ`. The final step of (a), "the condition `W ∈ span(ρ₀, ρ_m)` is given by the
vanishing of analytic minors, and it holds everywhere", is `generic_not_mem_span` applied at the
point where `W ∉ span(ρ₀, ρ_m)`; the rows `ρ₀, ρ_m` are independent at every point because the
two terminals have different pairs of anchors.
-/

namespace FaithfulUnitDistance

open SimpleGraph Finset Complex
open scoped InnerProductSpace

/-! ## Analytic families of vectors -/

section LinearAlgebra

variable {ι : Type*} [Fintype ι] {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E]

/-- If an analytic family is independent at `x₀` and the analytic vector `ℓ x₀` is not in its
span, then `ℓ x` is generically not in the span. -/
theorem generic_not_mem_span {n : Type*} [Fintype n] (F : n → (ι → ℝ) → E)
    (hF : ∀ i, AnalyticOnNhd ℝ (F i) Set.univ) (ℓ : (ι → ℝ) → E)
    (hℓ : AnalyticOnNhd ℝ ℓ Set.univ) (x₀ : ι → ℝ)
    (h₀ : LinearIndependent ℝ (fun i => F i x₀))
    (h₁ : ℓ x₀ ∉ Submodule.span ℝ (Set.range fun i => F i x₀)) :
    Generic (fun x => ℓ x ∉ Submodule.span ℝ (Set.range fun i => F i x)) := by
  have hv : ∀ o : Option n, AnalyticOnNhd ℝ
      (fun x => (Option.casesOn' o (ℓ x) (fun i => F i x) : E)) Set.univ := by
    intro o
    cases o with
    | none => exact hℓ
    | some i => exact hF i
  refine (generic_linearIndependent (fun o : Option n => fun x =>
      (Option.casesOn' o (ℓ x) (fun i => F i x) : E)) hv x₀
      (linearIndependent_option'.2 ⟨h₀, h₁⟩)).mono fun x hx => ?_
  exact (linearIndependent_option'.1 hx).2

/-- An analytic vector that is non-zero somewhere is generically non-zero. -/
theorem generic_ne_zero (ℓ : (ι → ℝ) → E) (hℓ : AnalyticOnNhd ℝ ℓ Set.univ) (x₀ : ι → ℝ)
    (h₀ : ℓ x₀ ≠ 0) : Generic (fun x => ℓ x ≠ 0) := by
  have h := generic_not_mem_span (n := Fin 0) (fun i => i.elim0) (fun i => i.elim0) ℓ hℓ x₀
    linearIndependent_empty_type (by
      rw [Set.range_eq_empty, Submodule.span_empty, Submodule.mem_bot]
      exact h₀)
  refine h.mono fun x hx h0 => hx ?_
  rw [h0]
  exact Submodule.zero_mem _

/-- **Dichotomy.** For an analytic family `F` and an analytic vector `ℓ`, either `ℓ x` is
generically outside the span of `F x`, or generically inside it. -/
theorem generic_span_dichotomy {n : Type*} [Fintype n] (F : n → (ι → ℝ) → E)
    (hF : ∀ i, AnalyticOnNhd ℝ (F i) Set.univ) (ℓ : (ι → ℝ) → E)
    (hℓ : AnalyticOnNhd ℝ ℓ Set.univ) :
    Generic (fun x => ℓ x ∉ Submodule.span ℝ (Set.range fun i => F i x)) ∨
      Generic (fun x => ℓ x ∈ Submodule.span ℝ (Set.range fun i => F i x)) := by
  classical
  -- a point of maximal rank
  obtain ⟨r, hr⟩ : ∃ r : (ι → ℝ) → ℕ, ∀ x,
      r x = Module.finrank ℝ (Submodule.span ℝ (Set.range fun i => F i x)) := ⟨_, fun _ => rfl⟩
  have hbdd : BddAbove (Set.range r) := ⟨Fintype.card n, by
    rintro _ ⟨x, rfl⟩
    rw [hr]
    exact finrank_range_le_card _⟩
  obtain ⟨x₁, hx₁⟩ := Nat.sSup_mem (Set.range_nonempty r) hbdd
  have hmax : ∀ x, r x ≤ r x₁ := fun x => by rw [hx₁]; exact le_csSup hbdd ⟨x, rfl⟩
  -- an independent subfamily with the same span at `x₁`
  obtain ⟨κ, a, ha, hsp, hli⟩ := exists_linearIndependent' ℝ (fun i => F i x₁)
  haveI : Finite κ := Finite.of_injective a ha
  letI : Fintype κ := Fintype.ofFinite κ
  have hgen := generic_linearIndependent (fun k => F (a k)) (fun k => hF (a k)) x₁ hli
  have h1 := finrank_span_eq_card hli
  have h2 : Module.finrank ℝ (Submodule.span ℝ (Set.range ((fun i => F i x₁) ∘ a))) = r x₁ := by
    rw [hsp, hr]
  have heq : ∀ x, LinearIndependent ℝ (fun k => F (a k) x) →
      Submodule.span ℝ (Set.range fun k => F (a k) x) =
        Submodule.span ℝ (Set.range fun i => F i x) := by
    intro x hx
    refine Submodule.eq_of_le_of_finrank_le (Submodule.span_mono ?_) ?_
    · rintro _ ⟨k, rfl⟩
      exact ⟨a k, rfl⟩
    · rw [finrank_span_eq_card hx]
      have h3 := hmax x
      have h4 := hr x
      omega
  by_cases hex : ∃ x₀, LinearIndependent ℝ (fun k => F (a k) x₀) ∧
      ℓ x₀ ∉ Submodule.span ℝ (Set.range fun k => F (a k) x₀)
  · left
    obtain ⟨x₀, hx₀, hx₀'⟩ := hex
    refine ((generic_not_mem_span (fun k => F (a k)) (fun k => hF (a k)) ℓ hℓ x₀ hx₀
      hx₀').and hgen).mono fun x hx => ?_
    rw [← heq x hx.2]
    exact hx.1
  · right
    push Not at hex
    refine hgen.mono fun x hx => ?_
    rw [← heq x hx]
    exact hex x hx

end LinearAlgebra

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
  {A : Finset V}

/-! ## Pair rows -/

variable (G A) in
/-- The pair rows `u_t[a] - u_t[b]` of the elements `t ∈ T''`, indexed by `(t, a, b)`; the
index triples that are not of this form give `0`. -/
noncomputable def pairRows (u : V → ℂ) (T'' : Finset V) (p : V × V × V) : V → ℂ :=
  if p.1 ∈ T'' ∧ p.2.1 ∈ N G A p.1 ∧ p.2.2 ∈ N G A p.1 then
    single p.2.1 (u p.1) - single p.2.2 (u p.1) else 0

theorem pairRows_mem_combSpace (u : V → ℂ) (T'' : Finset V) (p : V × V × V) :
    pairRows G A u T'' p ∈ combSpace G A u T'' := by
  unfold pairRows
  split_ifs with h
  · by_cases hab : p.2.1 = p.2.2
    · rw [hab, sub_self]
      exact Submodule.zero_mem _
    · exact pair_row_mem h.1 h.2.1 h.2.2 hab
  · exact Submodule.zero_mem _

theorem rowSum_apply (S : Finset V) (c : V → ℝ) (w : ℂ) (d : V) :
    (∑ a ∈ S, c a • single a w) d = if d ∈ S then c d • w else 0 := by
  rw [Finset.sum_apply]
  simp only [Pi.smul_apply, single, Pi.single_apply, smul_ite, smul_zero]
  rw [Finset.sum_ite_eq]

/-- A combination of rows supported on `A` lies in the span of the pair rows. -/
theorem mem_span_pairRows {u : V → ℂ} {T'' : Finset V} {L : V → ℂ}
    (hL : L ∈ combSpace G A u T'') (hsupp : ∀ v, v ∉ A → L v = 0) :
    L ∈ Submodule.span ℝ (Set.range (pairRows G A u T'')) := by
  classical
  obtain ⟨c, hc1, hc2⟩ := hL
  have hrow : ∀ t ∈ T'', (∑ a ∈ N G A t, c t a • single a (u t)) ∈
      Submodule.span ℝ (Set.range (pairRows G A u T'')) := by
    intro t ht
    rcases (N G A t).eq_empty_or_nonempty with h0 | ⟨a₀, ha₀⟩
    · rw [h0, Finset.sum_empty]
      exact Submodule.zero_mem _
    · have h1 : ∑ a ∈ N G A t, c t a • pairRows G A u T'' (t, a, a₀) =
          ∑ a ∈ N G A t, (c t a • single a (u t) - c t a • single a₀ (u t)) := by
        refine Finset.sum_congr rfl fun a ha => ?_
        simp only [pairRows, if_pos (show t ∈ T'' ∧ a ∈ N G A t ∧ a₀ ∈ N G A t from
          ⟨ht, ha, ha₀⟩), smul_sub]
      have e : ∑ a ∈ N G A t, c t a • single a (u t) =
          ∑ a ∈ N G A t, c t a • pairRows G A u T'' (t, a, a₀) := by
        rw [h1, Finset.sum_sub_distrib, ← Finset.sum_smul, hc1 t ht, zero_smul, sub_zero]
      rw [e]
      exact Submodule.sum_mem _ fun a _ =>
        Submodule.smul_mem _ _ (Submodule.subset_span ⟨_, rfl⟩)
  have hLeq : L = ∑ t ∈ T'', ∑ a ∈ N G A t, c t a • single a (u t) := by
    funext d
    rw [Finset.sum_apply]
    simp only [rowSum_apply]
    by_cases hd : d ∈ A
    · rw [← hc2 d hd, Finset.sum_filter]
    · rw [hsupp d hd]
      exact (Finset.sum_eq_zero fun t _ => if_neg fun h => hd (loc_mem_N_iff.1 h).2).symm
  rw [hLeq]
  exact Submodule.sum_mem _ hrow

/-- For loads supported on `A`: combinations of rows are the span of the pair rows. -/
theorem mem_combSpace_iff_span {u : V → ℂ} {T'' : Finset V} {L : V → ℂ}
    (hsupp : ∀ v, v ∉ A → L v = 0) :
    L ∈ combSpace G A u T'' ↔ L ∈ Submodule.span ℝ (Set.range (pairRows G A u T'')) :=
  ⟨fun h => mem_span_pairRows h hsupp, fun h => (Submodule.span_le.2 (by
    rintro _ ⟨p, rfl⟩
    exact pairRows_mem_combSpace u T'' p)) h⟩

/-! ## Analyticity -/

theorem analyticOnNhd_single' {ι : Type*} [Fintype ι] {g : (ι → ℝ) → ℂ}
    (hg : AnalyticOnNhd ℝ g Set.univ) (a : V) :
    AnalyticOnNhd ℝ (fun x => single a (g x)) Set.univ := by
  refine AnalyticOnNhd.pi (f := fun v x => single a (g x) v) fun v => ?_
  by_cases hv : v = a
  · subst hv
    simp only [single, Pi.single_eq_same]
    exact hg
  · simp only [single, Pi.single_eq_of_ne hv]
    exact analyticOnNhd_const

theorem analyticOnNhd_pairRows (W : HexWalk G A) {κ : Type*} [Fintype κ] (T'' : Finset V)
    (p : V × V × V) :
    AnalyticOnNhd ℝ (fun x : ((forestGraph G A).ConnectedComponent ⊕ κ) → ℝ =>
      pairRows G A (W.dir (fun C => x (Sum.inl C))) T'' p) Set.univ := by
  by_cases h : p.1 ∈ T'' ∧ p.2.1 ∈ N G A p.1 ∧ p.2.2 ∈ N G A p.1
  · simp only [pairRows, if_pos h]
    exact (analyticOnNhd_single' (analyticOnNhd_dir W p.1) _).sub
      (analyticOnNhd_single' (analyticOnNhd_dir W p.1) _)
  · simp only [pairRows, if_neg h]
    exact analyticOnNhd_const

theorem analyticOnNhd_load {κ : Type} [Fintype κ] (C₀ : (forestGraph G A).ConnectedComponent)
    (L : ℝ → (κ → ℝ) → V → ℂ)
    (hL : AnalyticOnNhd ℝ (fun x : Option κ → ℝ => L (x none) (fun j => x (some j))) Set.univ) :
    AnalyticOnNhd ℝ (fun x : ((forestGraph G A).ConnectedComponent ⊕ κ) → ℝ =>
      L (x (Sum.inl C₀)) (fun j => x (Sum.inr j))) Set.univ := by
  have hg : AnalyticOnNhd ℝ (fun x : ((forestGraph G A).ConnectedComponent ⊕ κ) → ℝ =>
      fun o : Option κ => x (Option.elim o (Sum.inl C₀) Sum.inr)) Set.univ :=
    AnalyticOnNhd.pi fun o => (ContinuousLinearMap.proj (R := ℝ)
      (φ := fun _ : (forestGraph G A).ConnectedComponent ⊕ κ => ℝ)
      (Option.elim o (Sum.inl C₀) Sum.inr)).analyticOnNhd _
  exact hL.comp hg (Set.mapsTo_univ _ _)

/-- The dichotomy for the vanishing of an analytic load on `K(T')`. -/
theorem vanish_dichotomy (W : HexWalk G A) {κ : Type} [Fintype κ] {T' : Finset V}
    (hT'A : ∀ t ∈ T', t ∉ A)
    (ℓ : (((forestGraph G A).ConnectedComponent ⊕ κ) → ℝ) → V → ℂ)
    (hℓ : AnalyticOnNhd ℝ ℓ Set.univ) (hsupp : ∀ x v, v ∉ A → ℓ x v = 0) :
    Generic (fun x => ¬ VanishesOn A (ℓ x) (Kspace G A (W.dir (fun C => x (Sum.inl C))) T')) ∨
      Generic (fun x => VanishesOn A (ℓ x) (Kspace G A (W.dir (fun C => x (Sum.inl C))) T')) := by
  rcases generic_span_dichotomy (fun p x => pairRows G A (W.dir (fun C => x (Sum.inl C))) T' p)
    (fun p => analyticOnNhd_pairRows W T' p) ℓ hℓ with h | h
  · left
    refine h.mono fun x hx hv => hx ?_
    rw [vanishesOn_iff_mem_combSpace hT'A, mem_combSpace_iff_span (hsupp x)] at hv
    exact hv
  · right
    refine h.mono fun x hx => ?_
    rw [vanishesOn_iff_mem_combSpace hT'A, mem_combSpace_iff_span (hsupp x)]
    exact hx

/-! ## The induction -/

theorem containsPacket_mono_loc {T'' T' Q : Finset V} (h : T'' ⊆ T')
    (hQ : ContainsPacket G T'' Q) : ContainsPacket G T' Q :=
  fun a ha b hb hab t hat hbt => h (hQ a ha b hb hab t hat hbt)

open scoped Classical in
/-- **The induction in the proof of Theorem 3.17.** If a load that depends only on the phase of
the component `C₀` and on `θ` vanishes generically on `K(T')`, then it vanishes generically on
`K` of the elements of `T'` in `C₀`. -/
theorem reduce_to_component (hG : IsCubicGirthFive G) (hA : IsMinimumSet G A) (W : HexWalk G A)
    (hW : W.Compatible) {κ : Type} [Fintype κ] (C₀ : (forestGraph G A).ConnectedComponent)
    (hC₀ : ∀ s, IsIsolate G A s → comp G A s ≠ C₀)
    (ℓ : (((forestGraph G A).ConnectedComponent ⊕ κ) → ℝ) → V → ℂ)
    (hℓ : ∀ x y, x (Sum.inl C₀) = y (Sum.inl C₀) → (∀ j, x (Sum.inr j) = y (Sum.inr j)) →
      ℓ x = ℓ y) (n : ℕ) :
    ∀ T' : Finset V, T'.card = n → T' ⊆ Tset G A → ClosedUnderMates G A T' →
      (∀ Q, IsPacket G A Q → ¬ ContainsPacket G T' Q) →
      Generic (fun x => VanishesOn A (ℓ x) (Kspace G A (W.dir (fun C => x (Sum.inl C))) T')) →
      Generic (fun x => VanishesOn A (ℓ x)
        (Kspace G A (W.dir (fun C => x (Sum.inl C))) (T'.filter fun s => comp G A s = C₀))) := by
  refine Nat.strong_induction_on n ?_
  intro n ih T' hcard hT' hcl hnp hvan
  have hTA : ∀ s ∈ T', InT G A s := fun s hs => (Finset.mem_filter.1 (hT' hs)).2
  have hind : ∀ c : (forestGraph G A).ConnectedComponent, c ≠ C₀ →
      ∀ x y : ((forestGraph G A).ConnectedComponent ⊕ κ) → ℝ,
        (∀ i, i ≠ Sum.inl c → x i = y i) → ℓ x = ℓ y :=
    fun c hc x y hxy => hℓ x y (hxy _ fun h => hc (Sum.inl_injective h).symm)
      (fun j => hxy _ Sum.inr_ne_inl)
  by_cases hiso : ∃ t ∈ T', IsIsolate G A t
  · obtain ⟨t, ht, hti⟩ := hiso
    have htC := hC₀ t hti
    have h1 := remove_isolate hG hA W hW.1 hT' hnp ht hti ℓ (hind _ htC) hvan
    have hcl' : ClosedUnderMates G A (T'.erase t) := by
      intro s hs s' hm
      refine Finset.mem_erase.2 ⟨?_, hcl s (Finset.mem_of_mem_erase hs) s' hm⟩
      rintro rfl
      exact zero_ne_one (hti.2.symm.trans hm.2.1.2)
    have h2 := ih _ (by rw [← hcard]; exact Finset.card_erase_lt_of_mem ht) (T'.erase t) rfl
      ((Finset.erase_subset _ _).trans hT') hcl'
      (fun Q hQ hc => hnp Q hQ (containsPacket_mono_loc (Finset.erase_subset _ _) hc)) h1
    have hnot : t ∉ T'.filter (fun s => comp G A s = C₀) := fun h =>
      htC (Finset.mem_filter.1 h).2
    rwa [Finset.filter_erase, Finset.erase_eq_of_notMem hnot] at h2
  · push Not at hiso
    have hterm : ∀ s ∈ T', IsTerminal G A s := fun s hs =>
      ⟨(hTA s hs).1, by
        have h1 := (hTA s hs).2
        have h2 : (forestGraph G A).degree s ≠ 0 := fun h0 => hiso s hs ⟨(hTA s hs).1, h0⟩
        omega⟩
    by_cases hout : ∃ e ∈ T', comp G A e ≠ C₀
    · obtain ⟨e, he, heC⟩ := hout
      obtain ⟨f, hef, -⟩ := existsUnique_mate hG hA.1 (hterm e he)
      have hf := hcl e he f hef
      have hfC : comp G A f ≠ C₀ := by rw [← hef.2.2.2]; exact heC
      have h1 := remove_path hG hA W hW hT' hterm hcl hnp he hf hef ℓ (hind _ heC) hvan
      have hfe : f ∈ T'.erase e := Finset.mem_erase.2 ⟨hef.2.2.1.symm, hf⟩
      have hcl' : ClosedUnderMates G A ((T'.erase e).erase f) := by
        intro s hs s' hm
        have hsf : s ≠ f := (Finset.mem_erase.1 hs).1
        have hse : s ≠ e := (Finset.mem_erase.1 (Finset.mem_of_mem_erase hs)).1
        have hsT : s ∈ T' := Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hs)
        refine Finset.mem_erase.2 ⟨?_, Finset.mem_erase.2 ⟨?_, hcl s hsT s' hm⟩⟩
        · intro h
          rw [h] at hm
          exact hse (unique_mate hG hA.1 hm.symm hef.symm)
        · intro h
          rw [h] at hm
          exact hsf (unique_mate hG hA.1 hm.symm hef)
      have hcard' : ((T'.erase e).erase f).card < n := by
        rw [← hcard]
        exact (Finset.card_erase_lt_of_mem hfe).trans (Finset.card_erase_lt_of_mem he)
      have hsub : (T'.erase e).erase f ⊆ T' :=
        (Finset.erase_subset _ _).trans (Finset.erase_subset _ _)
      have h2 := ih _ hcard' _ rfl (hsub.trans hT') hcl'
        (fun Q hQ hc => hnp Q hQ (containsPacket_mono_loc hsub hc)) h1
      have hnote : e ∉ T'.filter (fun s => comp G A s = C₀) := fun h =>
        heC (Finset.mem_filter.1 h).2
      have hnotf : f ∉ T'.filter (fun s => comp G A s = C₀) := fun h =>
        hfC (Finset.mem_filter.1 h).2
      rwa [Finset.filter_erase, Finset.filter_erase, Finset.erase_eq_of_notMem hnote,
        Finset.erase_eq_of_notMem hnotf] at h2
    · push Not at hout
      rwa [Finset.filter_true_of_mem hout]

/-! ## Theorem 3.17 -/

open scoped Classical in
theorem filter_comp_eq_pair (hG : IsCubicGirthFive G) (hA : IsMinimumSet G A) {T' : Finset V}
    (hT' : T' ⊆ Tset G A) {s₀ sₘ : V} (hm : AreMates G A s₀ sₘ) (hs₀ : s₀ ∈ T')
    (hsₘ : sₘ ∈ T') : T'.filter (fun s => comp G A s = comp G A s₀) = {s₀, sₘ} := by
  have hTA : ∀ s ∈ T', InT G A s := fun s hs => (Finset.mem_filter.1 (hT' hs)).2
  ext s
  simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
  constructor
  · rintro ⟨hs, hc⟩
    by_cases h : s = s₀
    · exact Or.inl h
    · exact Or.inr (unique_mate hG hA.1
        (loc_areMates_of_comp_eq (hTA s₀ hs₀) (hTA s hs) (Ne.symm h) hc.symm) hm)
  · rintro (h | h)
    · rw [h]; exact ⟨hs₀, rfl⟩
    · rw [h]; exact ⟨hsₘ, hm.2.2.2.symm⟩

open scoped Classical in
theorem filter_comp_eq_empty (hG : IsCubicGirthFive G) (hA : IsMinimumSet G A) {T' : Finset V}
    (hT' : T' ⊆ Tset G A) {s₀ sₘ : V} (hm : AreMates G A s₀ sₘ) (hs₀ : s₀ ∉ T')
    (hsₘ : sₘ ∉ T') : T'.filter (fun s => comp G A s = comp G A s₀) = ∅ := by
  have hTA : ∀ s ∈ T', InT G A s := fun s hs => (Finset.mem_filter.1 (hT' hs)).2
  rw [Finset.filter_eq_empty_iff]
  intro s hs hc
  by_cases h : s = s₀
  · exact hs₀ (h ▸ hs)
  · have := unique_mate hG hA.1
      (loc_areMates_of_comp_eq ⟨hm.1.1, le_of_eq hm.1.2⟩ (hTA s hs) (Ne.symm h) hc.symm) hm
    exact hsₘ (this ▸ hs)

theorem isolate_comp_ne {s₀ : V} (hs₀ : IsTerminal G A s₀) :
    ∀ s, IsIsolate G A s → comp G A s ≠ comp G A s₀ := by
  intro s hs h
  have := eq_of_comp_eq_of_isolate hs.2 h
  rw [this] at hs
  exact zero_ne_one (hs.2.symm.trans hs₀.2)

/-- The terminal rows of two terminals with different pairs of anchors are independent. -/
theorem termRows_indep (hG : IsCubicGirthFive G) {s₀ sₘ a a' b b' : V}
    (ha : PiEdge G A s₀ a a') (hb : PiEdge G A sₘ b b') (hne : s₀ ≠ sₘ) {w₀ wₘ : ℂ}
    (hw₀ : w₀ ≠ 0) (hwₘ : wₘ ≠ 0) :
    LinearIndependent ℝ ![single a w₀ - single a' w₀, single b wₘ - single b' wₘ] := by
  rw [LinearIndependent.pair_iff]
  intro s t h
  have hd : ∃ d, (d = a ∨ d = a') ∧ d ≠ b ∧ d ≠ b' := by
    by_contra hc
    push Not at hc
    have hsub : ({a, a'} : Finset V) ⊆ {b, b'} := by
      intro d hd
      rw [Finset.mem_insert, Finset.mem_singleton] at hd
      rw [Finset.mem_insert, Finset.mem_singleton]
      by_cases hdb : d = b
      · exact Or.inl hdb
      · exact Or.inr (hc d hd hdb)
    have heq : ({a, a'} : Finset V) = {b, b'} := Finset.eq_of_subset_of_card_le hsub (by
      rw [Finset.card_pair ha.2.1, Finset.card_pair hb.2.1])
    exact hne (PiEdge.unique hG ha ⟨hb.1, ha.2.1, hb.2.2.trans heq.symm⟩)
  obtain ⟨d, hda, hdb, hdb'⟩ := hd
  have hs : s • w₀ = 0 := by
    have := congrFun h d
    rcases hda with rfl | rfl
    · simpa [single, Pi.single_apply, ha.2.1, hdb, hdb'] using this
    · simpa [single, Pi.single_apply, Ne.symm ha.2.1, hdb, hdb'] using this
  have hs0 : s = 0 := (smul_eq_zero.1 hs).resolve_right hw₀
  subst hs0
  have ht : t • wₘ = 0 := by
    have := congrFun h b
    simpa [single, Pi.single_apply, hb.2.1] using this
  exact ⟨rfl, (smul_eq_zero.1 ht).resolve_right hwₘ⟩

theorem pairRows_le_two {u : V → ℂ} {s₀ sₘ a a' b b' : V} (ha : PiEdge G A s₀ a a')
    (hb : PiEdge G A sₘ b b') :
    Set.range (pairRows G A u {s₀, sₘ}) ⊆ Submodule.span ℝ
      (Set.range ![single a (u s₀) - single a' (u s₀), single b (u sₘ) - single b' (u sₘ)]) := by
  rintro _ ⟨⟨t, c, d⟩, rfl⟩
  simp only [pairRows]
  split_ifs with h
  · obtain ⟨ht, hc, hd⟩ := h
    rw [Finset.mem_insert, Finset.mem_singleton] at ht
    rcases ht with rfl | rfl
    · rw [ha.2.2, Finset.mem_insert, Finset.mem_singleton] at hc hd
      rcases hc with rfl | rfl <;> rcases hd with rfl | rfl <;>
      first
      | (rw [sub_self]; exact Submodule.zero_mem _)
      | exact Submodule.subset_span (Set.mem_range.2 ⟨0, rfl⟩)
      | exact (neg_mem_iff (H := Submodule.span ℝ _)).1
          (by rw [neg_sub]; exact Submodule.subset_span (Set.mem_range.2 ⟨0, rfl⟩))
    · rw [hb.2.2, Finset.mem_insert, Finset.mem_singleton] at hc hd
      rcases hc with rfl | rfl <;> rcases hd with rfl | rfl <;>
      first
      | (rw [sub_self]; exact Submodule.zero_mem _)
      | exact Submodule.subset_span (Set.mem_range.2 ⟨1, rfl⟩)
      | exact (neg_mem_iff (H := Submodule.span ℝ _)).1
          (by rw [neg_sub]; exact Submodule.subset_span (Set.mem_range.2 ⟨1, rfl⟩))
  · exact Submodule.zero_mem _

/-- **Theorem 3.17 (a)**, first assertion. -/
theorem locality_a' (hG : IsCubicGirthFive G) (hA : IsMinimumSet G A) (W : HexWalk G A)
    (hW : W.Compatible) {T' : Finset V} (hT' : T' ⊆ Tset G A) (hcl : ClosedUnderMates G A T')
    (hnp : ∀ Q, IsPacket G A Q → ¬ ContainsPacket G T' Q) {s₀ sₘ a a' b b' : V}
    (hm : AreMates G A s₀ sₘ) (ha : PiEdge G A s₀ a a') (hb : PiEdge G A sₘ b b')
    (hs₀ : s₀ ∈ T') (hsₘ : sₘ ∈ T') {κ : Type} [Fintype κ] (L : ℝ → (κ → ℝ) → V → ℂ)
    (hL : AnalyticOnNhd ℝ (fun x : Option κ → ℝ => L (x none) (fun j => x (some j))) Set.univ)
    (hsupp : ∀ φP θ v, v ∉ A → L φP θ v = 0)
    (hspan : ∃ (φP : ℝ) (θ : κ → ℝ), L φP θ ∉ Submodule.span ℝ
      {single a (Complex.exp (↑φP * Complex.I) * W.u s₀) -
          single a' (Complex.exp (↑φP * Complex.I) * W.u s₀),
        single b (Complex.exp (↑φP * Complex.I) * W.u sₘ) -
          single b' (Complex.exp (↑φP * Complex.I) * W.u sₘ)}) :
    Generic (fun x : ((forestGraph G A).ConnectedComponent ⊕ κ) → ℝ =>
      ¬ VanishesOn A (L (x (.inl (comp G A s₀))) (fun j => x (.inr j)))
        (Kspace G A (W.dir (fun C => x (.inl C))) T')) := by
  classical
  have hT'A : ∀ s ∈ T', s ∉ A := fun s hs => (Finset.mem_filter.1 (hT' hs)).2.1
  have hℓan := analyticOnNhd_load (comp G A s₀) L hL
  by_contra hcon
  rcases vanish_dichotomy W hT'A (fun x => L (x (Sum.inl (comp G A s₀))) (fun j => x (Sum.inr j)))
    hℓan (fun x v hv => hsupp _ _ v hv) with h | h
  · exact hcon h
  have h2 := reduce_to_component hG hA W hW (comp G A s₀) (isolate_comp_ne hm.1)
    (fun x => L (x (Sum.inl (comp G A s₀))) (fun j => x (Sum.inr j)))
    (fun x y h1 h2 => by simp only [h1, h2]) T'.card T' rfl hT' hcl hnp h
  rw [filter_comp_eq_pair hG hA hT' hm hs₀ hsₘ] at h2
  -- the rows of `P` as functions of the parameters
  set F : Fin 2 → (((forestGraph G A).ConnectedComponent ⊕ κ) → ℝ) → V → ℂ := fun i x =>
    ![single a (W.dir (fun C => x (Sum.inl C)) s₀) - single a' (W.dir (fun C => x (Sum.inl C)) s₀),
      single b (W.dir (fun C => x (Sum.inl C)) sₘ) - single b' (W.dir (fun C => x (Sum.inl C)) sₘ)] i
    with hF
  have hFan : ∀ i, AnalyticOnNhd ℝ (F i) Set.univ := by
    intro i
    fin_cases i
    · simp only [hF]
      exact (analyticOnNhd_single' (analyticOnNhd_dir W s₀) _).sub
        (analyticOnNhd_single' (analyticOnNhd_dir W s₀) _)
    · simp only [hF]
      exact (analyticOnNhd_single' (analyticOnNhd_dir W sₘ) _).sub
        (analyticOnNhd_single' (analyticOnNhd_dir W sₘ) _)
  -- generically the load is in the span of the two rows
  have h3 : Generic (fun x : ((forestGraph G A).ConnectedComponent ⊕ κ) → ℝ =>
      L (x (Sum.inl (comp G A s₀))) (fun j => x (Sum.inr j)) ∈
        Submodule.span ℝ (Set.range fun i => F i x)) := by
    refine h2.mono fun x hx => ?_
    have hA2 : ∀ t ∈ ({s₀, sₘ} : Finset V), t ∉ A := by
      intro t ht
      rcases Finset.mem_insert.1 ht with h | h
      · rw [h]; exact hT'A s₀ hs₀
      · rw [Finset.mem_singleton.1 h]; exact hT'A sₘ hsₘ
    rw [vanishesOn_iff_mem_combSpace hA2, mem_combSpace_iff_span (hsupp _ _)] at hx
    exact (Submodule.span_le.2 (pairRows_le_two ha hb)) hx
  -- at the given point it is not
  obtain ⟨φP, θ, hφ⟩ := hspan
  set x₀ : ((forestGraph G A).ConnectedComponent ⊕ κ) → ℝ := Sum.elim (fun _ => φP) θ with hx₀
  have hFx₀ : (fun i => F i x₀) =
      ![single a (Complex.exp (↑φP * Complex.I) * W.u s₀) -
          single a' (Complex.exp (↑φP * Complex.I) * W.u s₀),
        single b (Complex.exp (↑φP * Complex.I) * W.u sₘ) -
          single b' (Complex.exp (↑φP * Complex.I) * W.u sₘ)] := by
    funext i
    fin_cases i <;> rfl
  have hw : ∀ s, s ∉ A → Complex.exp (↑φP * Complex.I) * W.u s ≠ 0 := fun s hs =>
    mul_ne_zero (Complex.exp_ne_zero _) (W.loc_u_ne_zero hs)
  have h4 := generic_not_mem_span F hFan
    (fun x => L (x (Sum.inl (comp G A s₀))) (fun j => x (Sum.inr j))) hℓan x₀
    (by rw [hFx₀]; exact termRows_indep hG ha hb hm.2.2.1 (hw s₀ hm.1.1) (hw sₘ hm.2.1.1))
    (by rw [hFx₀, Matrix.range_cons_cons_empty]; exact hφ)
  exact Generic.absurd h3 h4

/-- **Theorem 3.17 (a)**, second assertion. -/
theorem locality_a_span' {T' : Finset V} {s₀ sₘ a a' b b' : V} (W : HexWalk G A)
    (ha : PiEdge G A s₀ a a') (hb : PiEdge G A sₘ b b') (hs₀ : s₀ ∈ T') (hsₘ : sₘ ∈ T')
    (φ : Phase G A) {L : V → ℂ}
    (hL : L ∈ Submodule.span ℝ
      {single a (W.dir φ s₀) - single a' (W.dir φ s₀),
        single b (W.dir φ sₘ) - single b' (W.dir φ sₘ)}) :
    VanishesOn A L (Kspace G A (W.dir φ) T') := by
  refine vanishesOn_of_mem_combSpace ((Submodule.span_le.2 ?_) hL)
  intro r hr
  rw [Set.mem_insert_iff, Set.mem_singleton_iff] at hr
  rcases hr with rfl | rfl
  · exact pair_row_mem hs₀ (by rw [ha.2.2]; simp) (by rw [ha.2.2]; simp) ha.2.1
  · exact pair_row_mem hsₘ (by rw [hb.2.2]; simp) (by rw [hb.2.2]; simp) hb.2.1

/-- **Theorem 3.17 (b).** -/
theorem locality_b' (hG : IsCubicGirthFive G) (hA : IsMinimumSet G A) (W : HexWalk G A)
    (hW : W.Compatible) {T' : Finset V} (hT' : T' ⊆ Tset G A) (hcl : ClosedUnderMates G A T')
    (hnp : ∀ Q, IsPacket G A Q → ¬ ContainsPacket G T' Q) {s₀ sₘ : V}
    (hm : AreMates G A s₀ sₘ) (hs₀ : s₀ ∉ T') (hsₘ : sₘ ∉ T') {κ : Type} [Fintype κ]
    (L : ℝ → (κ → ℝ) → V → ℂ)
    (hL : AnalyticOnNhd ℝ (fun x : Option κ → ℝ => L (x none) (fun j => x (some j))) Set.univ)
    (hsupp : ∀ φP θ v, v ∉ A → L φP θ v = 0) (hne : ∃ (φP : ℝ) (θ : κ → ℝ), L φP θ ≠ 0) :
    Generic (fun x : ((forestGraph G A).ConnectedComponent ⊕ κ) → ℝ =>
      ¬ VanishesOn A (L (x (.inl (comp G A s₀))) (fun j => x (.inr j)))
        (Kspace G A (W.dir (fun C => x (.inl C))) T')) := by
  classical
  have hT'A : ∀ s ∈ T', s ∉ A := fun s hs => (Finset.mem_filter.1 (hT' hs)).2.1
  have hℓan := analyticOnNhd_load (comp G A s₀) L hL
  by_contra hcon
  rcases vanish_dichotomy W hT'A (fun x => L (x (Sum.inl (comp G A s₀))) (fun j => x (Sum.inr j)))
    hℓan (fun x v hv => hsupp _ _ v hv) with h | h
  · exact hcon h
  have h2 := reduce_to_component hG hA W hW (comp G A s₀) (isolate_comp_ne hm.1)
    (fun x => L (x (Sum.inl (comp G A s₀))) (fun j => x (Sum.inr j)))
    (fun x y h1 h2 => by simp only [h1, h2]) T'.card T' rfl hT' hcl hnp h
  rw [filter_comp_eq_empty hG hA hT' hm hs₀ hsₘ] at h2
  have h3 : Generic (fun x : ((forestGraph G A).ConnectedComponent ⊕ κ) → ℝ =>
      L (x (Sum.inl (comp G A s₀))) (fun j => x (Sum.inr j)) = 0) := by
    refine h2.mono fun x hx => ?_
    rw [vanishesOn_iff_mem_combSpace (fun t ht => absurd ht (Finset.notMem_empty t)),
      mem_combSpace_iff_span (hsupp _ _)] at hx
    have hbot : Submodule.span ℝ (Set.range (pairRows G A
        (W.dir (fun C => x (Sum.inl C))) (∅ : Finset V))) = ⊥ := by
      rw [Submodule.span_eq_bot]
      rintro _ ⟨p, rfl⟩
      simp [pairRows]
    rw [hbot, Submodule.mem_bot] at hx
    exact hx
  obtain ⟨φP, θ, hφ⟩ := hne
  have h4 := generic_ne_zero (fun x : ((forestGraph G A).ConnectedComponent ⊕ κ) → ℝ =>
    L (x (Sum.inl (comp G A s₀))) (fun j => x (Sum.inr j))) hℓan (Sum.elim (fun _ => φP) θ) hφ
  exact Generic.absurd h3 h4

end FaithfulUnitDistance
