module

public import FaithfulUnitDistance.TwoLevel.Defs
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.LinearAlgebra.Dual.Lemmas
public import Mathlib.LinearAlgebra.Finsupp.LinearCombination

@[expose] public section

/-!
# Tools for Section 5: analyticity, genericity and linear algebra

* `An f`: `f` is real-analytic on the whole parameter space, with closure lemmas.
* `Generic.comp_injective`: genericity pulls back along coordinate selections `x ↦ x ∘ g`
  (`g` injective). This covers reindexing and adding parameters on which a statement does not
  depend.
* `pairingL`, `pairing` as a linear form, and the two directions of the paragraph on genericity
  in Section 3 of the paper: a load vanishes on the common kernel of finitely many rows iff it is
  in their span (`mem_span_of_vanishesOn`, `vanishesOn_of_mem_span`), and the genericity transfer
  `generic_not_vanishesOn`: if the rows and the load are analytic and, at one parameter value, the
  rows are independent and the load does not vanish on the kernel, then this holds generically.
* `exists_forall_not_mem`: a real vector space is not covered by finitely many proper
  subspaces of a subspace (the simultaneous choice of a flex in Theorem 5.8).
-/

set_option linter.unusedSectionVars false

namespace FaithfulUnitDistance

namespace TwoLevel

open Complex Finset
open scoped InnerProductSpace ComplexConjugate

theorem inner_eq (w z : ℂ) : ⟪w, z⟫_ℝ = w.re * z.re + w.im * z.im := by
  rw [Complex.inner]
  simp [Complex.mul_re]
  ring

section An

variable {ι : Type*} [Fintype ι]

/-- `f` is real-analytic on the whole parameter space. -/
abbrev An {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] (f : (ι → ℝ) → F) : Prop :=
  AnalyticOnNhd ℝ f Set.univ

namespace An

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]

theorem const (c : F) : An (fun _ : ι → ℝ => c) := analyticOnNhd_const

theorem coord (i : ι) : An (fun x : ι → ℝ => x i) :=
  fun x _ => (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : ι => ℝ) i).analyticAt x

theorem add {f g : (ι → ℝ) → F} (hf : An f) (hg : An g) : An (fun x => f x + g x) :=
  AnalyticOnNhd.add hf hg

theorem sub {f g : (ι → ℝ) → F} (hf : An f) (hg : An g) : An (fun x => f x - g x) :=
  AnalyticOnNhd.sub hf hg

theorem neg {f : (ι → ℝ) → F} (hf : An f) : An (fun x => - f x) := AnalyticOnNhd.neg hf

theorem mul {f g : (ι → ℝ) → ℂ} (hf : An f) (hg : An g) : An (fun x => f x * g x) :=
  AnalyticOnNhd.mul hf hg

theorem rmul {f g : (ι → ℝ) → ℝ} (hf : An f) (hg : An g) : An (fun x => f x * g x) :=
  AnalyticOnNhd.mul hf hg

theorem smul {f : (ι → ℝ) → ℝ} {g : (ι → ℝ) → F} (hf : An f) (hg : An g) :
    An (fun x => f x • g x) :=
  AnalyticOnNhd.smul hf hg

theorem ofReal {f : (ι → ℝ) → ℝ} (hf : An f) : An (fun x => (f x : ℂ)) :=
  fun x _ => (Complex.ofRealCLM.analyticAt _).comp (hf x trivial)

theorem expC {f : (ι → ℝ) → ℂ} (hf : An f) : An (fun x => Complex.exp (f x)) :=
  fun x _ => (analyticAt_cexp.restrictScalars).comp (hf x trivial)

theorem rsin {f : (ι → ℝ) → ℝ} (hf : An f) : An (fun x => Real.sin (f x)) :=
  fun x _ => Real.analyticAt_sin.comp (hf x trivial)

theorem rcos {f : (ι → ℝ) → ℝ} (hf : An f) : An (fun x => Real.cos (f x)) :=
  fun x _ => Real.analyticAt_cos.comp (hf x trivial)

theorem re {f : (ι → ℝ) → ℂ} (hf : An f) : An (fun x => (f x).re) :=
  fun x _ => (Complex.reCLM.analyticAt _).comp (hf x trivial)

theorem im {f : (ι → ℝ) → ℂ} (hf : An f) : An (fun x => (f x).im) :=
  fun x _ => (Complex.imCLM.analyticAt _).comp (hf x trivial)

theorem inner {f g : (ι → ℝ) → ℂ} (hf : An f) (hg : An g) : An (fun x => ⟪f x, g x⟫_ℝ) := by
  have h : (fun x => ⟪f x, g x⟫_ℝ) = fun x => (f x).re * (g x).re + (f x).im * (g x).im :=
    funext fun x => inner_eq _ _
  rw [h]
  exact An.add (An.rmul (An.re hf) (An.re hg)) (An.rmul (An.im hf) (An.im hg))

theorem normSq {f : (ι → ℝ) → ℂ} (hf : An f) : An (fun x => ‖f x‖ ^ 2) := by
  have h : (fun x => ‖f x‖ ^ 2) = fun x => ⟪f x, f x⟫_ℝ :=
    funext fun x => (real_inner_self_eq_norm_sq (f x)).symm
  rw [h]
  exact An.inner hf hf

/-- `exp(i x_k)` is analytic. -/
theorem expI (k : ι) : An (fun x : ι → ℝ => Complex.exp (↑(x k) * Complex.I)) :=
  An.expC (An.mul (An.ofReal (coord k)) (const Complex.I))

theorem pi {V : Type*} [Fintype V] {f : V → (ι → ℝ) → ℂ} (h : ∀ v, An (f v)) :
    An (fun x v => f v x) :=
  AnalyticOnNhd.pi h

theorem single {V : Type*} [Fintype V] [DecidableEq V] (a : V) {f : (ι → ℝ) → ℂ} (hf : An f) :
    An (fun x => (Pi.single a (f x) : V → ℂ)) := by
  refine AnalyticOnNhd.pi (f := fun v x => (Pi.single a (f x) : V → ℂ) v) fun v => ?_
  by_cases hv : v = a
  · subst hv
    simpa using hf
  · simpa [Pi.single_apply, hv] using const (0 : ℂ)

theorem sum {κ : Type*} (s : Finset κ) {f : κ → (ι → ℝ) → F} (h : ∀ k ∈ s, An (f k)) :
    An (fun x => ∑ k ∈ s, f k x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using const (0 : F)
  | insert k s hk ih =>
    simp only [Finset.sum_insert hk]
    exact An.add (h k (mem_insert_self k s)) (ih fun k' hk' => h k' (mem_insert_of_mem hk'))

theorem comp_coord {ι' : Type*} [Fintype ι'] (g : ι' → ι) {f : (ι' → ℝ) → F} (hf : An f) :
    An (fun x : ι → ℝ => f (x ∘ g)) := by
  have hlin : AnalyticOnNhd ℝ (fun x : ι → ℝ => x ∘ g) Set.univ :=
    AnalyticOnNhd.pi (f := fun j x => (x ∘ g) j) fun j => coord (g j)
  exact AnalyticOnNhd.comp hf hlin (Set.mapsTo_univ _ _)

end An

end An

/-! ### Genericity along coordinate selections -/

section GenericPull

variable {ι₁ ι₂ : Type*} [Fintype ι₁] [Fintype ι₂]

/-- Genericity pulls back along `x ↦ x ∘ g` for injective `g`. -/
theorem _root_.FaithfulUnitDistance.Generic.comp_injective {P : (ι₂ → ℝ) → Prop} (g : ι₂ → ι₁)
    (hg : Function.Injective g) (h : Generic P) : Generic (fun x : ι₁ → ℝ => P (x ∘ g)) := by
  classical
  obtain ⟨f, hf, ⟨y₀, hy₀⟩, hP⟩ := h
  refine ⟨fun x => f (x ∘ g), An.comp_coord g hf, ?_, fun x hx => hP _ hx⟩
  refine ⟨fun i => if h : ∃ j, g j = i then y₀ h.choose else 0, ?_⟩
  have hcomp : (fun i => if h : ∃ j, g j = i then y₀ h.choose else 0) ∘ g = y₀ := by
    funext j
    have hj : ∃ j', g j' = g j := ⟨j, rfl⟩
    simp only [Function.comp_apply, dif_pos hj]
    rw [hg hj.choose_spec]
  simpa [hcomp] using hy₀

end GenericPull

/-! ### Loads and their pairing -/

section Pairing

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- The pairing `U ↦ W · U = Σ_{a ∈ S} W_a · U_a` as a linear form. -/
noncomputable def pairingL (S : Finset V) (L : V → ℂ) : (V → ℂ) →ₗ[ℝ] ℝ where
  toFun U := pairing S L U
  map_add' U U' := by
    simp only [pairing, Pi.add_apply, inner_add_right, Finset.sum_add_distrib]
  map_smul' c U := by
    simp only [pairing, Pi.smul_apply, real_inner_smul_right, Finset.mul_sum, RingHom.id_apply,
      smul_eq_mul]

theorem pairingL_apply (S : Finset V) (L U : V → ℂ) : pairingL S L U = pairing S L U := rfl

theorem pairing_add_left (S : Finset V) (L L' U : V → ℂ) :
    pairing S (L + L') U = pairing S L U + pairing S L' U := by
  simp only [pairing, Pi.add_apply, inner_add_left, Finset.sum_add_distrib]

theorem pairing_sub_left (S : Finset V) (L L' U : V → ℂ) :
    pairing S (L - L') U = pairing S L U - pairing S L' U := by
  simp only [pairing, Pi.sub_apply, inner_sub_left, Finset.sum_sub_distrib]

theorem pairing_smul_left (S : Finset V) (c : ℝ) (L U : V → ℂ) :
    pairing S (c • L) U = c * pairing S L U := by
  simp only [pairing, Pi.smul_apply, real_inner_smul_left, Finset.mul_sum]

theorem pairing_zero_left (S : Finset V) (U : V → ℂ) : pairing S 0 U = 0 := by
  simp only [pairing, Pi.zero_apply, inner_zero_left, Finset.sum_const_zero]

theorem pairing_sum_left {κ : Type*} (S : Finset V) (s : Finset κ) (L : κ → V → ℂ) (U : V → ℂ) :
    pairing S (∑ k ∈ s, L k) U = ∑ k ∈ s, pairing S (L k) U := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [Finset.sum_empty, Finset.sum_empty, pairing_zero_left]
  | insert k s hk ih => rw [Finset.sum_insert hk, Finset.sum_insert hk, pairing_add_left, ih]

theorem pairing_single_left (S : Finset V) (a : V) (w : ℂ) (U : V → ℂ) :
    pairing S (Pi.single a w) U = if a ∈ S then ⟪w, U a⟫_ℝ else 0 := by
  unfold pairing
  by_cases ha : a ∈ S
  · rw [if_pos ha, Finset.sum_eq_single a]
    · rw [Pi.single_eq_same]
    · intro b _ hb
      rw [Pi.single_eq_of_ne hb, inner_zero_left]
    · intro h
      exact absurd ha h
  · rw [if_neg ha]
    refine Finset.sum_eq_zero fun b hb => ?_
    have hba : b ≠ a := fun h => ha (h ▸ hb)
    rw [Pi.single_eq_of_ne hba, inner_zero_left]

theorem pairing_single_right (S : Finset V) (L : V → ℂ) (a : V) (w : ℂ) :
    pairing S L (Pi.single a w) = if a ∈ S then ⟪L a, w⟫_ℝ else 0 := by
  unfold pairing
  by_cases ha : a ∈ S
  · rw [if_pos ha, Finset.sum_eq_single a]
    · rw [Pi.single_eq_same]
    · intro b _ hb
      rw [Pi.single_eq_of_ne hb, inner_zero_right]
    · intro h
      exact absurd ha h
  · rw [if_neg ha]
    refine Finset.sum_eq_zero fun b hb => ?_
    have hba : b ≠ a := fun h => ha (h ▸ hb)
    rw [Pi.single_eq_of_ne hba, inner_zero_right]

theorem pairing_congr_right (S : Finset V) (L : V → ℂ) {U U' : V → ℂ}
    (h : ∀ a ∈ S, U a = U' a) : pairing S L U = pairing S L U' :=
  Finset.sum_congr rfl fun a ha => by rw [h a ha]

theorem pairing_congr_left (S : Finset V) {L L' : V → ℂ} (U : V → ℂ)
    (h : ∀ a ∈ S, L a = L' a) : pairing S L U = pairing S L' U :=
  Finset.sum_congr rfl fun a ha => by rw [h a ha]

/-- The restriction of `U` to `S`. -/
noncomputable def restr (S : Finset V) (U : V → ℂ) : V → ℂ := fun v => if v ∈ S then U v else 0

theorem restr_apply_mem {S : Finset V} {U : V → ℂ} {v : V} (hv : v ∈ S) : restr S U v = U v := by
  simp [restr, hv]

theorem restr_apply_not_mem {S : Finset V} {U : V → ℂ} {v : V} (hv : v ∉ S) :
    restr S U v = 0 := by
  simp [restr, hv]

theorem pairing_restr (S : Finset V) (L U : V → ℂ) : pairing S L (restr S U) = pairing S L U :=
  pairing_congr_right S L fun _ ha => restr_apply_mem ha

/-- A load supported on `S` whose pairing vanishes identically is zero. -/
theorem eq_zero_of_pairing {S : Finset V} {D : V → ℂ} (hsupp : ∀ v, v ∉ S → D v = 0)
    (h : ∀ U, pairing S D U = 0) : D = 0 := by
  funext v
  by_cases hv : v ∈ S
  · have := h (Pi.single v (D v))
    rw [pairing_single_right, if_pos hv, real_inner_self_eq_norm_sq] at this
    simpa using this
  · exact hsupp v hv

variable {κ : Type*} [Fintype κ]

/-- If the rows vanish on `K`, so does every load in their span. -/
theorem vanishesOn_of_mem_span (S : Finset V) (rows : κ → V → ℂ) (K : Submodule ℝ (V → ℂ))
    (hKr : ∀ U ∈ K, ∀ k, pairing S (rows k) U = 0) {L : V → ℂ}
    (hL : L ∈ Submodule.span ℝ (Set.range rows)) : VanishesOn S L K := by
  obtain ⟨c, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun ℝ).mp hL
  intro U hU
  rw [pairing_sum_left]
  exact Finset.sum_eq_zero fun k _ => by rw [pairing_smul_left, hKr U hU k, mul_zero]

/-- If `K` is the common kernel of the rows (within the vectors supported on `S`), a load supported
on `S` that vanishes on `K` is in the span of the rows (`mem_span_of_iInf_ker_le_ker`). -/
theorem mem_span_of_vanishesOn (S : Finset V) (rows : κ → V → ℂ) (K : Submodule ℝ (V → ℂ))
    (hK : ∀ U : V → ℂ, (∀ v, v ∉ S → U v = 0) → (∀ k, pairing S (rows k) U = 0) → U ∈ K)
    (hsuppR : ∀ k v, v ∉ S → rows k v = 0) {L : V → ℂ} (hsuppL : ∀ v, v ∉ S → L v = 0)
    (hL : VanishesOn S L K) : L ∈ Submodule.span ℝ (Set.range rows) := by
  have hker : ⨅ k, LinearMap.ker (pairingL S (rows k)) ≤ LinearMap.ker (pairingL S L) := by
    intro U hU
    rw [Submodule.mem_iInf] at hU
    rw [LinearMap.mem_ker, pairingL_apply, ← pairing_restr]
    refine hL _ (hK _ (fun v hv => restr_apply_not_mem hv) fun k => ?_)
    have := hU k
    rw [LinearMap.mem_ker, pairingL_apply] at this
    rw [pairing_restr]
    exact this
  obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun ℝ).mp
    (mem_span_of_iInf_ker_le_ker hker)
  have hD : L - ∑ k, c k • rows k = 0 := by
    refine eq_zero_of_pairing (S := S) (fun v hv => ?_) fun U => ?_
    · simp [hsuppL v hv, hsuppR _ v hv]
    · have := congrArg (fun f : (V → ℂ) →ₗ[ℝ] ℝ => f U) hc
      simp only [LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul,
        pairingL_apply] at this
      rw [pairing_sub_left, pairing_sum_left]
      simp only [pairing_smul_left]
      linarith
  rw [sub_eq_zero] at hD
  rw [hD]
  exact Submodule.sum_mem _ fun k _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨k, rfl⟩)

/-- **Genericity transfer** (the paragraph on genericity in Section 3 of the paper). Let the rows
and the load depend analytically on the parameters, let `K y` be the common kernel of the rows
(within the vectors supported on `S`) for generic `y`. If at one parameter value the rows are
independent and the load does not vanish on `K`, then the load does not vanish on `K` for generic
parameters. -/
theorem generic_not_vanishesOn {ι : Type*} [Fintype ι] (S : Finset V)
    (rows : κ → (ι → ℝ) → V → ℂ) (L : (ι → ℝ) → V → ℂ) (K : (ι → ℝ) → Submodule ℝ (V → ℂ))
    (Q : (ι → ℝ) → Prop) (hQ : Generic Q) (hrows : ∀ k, An (rows k)) (hL : An L)
    (hsuppR : ∀ y k v, v ∉ S → rows k y v = 0) (hsuppL : ∀ y v, v ∉ S → L y v = 0)
    (hK : ∀ y, Q y → ∀ U : V → ℂ, (∀ v, v ∉ S → U v = 0) →
      (∀ k, pairing S (rows k y) U = 0) → U ∈ K y)
    (y₀ : ι → ℝ) (hKr : ∀ U ∈ K y₀, ∀ k, pairing S (rows k y₀) U = 0) (h₀ : LinearIndependent ℝ (fun k => rows k y₀))
    (h₀' : ¬ VanishesOn S (L y₀) (K y₀)) :
    Generic (fun y => ¬ VanishesOn S (L y) (K y)) := by
  let F : Option κ → (ι → ℝ) → V → ℂ := fun o y => Option.casesOn' o (L y) (fun k => rows k y)
  have hF : ∀ o, An (F o) := by
    intro o
    cases o with
    | none => exact hL
    | some k => exact hrows k
  have hind₀ : LinearIndependent ℝ (fun o => F o y₀) := by
    show LinearIndependent ℝ (fun o => Option.casesOn' o (L y₀) (fun k => rows k y₀))
    rw [linearIndependent_option']
    exact ⟨h₀, fun hmem => h₀' (vanishesOn_of_mem_span S _ _ hKr hmem)⟩
  have hgen := generic_linearIndependent F hF y₀ hind₀
  refine (hgen.and hQ).mono fun y hy => ?_
  obtain ⟨hy, hQy⟩ := hy
  have hy' : LinearIndependent ℝ (fun o => Option.casesOn' o (L y) (fun k => rows k y)) := hy
  rw [linearIndependent_option'] at hy'
  exact fun hv => hy'.2 (mem_span_of_vanishesOn S _ _ (hK y hQy) (hsuppR y) (hsuppL y) hv)

end Pairing

/-! ### Avoiding finitely many proper subspaces -/

section Avoid

variable {M : Type*} [AddCommGroup M] [Module ℝ M]

theorem subsingleton_bad {T : Submodule ℝ M} {q₀ q₁ : M} (h : q₀ ∉ T ∨ q₁ ∉ T) :
    {c : ℝ | q₀ + c • q₁ ∈ T}.Subsingleton := by
  intro c hc c' hc'
  by_contra hne
  have hd : (c - c') • q₁ ∈ T := by
    have := T.sub_mem hc hc'
    rwa [add_sub_add_left_eq_sub, ← sub_smul] at this
  have h1 : q₁ ∈ T := by
    have := T.smul_mem (c - c')⁻¹ hd
    rwa [smul_smul, inv_mul_cancel₀ (sub_ne_zero.mpr hne), one_smul] at this
  have h0 : q₀ ∈ T := by
    have := T.sub_mem hc (T.smul_mem c h1)
    rwa [add_sub_cancel_right] at this
  rcases h with h | h
  · exact h h0
  · exact h h1

/-- A subspace `F` that is not contained in any of finitely many subspaces `T k` is not contained
in their union. -/
theorem exists_forall_not_mem {κ : Type*} (F : Submodule ℝ M) (s : Finset κ)
    (T : κ → Submodule ℝ M) (h : ∀ k ∈ s, ∃ q ∈ F, q ∉ T k) :
    ∃ q ∈ F, ∀ k ∈ s, q ∉ T k := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨0, F.zero_mem, fun k hk => absurd hk (Finset.notMem_empty k)⟩
  | insert k₀ s hk₀ ih =>
    obtain ⟨q₀, hq₀F, hq₀⟩ := ih fun k hk => h k (mem_insert_of_mem hk)
    obtain ⟨q₁, hq₁F, hq₁⟩ := h k₀ (mem_insert_self k₀ s)
    let b : κ → ℝ := fun k => if hb : ∃ c, q₀ + c • q₁ ∈ T k then hb.choose else 0
    obtain ⟨c, hc⟩ := Infinite.exists_notMem_finset ((insert k₀ s).image b)
    refine ⟨q₀ + c • q₁, F.add_mem hq₀F (F.smul_mem c hq₁F), fun k hk hmem => hc ?_⟩
    have hex : ∃ c, q₀ + c • q₁ ∈ T k := ⟨c, hmem⟩
    have hbk : q₀ + b k • q₁ ∈ T k := by
      simp only [b, dif_pos hex]
      exact hex.choose_spec
    have hsub : q₀ ∉ T k ∨ q₁ ∉ T k := by
      rcases mem_insert.mp hk with rfl | hk'
      · exact Or.inr hq₁
      · exact Or.inl (hq₀ k hk')
    have : c = b k := subsingleton_bad hsub hmem hbk
    rw [this]
    exact mem_image_of_mem b hk

end Avoid

end TwoLevel

end FaithfulUnitDistance
