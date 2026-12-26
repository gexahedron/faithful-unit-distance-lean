module

public import FaithfulUnitDistance.Basic.Flex
public import Mathlib.Analysis.Calculus.Deriv.Comp
public import Mathlib.Analysis.Calculus.Deriv.Prod
public import Mathlib.Analysis.Calculus.Deriv.Add
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.ContDiff.Comp
public import Mathlib.Analysis.Calculus.ContDiff.Operations
public import Mathlib.Analysis.Calculus.FDeriv.Analytic
public import Mathlib.Analysis.Calculus.InverseFunctionTheorem.FDeriv
public import Mathlib.Analysis.InnerProductSpace.Calculus
public import Mathlib.Analysis.Analytic.ChangeOrigin
public import Mathlib.Analysis.Analytic.Composition
public import Mathlib.Analysis.Analytic.Uniqueness
public import Mathlib.Analysis.Analytic.Constructions
public import Mathlib.Analysis.Normed.Ring.Units
public import Mathlib.Analysis.Normed.Module.FiniteDimension
public import Mathlib.Analysis.Normed.Module.Convex
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
public import Mathlib.LinearAlgebra.Complex.FiniteDimensional
public import Mathlib.LinearAlgebra.Basis.VectorSpace
public import Mathlib.Data.Fintype.BigOperators

@[expose] public section

/-!
# Charts at regular points and the separation tests (Lemmas 2.2–2.5 and 6.4 of the paper)

* Lemma 2.2: near a regular point `p₀ ∈ M_G` the unit-length placements form a real-analytic
  manifold whose tangent space is the space of flexes; every flex is the velocity of an analytic
  curve in `M_G` (`exists_analytic_curve`), the flex space has dimension `2|V| - |E|`
  (`finrank_flexSpace`) and nearby points are regular (`eventually_isRegular`).
* Lemma 2.3 (`principle`): if every non-adjacent pair is separated at a regular `p₀`, then
  faithful regular placements exist arbitrarily close to `p₀`.
* Lemma 2.4 (`separated_of_first_order_unit`, `separated_of_first_order_coincident`).
* Lemma 2.5 (`exists_multipliers`, `separated_of_second_order`).
* Lemma 6.6 (`second_derivative_of_multipliers`).

## The Lean route

The paper invokes the real-analytic implicit function theorem. Here the chart is built with the
analytic inverse function theorem of Mathlib (`HasStrictFDerivAt.toOpenPartialHomeomorph` and
`OpenPartialHomeomorph.analyticAt_symm'`), applied to
`Φ p = (squared edge lengths of p, π (p - p₀))`, where `π` is a continuous linear projection of
`V → ℂ` onto the flex space `F` at `p₀` (a left inverse of the inclusion of `F`). Regularity makes
the derivative of `Φ` at `p₀` bijective. The map `Ψ w = Φ⁻¹ (1, w)` is analytic near `0 ∈ F`, has
derivative the inclusion `F → V → ℂ` at `0`, takes values in `M_G`, and every point of `M_G` near
`p₀` is `Ψ (π (p - p₀))` (`exists_chart`). This replaces the paper's chart `B`: instead of a
connected neighbourhood in `M_G` we work on a ball of `F`, which is connected, and the chart-free
definition of `Separated` (not vanishing on any neighbourhood of `p₀` in `M_G`) is transported to
the ball through `Ψ`. Regularity is open since `R(p) ∘ S` (with `S` a right inverse of the
rigidity map at `p₀`) depends continuously on `p` and is the identity at `p₀`, and the units of
the ring of endomorphisms form an open set.

In the first-order test (b) the paper expands `g_{xy} (γ t) = t² |q_x - q_y|² + O(t³)`; here we
use instead that `γ t x - γ t y` has derivative `q x - q y ≠ 0` at `0`, so it does not vanish
identically near `0`. The second-order identities are proved for `C²` curves by differentiating
`⟪γ_u - γ_v, γ_u' - γ_v'⟫ = 0` once more (`inner_second_deriv`).
-/

namespace FaithfulUnitDistance

open SimpleGraph Filter Topology
open scoped InnerProductSpace

variable {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

/-- `|q u - q v|²` on the edge `e = uv`. -/
noncomputable def edgeSqNorm (q : V → ℂ) (e : G.edgeSet) : ℝ :=
  Sym2.lift ⟨fun u v => ‖q u - q v‖ ^ 2, fun u v => by simp only [norm_sub_rev]⟩ e.1

variable {G} {p₀ : V → ℂ}

/-! ### Basic facts about the rigidity map -/

omit [Fintype V] [DecidableEq V] [DecidableRel G.Adj] in
lemma rigidityMap_mk (p q : V → ℂ) {u v : V} (h : s(u, v) ∈ G.edgeSet) :
    rigidityMap G p q ⟨s(u, v), h⟩ = ⟪p u - p v, q u - q v⟫_ℝ := rfl

omit [Fintype V] [DecidableEq V] [DecidableRel G.Adj] in
lemma edgeSqNorm_mk (q : V → ℂ) {u v : V} (h : s(u, v) ∈ G.edgeSet) :
    edgeSqNorm G q ⟨s(u, v), h⟩ = ‖q u - q v‖ ^ 2 := rfl

omit [Fintype V] [DecidableEq V] [DecidableRel G.Adj] in
lemma mem_flexSpace_iff_rigidityMap (p q : V → ℂ) :
    q ∈ flexSpace G p ↔ rigidityMap G p q = 0 := by
  constructor
  · intro hq
    funext ⟨e, he⟩
    induction e using Sym2.ind with
    | _ u v => exact hq u v he
  · intro hq u v h
    exact congrFun hq ⟨s(u, v), h⟩

omit [Fintype V] [DecidableEq V] [DecidableRel G.Adj] in
lemma flexSpace_eq_ker (p : V → ℂ) : flexSpace G p = LinearMap.ker (rigidityMap G p) := by
  ext q
  rw [LinearMap.mem_ker]
  exact mem_flexSpace_iff_rigidityMap p q

omit [Fintype V] [DecidableEq V] [DecidableRel G.Adj] in
lemma mem_unitSet_iff (p : V → ℂ) : p ∈ unitSet G ↔ edgeSqNorm G p = fun _ => 1 := by
  constructor
  · intro hp
    funext ⟨e, he⟩
    induction e using Sym2.ind with
    | _ u v =>
      show ‖p u - p v‖ ^ 2 = 1
      rw [hp u v he, one_pow]
  · intro hp u v h
    have : ‖p u - p v‖ ^ 2 = 1 := congrFun hp ⟨s(u, v), h⟩
    exact (pow_eq_one_iff_of_nonneg (norm_nonneg _) two_ne_zero).1 this

/-- The rigidity map as a continuous linear map. -/
noncomputable def rigidityCLM (p : V → ℂ) : (V → ℂ) →L[ℝ] (G.edgeSet → ℝ) :=
  LinearMap.toContinuousLinearMap (rigidityMap G p)

omit [DecidableEq V] [DecidableRel G.Adj] in
lemma rigidityCLM_apply (p q : V → ℂ) : rigidityCLM (G := G) p q = rigidityMap G p q := rfl

/-! ### Analyticity and derivative of the squared edge lengths -/

/-- `z ↦ |z|²` composed with an analytic map to `ℂ` is analytic. -/
lemma analyticAt_norm_sq_comp {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {g : E → ℂ}
    {x : E} (hg : AnalyticAt ℝ g x) : AnalyticAt ℝ (fun y => ‖g y‖ ^ 2) x := by
  have hre : AnalyticAt ℝ (fun y => (g y).re) x := (Complex.reCLM.analyticAt _).comp hg
  have him : AnalyticAt ℝ (fun y => (g y).im) x := (Complex.imCLM.analyticAt _).comp hg
  have : (fun y => ‖g y‖ ^ 2) = fun y => (g y).re * (g y).re + (g y).im * (g y).im := by
    funext y
    rw [Complex.sq_norm, Complex.normSq_apply]
  rw [this]
  exact (hre.mul hre).add (him.mul him)

omit [DecidableEq V] in
lemma analyticAt_apply_sub (u v : V) (p : V → ℂ) :
    AnalyticAt ℝ (fun p : V → ℂ => p u - p v) p :=
  ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : V => ℂ) u) -
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : V => ℂ) v)).analyticAt p

omit [DecidableEq V] in
lemma analyticAt_edgeSqNorm (p : V → ℂ) : AnalyticAt ℝ (edgeSqNorm G) p := by
  refine AnalyticAt.pi (f := fun e (p : V → ℂ) => edgeSqNorm G p e) (fun e => ?_)
  obtain ⟨e, he⟩ := e
  induction e using Sym2.ind with
  | _ u v => exact analyticAt_norm_sq_comp (analyticAt_apply_sub u v p)

omit [DecidableEq V] [DecidableRel G.Adj] in
lemma hasFDerivAt_edgeSqNorm (p : V → ℂ) :
    HasFDerivAt (edgeSqNorm G) ((2 : ℝ) • rigidityCLM (G := G) p) p := by
  rw [hasFDerivAt_pi']
  rintro ⟨e, he⟩
  induction e using Sym2.ind with
  | _ u v =>
    have := ((hasFDerivAt_apply (𝕜 := ℝ) u p).sub (hasFDerivAt_apply (𝕜 := ℝ) v p)).norm_sq
    refine this.congr_fderiv (ContinuousLinearMap.ext fun q => ?_)
    simp [rigidityCLM_apply, rigidityMap_mk]
    ring

/-! ### The chart -/

/-- **Lemma 2.2** (chart). Near a regular point `p₀ ∈ M_G` there is an analytic map `Ψ` from a
neighbourhood of `0` in the flex space `F` to `M_G`, with `Ψ 0 = p₀` and derivative the inclusion
of `F`, such that every point of `M_G` near `p₀` is the image of a point near `0`. -/
theorem exists_chart (hp : p₀ ∈ unitSet G) (hreg : IsRegular G p₀) :
    ∃ Ψ : flexSpace G p₀ → V → ℂ, AnalyticAt ℝ Ψ 0 ∧ Ψ 0 = p₀ ∧
      HasFDerivAt Ψ (flexSpace G p₀).subtypeL 0 ∧
      (∀ᶠ w in 𝓝 0, Ψ w ∈ unitSet G) ∧
      ∀ S ∈ 𝓝 (0 : flexSpace G p₀), ∀ᶠ p in 𝓝[unitSet G] p₀, ∃ w ∈ S, Ψ w = p := by
  classical
  set F := flexSpace G p₀ with hFdef
  -- a continuous projection onto `F`
  obtain ⟨π₀, hπ₀⟩ := LinearMap.exists_leftInverse_of_injective F.subtype (Submodule.ker_subtype F)
  set π : (V → ℂ) →L[ℝ] F := LinearMap.toContinuousLinearMap π₀ with hπdef
  have hπ : ∀ w : F, π (w : V → ℂ) = w := fun w => LinearMap.congr_fun hπ₀ w
  have hR0 : ∀ w : F, rigidityMap G p₀ (w : V → ℂ) = 0 :=
    fun w => (mem_flexSpace_iff_rigidityMap p₀ _).1 w.2
  -- the map `Φ` and its derivative
  set Φ : (V → ℂ) → (G.edgeSet → ℝ) × F := fun p => (edgeSqNorm G p, π (p - p₀)) with hΦdef
  set L : (V → ℂ) →L[ℝ] (G.edgeSet → ℝ) × F :=
    ((2 : ℝ) • rigidityCLM (G := G) p₀).prod π with hLdef
  have hΦd : HasFDerivAt Φ L p₀ := by
    have h2 : HasFDerivAt (fun p => π (p - p₀)) π p₀ :=
      (π.hasFDerivAt.comp p₀ ((hasFDerivAt_id p₀).sub_const p₀)).congr_fderiv π.comp_id
    exact (hasFDerivAt_edgeSqNorm p₀).prodMk h2
  have hΦa : ∀ p, AnalyticAt ℝ Φ p := by
    intro p
    have h2 : AnalyticAt ℝ (fun p : V → ℂ => π (p - p₀)) p :=
      (π.analyticAt _).comp (analyticAt_id.sub (analyticAt_const (v := p₀)))
    exact (analyticAt_edgeSqNorm p).prod h2
  have hL : ∀ q, L q = ((2 : ℝ) • rigidityMap G p₀ q, π q) := fun q => rfl
  have hinj : Function.Injective L := by
    refine (injective_iff_map_eq_zero L).2 fun q hq => ?_
    rw [hL, Prod.mk_eq_zero] at hq
    have hRq : rigidityMap G p₀ q = 0 := (smul_eq_zero.1 hq.1).resolve_left two_ne_zero
    have hqF : q ∈ F := (mem_flexSpace_iff_rigidityMap p₀ q).2 hRq
    have : (⟨q, hqF⟩ : F) = 0 := by rw [← hπ ⟨q, hqF⟩]; exact hq.2
    exact congrArg Subtype.val this
  have hsurj : Function.Surjective L := by
    rintro ⟨a, w⟩
    obtain ⟨q₁, hq₁⟩ := hreg ((1 / 2 : ℝ) • a)
    refine ⟨q₁ + ((w : V → ℂ) - (π q₁ : V → ℂ)), ?_⟩
    rw [hL]
    refine Prod.ext ?_ ?_
    · show (2 : ℝ) • rigidityMap G p₀ (q₁ + ((w : V → ℂ) - (π q₁ : V → ℂ))) = a
      rw [map_add, map_sub, hR0, hR0, hq₁, sub_zero, add_zero, smul_smul]
      norm_num
    · show π (q₁ + ((w : V → ℂ) - (π q₁ : V → ℂ))) = w
      rw [map_add, map_sub, hπ, hπ]
      abel
  set i : (V → ℂ) ≃L[ℝ] (G.edgeSet → ℝ) × F :=
    (LinearEquiv.ofBijective (L : (V → ℂ) →ₗ[ℝ] (G.edgeSet → ℝ) × F)
      ⟨hinj, hsurj⟩).toContinuousLinearEquiv with hidef
  have hi : (i : (V → ℂ) →L[ℝ] (G.edgeSet → ℝ) × F) = L := by
    ext1 q
    rfl
  have hfd : fderiv ℝ Φ p₀ = i := by rw [hi]; exact hΦd.fderiv
  have hstrict : HasStrictFDerivAt Φ (i : (V → ℂ) →L[ℝ] (G.edgeSet → ℝ) × F) p₀ := by
    rw [← hfd]; exact (hΦa p₀).hasStrictFDerivAt
  set h := hstrict.toOpenPartialHomeomorph Φ with hhdef
  have hcoe : (h : (V → ℂ) → (G.edgeSet → ℝ) × F) = Φ := rfl
  have hsrc : p₀ ∈ h.source := hstrict.mem_toOpenPartialHomeomorph_source
  have hΦM : ∀ p ∈ unitSet G, Φ p = (fun _ => 1, π (p - p₀)) := fun p hpM => by
    simp only [hΦdef, (mem_unitSet_iff p).1 hpM]
  have hΦp₀ : Φ p₀ = (fun _ => 1, 0) := by rw [hΦM p₀ hp, sub_self, map_zero]
  have hsymm_an : AnalyticAt ℝ h.symm (h p₀) := h.analyticAt_symm' hsrc (hΦa p₀) hfd
  rw [hcoe, hΦp₀] at hsymm_an
  have hsymm_d : HasFDerivAt h.symm (i.symm : (G.edgeSet → ℝ) × F →L[ℝ] (V → ℂ)) (Φ p₀) :=
    hstrict.to_localInverse.hasFDerivAt
  rw [hΦp₀] at hsymm_d
  have htgt : ((fun _ => 1, 0) : (G.edgeSet → ℝ) × F) ∈ h.target := by
    rw [← hΦp₀]; exact h.map_source hsrc
  refine ⟨fun w => h.symm (fun _ => 1, w), ?_, ?_, ?_, ?_, ?_⟩
  · have hin : AnalyticAt ℝ (fun w : F => ((fun _ => (1 : ℝ)), w) : F → (G.edgeSet → ℝ) × F) 0 :=
      analyticAt_const.prod analyticAt_id
    exact hsymm_an.comp hin
  · show h.symm (fun _ => 1, 0) = p₀
    rw [← hΦp₀]
    exact h.left_inv hsrc
  · have hin : HasFDerivAt (fun w : F => ((fun _ => (1 : ℝ)), w) : F → (G.edgeSet → ℝ) × F)
        (ContinuousLinearMap.inr ℝ (G.edgeSet → ℝ) F) 0 :=
      (hasFDerivAt_const _ _).prodMk (hasFDerivAt_id _)
    refine (hsymm_d.comp (0 : F) hin).congr_fderiv (ContinuousLinearMap.ext fun w => ?_)
    show i.symm (0, w) = (w : V → ℂ)
    rw [ContinuousLinearEquiv.symm_apply_eq]
    show (0, w) = L w
    rw [hL, hR0, hπ, smul_zero]
  · have hcont : Continuous (fun w : F => ((fun _ => (1 : ℝ)), w) : F → (G.edgeSet → ℝ) × F) :=
      continuous_const.prodMk continuous_id
    have hT : ∀ᶠ w in 𝓝 (0 : F), ((fun _ => (1 : ℝ)), w) ∈ h.target :=
      hcont.continuousAt.preimage_mem_nhds (h.open_target.mem_nhds htgt)
    filter_upwards [hT] with w hw
    rw [mem_unitSet_iff]
    have : Φ (h.symm (fun _ => 1, w)) = (fun _ => 1, w) := h.right_inv hw
    exact congrArg Prod.fst this
  · intro S hS
    rw [eventually_nhdsWithin_iff]
    have hcont : Tendsto (fun p => π (p - p₀)) (𝓝 p₀) (𝓝 0) := by
      have hc : Continuous (fun p : V → ℂ => π (p - p₀)) :=
        π.continuous.comp (continuous_id.sub continuous_const)
      have := hc.tendsto p₀
      simpa using this
    filter_upwards [h.open_source.mem_nhds hsrc, hcont hS] with p hps hpS hpM
    refine ⟨π (p - p₀), hpS, ?_⟩
    show h.symm (fun _ => 1, π (p - p₀)) = p
    rw [← hΦM p hpM]
    exact h.left_inv hps

/-! ### Lemma 2.2 -/

/-- **Lemma 2.2** (dimension). -/
theorem finrank_flexSpace (hreg : IsRegular G p₀) :
    Module.finrank ℝ (flexSpace G p₀) = 2 * Fintype.card V - Fintype.card G.edgeSet := by
  have h1 := LinearMap.finrank_range_add_finrank_ker (rigidityMap G p₀)
  rw [LinearMap.range_eq_top.2 hreg, finrank_top, Module.finrank_fintype_fun_eq_card,
    ← flexSpace_eq_ker] at h1
  have h2 : Module.finrank ℝ (V → ℂ) = 2 * Fintype.card V := by
    rw [Module.finrank_pi_fintype]
    simp [Complex.finrank_real_complex, mul_comm]
  omega

/-- **Lemma 2.2** (regularity is open). -/
theorem eventually_isRegular (hreg : IsRegular G p₀) : ∀ᶠ p in 𝓝 p₀, IsRegular G p := by
  obtain ⟨S, hS⟩ := (rigidityCLM (G := G) p₀).exists_rightInverse_of_surjective
    (LinearMap.range_eq_top.2 hreg)
  set T : (V → ℂ) → (G.edgeSet → ℝ) →L[ℝ] (G.edgeSet → ℝ) :=
    fun p => (rigidityCLM (G := G) p).comp S with hTdef
  have hT : Continuous T := by
    rw [continuous_clm_apply]
    intro a
    refine continuous_pi (fun e => ?_)
    obtain ⟨e, he⟩ := e
    induction e using Sym2.ind with
    | _ u v =>
      show Continuous fun p : V → ℂ => ⟪p u - p v, S a u - S a v⟫_ℝ
      have h1 : Continuous fun p : V → ℂ => p u - p v :=
        (continuous_apply u).sub (continuous_apply v)
      exact h1.inner continuous_const
  have hT0 : T p₀ = 1 := hS
  have hU : {A : (G.edgeSet → ℝ) →L[ℝ] (G.edgeSet → ℝ) | IsUnit A} ∈ 𝓝 (T p₀) := by
    rw [hT0]; exact Units.isOpen.mem_nhds isUnit_one
  filter_upwards [hT.continuousAt.preimage_mem_nhds hU] with p hp
  obtain ⟨u, hu⟩ := hp
  intro a
  refine ⟨S (u.inv a), ?_⟩
  have : T p (u.inv a) = a := by
    rw [← hu]
    show (u.val * u.inv) a = a
    rw [u.val_inv]
    rfl
  exact this

/-- **Lemma 2.2** (curves). Every infinitesimal flex at a regular point of `M_G` is the velocity of
an analytic curve in `M_G`. -/
theorem exists_analytic_curve (hp : p₀ ∈ unitSet G) (hreg : IsRegular G p₀) {q : V → ℂ}
    (hq : q ∈ flexSpace G p₀) :
    ∃ γ : ℝ → V → ℂ, AnalyticAt ℝ γ 0 ∧ γ 0 = p₀ ∧ HasDerivAt γ q 0 ∧
      ∀ᶠ t in 𝓝 0, γ t ∈ unitSet G := by
  obtain ⟨Ψ, hΨa, hΨ0, hΨd, hΨM, -⟩ := exists_chart hp hreg
  set w : flexSpace G p₀ := ⟨q, hq⟩
  have hl : AnalyticAt ℝ (fun t : ℝ => t • w) 0 := analyticAt_id.smul analyticAt_const
  have hl0 : (fun t : ℝ => t • w) 0 = 0 := zero_smul ℝ w
  refine ⟨fun t => Ψ (t • w), ?_, ?_, ?_, ?_⟩
  · exact hΨa.comp_of_eq hl hl0
  · show Ψ ((0 : ℝ) • w) = p₀
    rw [zero_smul, hΨ0]
  · have hd : HasDerivAt (fun t : ℝ => t • w) w 0 := by
      simpa using HasDerivAt.smul_const (hasDerivAt_id (0 : ℝ)) w
    exact hΨd.comp_hasDerivAt_of_eq (0 : ℝ) hd hl0.symm
  · have : Tendsto (fun t : ℝ => t • w) (𝓝 0) (𝓝 0) := by
      rw [← hl0]; exact hl.continuousAt.tendsto
    exact this.eventually hΨM

/-! ### Lemma 2.3 -/

/-- Finitely many analytic functions on a connected open set, none of which vanishes identically,
have a common non-zero point in every non-empty open subset (identity theorem). -/
theorem exists_forall_ne_zero {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {U : Set E} (hUc : IsPreconnected U) {κ : Type*} (s : Finset κ) (f : κ → E → ℝ)
    (hf : ∀ k ∈ s, AnalyticOnNhd ℝ (f k) U) (hne : ∀ k ∈ s, ∃ x ∈ U, f k x ≠ 0)
    {W : Set E} (hW : IsOpen W) (hWU : W ⊆ U) (hWne : W.Nonempty) :
    ∃ x ∈ W, ∀ k ∈ s, f k x ≠ 0 := by
  classical
  induction s using Finset.induction_on generalizing W with
  | empty =>
    obtain ⟨x, hx⟩ := hWne
    exact ⟨x, hx, by simp⟩
  | insert a s ha ih =>
    have hfa := hf a (Finset.mem_insert_self a s)
    obtain ⟨x, hxW, hxa⟩ : ∃ x ∈ W, f a x ≠ 0 := by
      by_contra! H
      obtain ⟨z, hz⟩ := hWne
      have hz0 : f a =ᶠ[𝓝 z] 0 := Filter.eventually_of_mem (hW.mem_nhds hz) H
      obtain ⟨y, hyU, hy⟩ := hne a (Finset.mem_insert_self a s)
      exact hy (hfa.eqOn_zero_of_preconnected_of_eventuallyEq_zero hUc (hWU hz) hz0 hyU)
    have hW' : IsOpen (W ∩ f a ⁻¹' {0}ᶜ) :=
      (hfa.continuousOn.mono hWU).isOpen_inter_preimage hW isOpen_compl_singleton
    obtain ⟨y, ⟨hyW, hya⟩, hy⟩ := ih (fun k hk => hf k (Finset.mem_insert_of_mem hk))
      (fun k hk => hne k (Finset.mem_insert_of_mem hk)) hW'
      (Set.inter_subset_left.trans hWU) ⟨x, hxW, hxa⟩
    refine ⟨y, hyW, fun k hk => ?_⟩
    rcases Finset.mem_insert.1 hk with rfl | hk
    · exact hya
    · exact hy k hk

/-- **Lemma 2.3** (principle). -/
theorem principle (hp : p₀ ∈ unitSet G) (hreg : IsRegular G p₀)
    (hsep : ∀ x y, x ≠ y → ¬ G.Adj x y → Separated G p₀ x y) :
    ∀ U ∈ 𝓝 p₀, ∃ p ∈ U, p ∈ unitSet G ∧ IsFaithfulC G p ∧ IsRegular G p := by
  classical
  intro U hU
  obtain ⟨Ψ, hΨa, hΨ0, -, hΨM, hΨS⟩ := exists_chart hp hreg
  have hc : Tendsto Ψ (𝓝 0) (𝓝 p₀) := by
    have := hΨa.continuousAt.tendsto
    rwa [hΨ0] at this
  have hev : ∀ᶠ w in 𝓝 (0 : flexSpace G p₀),
      AnalyticAt ℝ Ψ w ∧ Ψ w ∈ U ∧ IsRegular G (Ψ w) ∧ Ψ w ∈ unitSet G :=
    hΨa.eventually_analyticAt.and ((hc.eventually hU).and
      ((hc.eventually (eventually_isRegular hreg)).and hΨM))
  obtain ⟨r, hr, hball⟩ := Metric.eventually_nhds_iff_ball.1 hev
  set B := Metric.ball (0 : flexSpace G p₀) r with hBdef
  -- the functions `g_{xy}` and `g_{xy} - 1` along the chart
  set s : Finset (V × V × Bool) :=
    Finset.univ.filter (fun k => k.1 ≠ k.2.1 ∧ ¬ G.Adj k.1 k.2.1) with hsdef
  set f : V × V × Bool → flexSpace G p₀ → ℝ :=
    fun k w => ‖Ψ w k.1 - Ψ w k.2.1‖ ^ 2 - if k.2.2 then 1 else 0 with hfdef
  have hfa : ∀ k ∈ s, AnalyticOnNhd ℝ (f k) B := by
    intro k _ w hw
    have hΨw := (hball w hw).1
    have : AnalyticAt ℝ (fun w => Ψ w k.1 - Ψ w k.2.1) w :=
      (analyticAt_apply_sub k.1 k.2.1 (Ψ w)).comp hΨw
    exact (analyticAt_norm_sq_comp this).sub analyticAt_const
  have hfne : ∀ k ∈ s, ∃ w ∈ B, f k w ≠ 0 := by
    rintro ⟨x, y, b⟩ hk
    simp only [hsdef, Finset.mem_filter, Finset.mem_univ, true_and] at hk
    by_contra! H
    have hev' : ∀ᶠ p in 𝓝[unitSet G] p₀, ‖p x - p y‖ ^ 2 - (if b then 1 else 0) = 0 :=
      (hΨS B (Metric.ball_mem_nhds 0 hr)).mono fun p ⟨w, hwB, hwp⟩ => by
        rw [← hwp]; exact H w hwB
    cases b with
    | false =>
      refine (hsep x y hk.1 hk.2).1 (hev'.mono fun p hp => ?_)
      simp only [Bool.false_eq_true, ↓reduceIte, sub_zero] at hp
      exact pow_eq_zero_iff two_ne_zero |>.1 hp
    | true =>
      refine (hsep x y hk.1 hk.2).2 (hev'.mono fun p hp => ?_)
      simp only [↓reduceIte] at hp
      exact (pow_eq_one_iff_of_nonneg (norm_nonneg _) two_ne_zero).1 (sub_eq_zero.1 hp)
  obtain ⟨w, hwB, hw⟩ := exists_forall_ne_zero (convex_ball (0 : flexSpace G p₀) r).isPreconnected
    s f hfa hfne Metric.isOpen_ball subset_rfl ⟨0, Metric.mem_ball_self hr⟩
  obtain ⟨-, hwU, hwreg, hwM⟩ := hball w hwB
  refine ⟨Ψ w, hwU, hwM, ⟨?_, fun u v => ⟨fun h1 => ?_, fun hadj => hwM u v hadj⟩⟩, hwreg⟩
  · intro x y hxy
    by_contra hne
    by_cases hadj : G.Adj x y
    · have := hwM x y hadj
      rw [hxy, sub_self, norm_zero] at this
      exact zero_ne_one this
    · have hk : (x, y, false) ∈ s := by
        simp only [hsdef, Finset.mem_filter, Finset.mem_univ, true_and]; exact ⟨hne, hadj⟩
      apply hw _ hk
      simp [hfdef, hxy]
  · by_contra hadj
    by_cases huv : u = v
    · rw [huv, sub_self, norm_zero] at h1
      exact zero_ne_one h1
    · have hk : (u, v, true) ∈ s := by
        simp only [hsdef, Finset.mem_filter, Finset.mem_univ, true_and]; exact ⟨huv, hadj⟩
      apply hw _ hk
      simp [hfdef, h1]

/-! ### Separation -/

omit [Fintype V] [DecidableEq V] [DecidableRel G.Adj] in
/-- If the distance of `x, y` in `p₀` differs from `c`, it is not eventually `c` near `p₀` in
`M_G`. -/
lemma not_eventually_norm_eq (hp : p₀ ∈ unitSet G) {x y : V} {c : ℝ} (h : ‖p₀ x - p₀ y‖ ≠ c) :
    ¬ ∀ᶠ p in 𝓝[unitSet G] p₀, ‖p x - p y‖ = c := by
  intro hev
  have hcont : ∀ᶠ p in 𝓝 p₀, ‖p x - p y‖ ≠ c :=
    ((continuous_apply x).sub (continuous_apply y)).norm.continuousAt.eventually_ne h
  have : (𝓝[unitSet G] p₀).NeBot := mem_closure_iff_nhdsWithin_neBot.1 (subset_closure hp)
  obtain ⟨p, hp1, hp2⟩ := (hev.and (nhdsWithin_le_nhds hcont)).exists
  exact hp2 hp1

/-- A pair whose distance in `p₀` is neither `0` nor `1` is separated. -/
theorem separated_of_dist (hp : p₀ ∈ unitSet G) {x y : V} (h0 : ‖p₀ x - p₀ y‖ ≠ 0)
    (h1 : ‖p₀ x - p₀ y‖ ≠ 1) : Separated G p₀ x y :=
  ⟨not_eventually_norm_eq hp h0, not_eventually_norm_eq hp h1⟩

omit [Fintype V] [DecidableEq V] [DecidableRel G.Adj] in
lemma tendsto_curve {γ : ℝ → V → ℂ} (hc : ContinuousAt γ 0) (h0 : γ 0 = p₀)
    (hM : ∀ᶠ t in 𝓝 0, γ t ∈ unitSet G) : Tendsto γ (𝓝 0) (𝓝[unitSet G] p₀) :=
  tendsto_nhdsWithin_iff.2 ⟨by rw [← h0]; exact hc.tendsto, hM⟩

/-- Separation from curves: it suffices to exhibit curves in `M_G` through `p₀` along which the
distance is not eventually `0`, respectively not eventually `1`. -/
theorem separated_of_curves (hp : p₀ ∈ unitSet G) {x y : V}
    (h0 : ∃ γ : ℝ → V → ℂ, ContinuousAt γ 0 ∧ γ 0 = p₀ ∧ (∀ᶠ t in 𝓝 0, γ t ∈ unitSet G) ∧
      ∃ᶠ t in 𝓝 0, ‖γ t x - γ t y‖ ≠ 0)
    (h1 : ∃ γ : ℝ → V → ℂ, ContinuousAt γ 0 ∧ γ 0 = p₀ ∧ (∀ᶠ t in 𝓝 0, γ t ∈ unitSet G) ∧
      ∃ᶠ t in 𝓝 0, ‖γ t x - γ t y‖ ≠ 1) :
    Separated G p₀ x y := by
  constructor
  · intro hev
    obtain ⟨γ, hc, hγ0, hM, hfr⟩ := h0
    obtain ⟨t, ht1, ht2⟩ := (hfr.and_eventually ((tendsto_curve hc hγ0 hM).eventually hev)).exists
    exact ht1 ht2
  · intro hev
    obtain ⟨γ, hc, hγ0, hM, hfr⟩ := h1
    obtain ⟨t, ht1, ht2⟩ := (hfr.and_eventually ((tendsto_curve hc hγ0 hM).eventually hev)).exists
    exact ht1 ht2

/-- **Lemma 2.4 (a)** (first-order test, unit pairs). -/
theorem separated_of_first_order_unit (hp : p₀ ∈ unitSet G) (hreg : IsRegular G p₀) {x y : V}
    (hd : ‖p₀ x - p₀ y‖ = 1) {q : V → ℂ} (hq : q ∈ flexSpace G p₀)
    (h : ⟪p₀ x - p₀ y, q x - q y⟫_ℝ ≠ 0) : Separated G p₀ x y := by
  refine ⟨not_eventually_norm_eq hp (by rw [hd]; exact one_ne_zero), fun hev => ?_⟩
  obtain ⟨γ, hγa, hγ0, hγd, hγM⟩ := exists_analytic_curve hp hreg hq
  have h1 : (fun t => ‖γ t x - γ t y‖ ^ 2) =ᶠ[𝓝 0] fun _ => (1 : ℝ) :=
    ((tendsto_curve hγa.continuousAt hγ0 hγM).eventually hev).mono fun t ht => by
      simp only [ht, one_pow]
  have hD : HasDerivAt (fun t => ‖γ t x - γ t y‖ ^ 2) (2 * ⟪γ 0 x - γ 0 y, q x - q y⟫_ℝ) 0 :=
    HasDerivAt.norm_sq (HasDerivAt.sub (hasDerivAt_pi.1 hγd x) (hasDerivAt_pi.1 hγd y))
  have hD1 : HasDerivAt (fun t => ‖γ t x - γ t y‖ ^ 2) 0 0 :=
    HasDerivAt.congr_of_eventuallyEq (hasDerivAt_const (0 : ℝ) (1 : ℝ)) h1
  rw [hγ0] at hD
  have := HasDerivAt.unique hD hD1
  exact h (by linarith)

/-- **Lemma 2.4 (b)** (first-order test, coincident pairs). -/
theorem separated_of_first_order_coincident (hp : p₀ ∈ unitSet G) (hreg : IsRegular G p₀)
    {x y : V} (hd : p₀ x = p₀ y) {q : V → ℂ} (hq : q ∈ flexSpace G p₀) (h : q x ≠ q y) :
    Separated G p₀ x y := by
  refine ⟨fun hev => ?_, not_eventually_norm_eq hp (by rw [hd, sub_self, norm_zero]; norm_num)⟩
  obtain ⟨γ, hγa, hγ0, hγd, hγM⟩ := exists_analytic_curve hp hreg hq
  have h0 : (fun t => γ t x - γ t y) =ᶠ[𝓝 0] fun _ => (0 : ℂ) :=
    ((tendsto_curve hγa.continuousAt hγ0 hγM).eventually hev).mono fun t ht => norm_eq_zero.1 ht
  have hD : HasDerivAt (fun t => γ t x - γ t y) (q x - q y) 0 :=
    HasDerivAt.sub (hasDerivAt_pi.1 hγd x) (hasDerivAt_pi.1 hγd y)
  have hD0 : HasDerivAt (fun t => γ t x - γ t y) 0 0 :=
    HasDerivAt.congr_of_eventuallyEq (hasDerivAt_const (0 : ℝ) (0 : ℂ)) h0
  exact h (sub_eq_zero.1 (HasDerivAt.unique hD hD0))

/-- **Lemma 2.5** (multipliers): a linear form that vanishes on the flexes at a regular point is a
unique combination of the edge forms. -/
theorem exists_multipliers (hreg : IsRegular G p₀) {ℓ : (V → ℂ) →ₗ[ℝ] ℝ}
    (hℓ : ∀ q ∈ flexSpace G p₀, ℓ q = 0) :
    ∃! μ : G.edgeSet → ℝ, ∀ q, ℓ q = ∑ e, μ e * rigidityMap G p₀ q e := by
  classical
  obtain ⟨S, hS⟩ := (rigidityMap G p₀).exists_rightInverse_of_surjective
    (LinearMap.range_eq_top.2 hreg)
  have hRS : ∀ a, rigidityMap G p₀ (S a) = a := fun a => LinearMap.congr_fun hS a
  refine ⟨fun e => ℓ (S (Pi.single e 1)), fun q => ?_, fun μ hμ => ?_⟩
  · have hker : q - S (rigidityMap G p₀ q) ∈ flexSpace G p₀ := by
      rw [mem_flexSpace_iff_rigidityMap, map_sub, hRS, sub_self]
    have h1 := hℓ _ hker
    rw [map_sub, sub_eq_zero] at h1
    rw [h1]
    conv_lhs => rw [← Finset.univ_sum_single (rigidityMap G p₀ q)]
    simp only [map_sum]
    refine Finset.sum_congr rfl fun e _ => ?_
    have hsingle : (Pi.single e (rigidityMap G p₀ q e) : G.edgeSet → ℝ) =
        rigidityMap G p₀ q e • Pi.single e 1 := by
      ext j
      by_cases hj : j = e
      · subst hj; simp
      · simp [hj]
    rw [hsingle, map_smul, map_smul, smul_eq_mul, mul_comm]
  · funext e
    have := hμ (S (Pi.single e 1))
    rw [hRS] at this
    show μ e = ℓ (S (Pi.single e 1))
    rw [this]
    simp [Pi.single_apply]

/-! ### Second-order calculus along `C²` curves -/

omit [DecidableEq V] in
lemma curve_facts {γ : ℝ → V → ℂ} (hγ : ContDiffAt ℝ 2 γ 0) :
    (∀ᶠ t in 𝓝 0, HasDerivAt γ (deriv γ t) t) ∧ HasDerivAt (deriv γ) (deriv (deriv γ) 0) 0 := by
  refine ⟨(hγ.eventually (by simp)).mono fun t ht =>
    (ht.differentiableAt (by simp)).hasDerivAt, ?_⟩
  have h1 : ContDiffAt ℝ 1 (fderiv ℝ γ) 0 := hγ.fderiv_right one_add_one_eq_two.le
  have h2 : ContDiffAt ℝ 1 (fun t => fderiv ℝ γ t 1) 0 := h1.clm_apply contDiffAt_const
  have h3 : ContDiffAt ℝ 1 (deriv γ) 0 := by
    have : (fun t => fderiv ℝ γ t 1) = deriv γ := funext fun t => fderiv_apply_one_eq_deriv
    rwa [this] at h2
  exact (h3.differentiableAt (by simp)).hasDerivAt

omit [DecidableEq V] in
/-- Differentiating `|γ_u - γ_v|² = 1` twice. -/
lemma inner_second_deriv {γ : ℝ → V → ℂ} (hγ : ContDiffAt ℝ 2 γ 0) {u v : V}
    (h1 : ∀ᶠ t in 𝓝 0, ‖γ t u - γ t v‖ = 1) :
    ‖deriv γ 0 u - deriv γ 0 v‖ ^ 2 +
      ⟪γ 0 u - γ 0 v, deriv (deriv γ) 0 u - deriv (deriv γ) 0 v⟫_ℝ = 0 := by
  obtain ⟨hd, hdd⟩ := curve_facts hγ
  have hdt : ∀ᶠ t in 𝓝 0, HasDerivAt (fun t => γ t u - γ t v) (deriv γ t u - deriv γ t v) t :=
    hd.mono fun t ht => HasDerivAt.sub (hasDerivAt_pi.1 ht u) (hasDerivAt_pi.1 ht v)
  -- the first derivative vanishes near `0`
  have hk : (fun t => ⟪γ t u - γ t v, deriv γ t u - deriv γ t v⟫_ℝ) =ᶠ[𝓝 0] fun _ => 0 := by
    filter_upwards [hdt, h1.eventually_nhds] with t ht ht1
    have hD : HasDerivAt (fun t => ‖γ t u - γ t v‖ ^ 2)
        (2 * ⟪γ t u - γ t v, deriv γ t u - deriv γ t v⟫_ℝ) t := HasDerivAt.norm_sq ht
    have hD1 : HasDerivAt (fun t => ‖γ t u - γ t v‖ ^ 2) 0 t :=
      HasDerivAt.congr_of_eventuallyEq (hasDerivAt_const t (1 : ℝ)) (ht1.mono fun s hs => by
        simp only [hs, one_pow])
    have := HasDerivAt.unique hD hD1
    show ⟪γ t u - γ t v, deriv γ t u - deriv γ t v⟫_ℝ = 0
    linarith
  have hK : HasDerivAt (fun t => ⟪γ t u - γ t v, deriv γ t u - deriv γ t v⟫_ℝ)
      (⟪γ 0 u - γ 0 v, deriv (deriv γ) 0 u - deriv (deriv γ) 0 v⟫_ℝ +
        ⟪deriv γ 0 u - deriv γ 0 v, deriv γ 0 u - deriv γ 0 v⟫_ℝ) 0 :=
    HasDerivAt.inner ℝ hdt.self_of_nhds
      (HasDerivAt.sub (hasDerivAt_pi.1 hdd u) (hasDerivAt_pi.1 hdd v))
  have hK0 : HasDerivAt (fun t => ⟪γ t u - γ t v, deriv γ t u - deriv γ t v⟫_ℝ) 0 0 :=
    HasDerivAt.congr_of_eventuallyEq (hasDerivAt_const (0 : ℝ) (0 : ℝ)) hk
  have := HasDerivAt.unique hK hK0
  rw [real_inner_self_eq_norm_sq] at this
  linarith

omit [DecidableEq V] [DecidableRel G.Adj] in
lemma rigidityMap_second_deriv {γ : ℝ → V → ℂ} (hγ : ContDiffAt ℝ 2 γ 0) (hγ0 : γ 0 = p₀)
    (hγM : ∀ᶠ t in 𝓝 0, γ t ∈ unitSet G) (e : G.edgeSet) :
    rigidityMap G p₀ (deriv (deriv γ) 0) e = -edgeSqNorm G (deriv γ 0) e := by
  obtain ⟨e, he⟩ := e
  induction e using Sym2.ind with
  | _ u v =>
    have := inner_second_deriv hγ (hγM.mono fun t ht => ht u v he)
    rw [hγ0] at this
    show ⟪p₀ u - p₀ v, deriv (deriv γ) 0 u - deriv (deriv γ) 0 v⟫_ℝ =
      -‖deriv γ 0 u - deriv γ 0 v‖ ^ 2
    linarith

/-- **Lemma 6.6** (second-order functional). If `ℓ = ∑ μ_e (p₀ u - p₀ v) · (q u - q v)` and `γ` is
a `C²` curve in `M_G` through `p₀`, then `(ℓ ∘ γ)''(0) = -∑ μ_e |γ'(0)_u - γ'(0)_v|²`. -/
theorem second_derivative_of_multipliers {μ : G.edgeSet → ℝ} {ℓ : (V → ℂ) →ₗ[ℝ] ℝ}
    (hℓ : ∀ q, ℓ q = ∑ e, μ e * rigidityMap G p₀ q e) {γ : ℝ → V → ℂ}
    (hγ : ContDiffAt ℝ 2 γ 0) (hγ0 : γ 0 = p₀) (hγM : ∀ᶠ t in 𝓝 0, γ t ∈ unitSet G) :
    deriv (deriv (fun t => ℓ (γ t))) 0 = -∑ e, μ e * edgeSqNorm G (deriv γ 0) e := by
  obtain ⟨hd, hdd⟩ := curve_facts hγ
  set ℓc : (V → ℂ) →L[ℝ] ℝ := LinearMap.toContinuousLinearMap ℓ
  have h1 : deriv (fun t => ℓ (γ t)) =ᶠ[𝓝 0] fun t => ℓ (deriv γ t) := by
    filter_upwards [hd] with t ht
    have : HasDerivAt (fun t => ℓ (γ t)) (ℓ (deriv γ t)) t := ℓc.hasFDerivAt.comp_hasDerivAt t ht
    exact HasDerivAt.deriv this
  rw [h1.deriv_eq]
  have h2 : HasDerivAt (fun t => ℓ (deriv γ t)) (ℓ (deriv (deriv γ) 0)) 0 :=
    ℓc.hasFDerivAt.comp_hasDerivAt 0 hdd
  rw [HasDerivAt.deriv h2, hℓ, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun e _ => ?_
  rw [rigidityMap_second_deriv hγ hγ0 hγM e, mul_neg]

/-- **Lemma 2.5** (second-order test). Let `|p₀ x - p₀ y| = 1` and let the first-order form of the
pair be `∑ μ_e` times the edge forms. If `H(q) = |q x - q y|² - ∑ μ_e |q u - q v|²` is non-zero
for some flex `q`, the pair is separated. -/
theorem separated_of_second_order (hp : p₀ ∈ unitSet G) (hreg : IsRegular G p₀) {x y : V}
    (hd : ‖p₀ x - p₀ y‖ = 1) {μ : G.edgeSet → ℝ}
    (hμ : ∀ q, ⟪p₀ x - p₀ y, q x - q y⟫_ℝ = ∑ e, μ e * rigidityMap G p₀ q e)
    {q : V → ℂ} (hq : q ∈ flexSpace G p₀)
    (hH : ‖q x - q y‖ ^ 2 - ∑ e, μ e * edgeSqNorm G q e ≠ 0) : Separated G p₀ x y := by
  refine ⟨not_eventually_norm_eq hp (by rw [hd]; exact one_ne_zero), fun hev => ?_⟩
  obtain ⟨γ, hγa, hγ0, hγd, hγM⟩ := exists_analytic_curve hp hreg hq
  have hγ2 : ContDiffAt ℝ 2 γ 0 := hγa.contDiffAt
  have h1 := inner_second_deriv hγ2 ((tendsto_curve hγa.continuousAt hγ0 hγM).eventually hev)
  have h2 : ⟪γ 0 x - γ 0 y, deriv (deriv γ) 0 x - deriv (deriv γ) 0 y⟫_ℝ =
      -∑ e, μ e * edgeSqNorm G q e := by
    rw [hγ0, hμ, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun e _ => ?_
    rw [rigidityMap_second_deriv hγ2 hγ0 hγM e, HasDerivAt.deriv hγd, mul_neg]
  rw [h2, HasDerivAt.deriv hγd] at h1
  exact hH (by linarith)

/-- Second-order test for coincident pairs: if `p₀ x = p₀ y` and a linear form `ℓ` of `q x - q y`,
written through multipliers, has non-zero second derivative along a flex, the pair is separated.
(Used for the coincident pairs of Proposition 6.7.) -/
theorem separated_of_second_order_coincident (hp : p₀ ∈ unitSet G) (hreg : IsRegular G p₀)
    {x y : V} (hd : p₀ x = p₀ y) (w : ℂ) {μ : G.edgeSet → ℝ}
    (hμ : ∀ q, ⟪w, q x - q y⟫_ℝ = ∑ e, μ e * rigidityMap G p₀ q e)
    {q : V → ℂ} (hq : q ∈ flexSpace G p₀) (hH : ∑ e, μ e * edgeSqNorm G q e ≠ 0) :
    Separated G p₀ x y := by
  refine ⟨fun hev => ?_, not_eventually_norm_eq hp (by rw [hd, sub_self, norm_zero]; norm_num)⟩
  obtain ⟨γ, hγa, hγ0, hγd, hγM⟩ := exists_analytic_curve hp hreg hq
  have hγ2 : ContDiffAt ℝ 2 γ 0 := hγa.contDiffAt
  let ℓ : (V → ℂ) →ₗ[ℝ] ℝ :=
    { toFun := fun r => ⟪w, r x - r y⟫_ℝ
      map_add' := fun r r' => by
        simp only [Pi.add_apply]
        rw [add_sub_add_comm, inner_add_right]
      map_smul' := fun c r => by
        simp only [Pi.smul_apply, RingHom.id_apply, smul_eq_mul]
        rw [← smul_sub, real_inner_smul_right] }
  have h2 := second_derivative_of_multipliers (ℓ := ℓ) hμ hγ2 hγ0 hγM
  have hz : (fun t => ℓ (γ t)) =ᶠ[𝓝 0] fun _ => (0 : ℝ) :=
    ((tendsto_curve hγa.continuousAt hγ0 hγM).eventually hev).mono fun t ht => by
      show ⟪w, γ t x - γ t y⟫_ℝ = 0
      rw [norm_eq_zero.1 ht, inner_zero_right]
  have h3 : deriv (deriv (fun t => ℓ (γ t))) 0 = 0 := by
    rw [hz.deriv.deriv_eq]
    simp
  rw [h3, HasDerivAt.deriv hγd] at h2
  exact hH (by linarith)

end FaithfulUnitDistance
