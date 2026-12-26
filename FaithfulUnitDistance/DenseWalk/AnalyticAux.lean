module

public import FaithfulUnitDistance.DenseWalk.Setting

@[expose] public section

/-!
# Zero sets in a chart, and germs along curves (helpers for Section 7)

These are the analytic facts used in the proofs of Lemma 7.7 and Theorem 7.1 (the paragraph after Lemma 2.2, and
the end of Section 7.4). They are stated in `DenseWalk.Analytic`; the proofs are here so that
`DenseWalk.SitesAnchors` (Lemma 7.7), which comes before `DenseWalk.Analytic` in the import chain,
can use them.

* `chart_not_eventually_mul_eq_zero`: at a regular point of `M_G`, the product of two analytic
  functions neither of which vanishes near `p₀` on `M_G` does not vanish near `p₀` on `M_G`.
* `curve_not_eventually_eq`: a function whose composition with a `C²` curve in `M_G` through `p₀`
  has a non-zero first or second derivative at `0` is not constant near `p₀` on `M_G`.
* `two_unit_circles`: two points at distance one from two distinct centres coincide or are symmetric in
  the midpoint of the centres.
* `separated_swap`, analyticity of `p ↦ |p x - p y|²` and of `p ↦ ⟪w, Σ ± p v⟫`.

## Lean route

The paper fixes a connected chart `B` of `M_G` at `p₀` and argues with zero sets of analytic
functions on `B`. Here the chart is the map `Ψ` of `exists_chart` on a ball of the flex space at
`p₀`, on which `Ψ` is analytic. The functions `f ∘ Ψ` and `g ∘ Ψ` are analytic on the ball and not
identically zero on it (every point of `M_G` near `p₀` is in the image of the ball), and
`exists_forall_ne_zero` (the identity theorem on the ball) gives a common non-zero point in every
small ball around `0`, which contradicts the vanishing of `(f g) ∘ Ψ` near `0`. No differentiability
of `f` is needed in `curve_not_eventually_eq`: if `f` is constant near `p₀` on `M_G`, then `f ∘ γ` is
constant near `0`, so both derivatives vanish.
-/

namespace FaithfulUnitDistance

open Filter Topology
open scoped InnerProductSpace

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]

/-- At a regular point of `M_G`, the germs of analytic functions on `M_G` have no zero divisors
(the paragraph after Lemma 2.2). -/
theorem chart_not_eventually_mul_eq_zero {p₀ : V → ℂ} (hp : p₀ ∈ unitSet G)
    (hreg : IsRegular G p₀) {f g : (V → ℂ) → ℝ} (hf : AnalyticOnNhd ℝ f Set.univ)
    (hg : AnalyticOnNhd ℝ g Set.univ) (hf0 : ¬ ∀ᶠ p in 𝓝[unitSet G] p₀, f p = 0)
    (hg0 : ¬ ∀ᶠ p in 𝓝[unitSet G] p₀, g p = 0) :
    ¬ ∀ᶠ p in 𝓝[unitSet G] p₀, f p * g p = 0 := by
  classical
  intro hfg
  obtain ⟨Ψ, hΨa, hΨ0, -, hΨM, hΨS⟩ := exists_chart hp hreg
  have hc0 : Tendsto Ψ (𝓝 0) (𝓝 p₀) := by
    have := hΨa.continuousAt.tendsto
    rwa [hΨ0] at this
  have hc : Tendsto Ψ (𝓝 0) (𝓝[unitSet G] p₀) := tendsto_nhdsWithin_iff.2 ⟨hc0, hΨM⟩
  obtain ⟨r, hr, hball⟩ := Metric.eventually_nhds_iff_ball.1 hΨa.eventually_analyticAt
  set B := Metric.ball (0 : flexSpace G p₀) r with hBdef
  set F : Bool → flexSpace G p₀ → ℝ := fun b w => if b then f (Ψ w) else g (Ψ w) with hFdef
  have hFa : ∀ b ∈ (Finset.univ : Finset Bool), AnalyticOnNhd ℝ (F b) B := by
    intro b _ w hw
    cases b
    · exact (hg _ trivial).comp (hball w hw)
    · exact (hf _ trivial).comp (hball w hw)
  have hFne : ∀ b ∈ (Finset.univ : Finset Bool), ∃ w ∈ B, F b w ≠ 0 := by
    intro b _
    by_contra! H
    have hev : ∀ᶠ p in 𝓝[unitSet G] p₀, (if b then f p else g p) = 0 :=
      (hΨS B (Metric.ball_mem_nhds 0 hr)).mono fun p ⟨w, hwB, hwp⟩ => by
        rw [← hwp]; exact H w hwB
    cases b
    · exact hg0 (by simpa using hev)
    · exact hf0 (by simpa using hev)
  obtain ⟨r', hr', hball'⟩ := Metric.eventually_nhds_iff_ball.1 (hc.eventually hfg)
  obtain ⟨w, hwB', hw⟩ := exists_forall_ne_zero (convex_ball (0 : flexSpace G p₀) r).isPreconnected
    Finset.univ F hFa hFne (W := Metric.ball 0 (min r r')) Metric.isOpen_ball
    (Metric.ball_subset_ball (min_le_left _ _)) ⟨0, Metric.mem_ball_self (lt_min hr hr')⟩
  have h1 : f (Ψ w) ≠ 0 := by simpa [hFdef] using hw true (Finset.mem_univ _)
  have h2 : g (Ψ w) ≠ 0 := by simpa [hFdef] using hw false (Finset.mem_univ _)
  exact mul_ne_zero h1 h2 (hball' w (Metric.ball_subset_ball (min_le_right _ _) hwB'))

omit [DecidableEq V] [DecidableRel G.Adj] in
/-- A function on `M_G` is not constant near `p₀` if its composition with some `C²` curve in `M_G`
through `p₀` has a non-zero first or second derivative at `0`. -/
theorem curve_not_eventually_eq {p₀ : V → ℂ} {f : (V → ℂ) → ℝ} {γ : ℝ → V → ℂ}
    (hγ : ContDiffAt ℝ 2 γ 0) (hγ0 : γ 0 = p₀) (hγM : ∀ᶠ t in 𝓝 0, γ t ∈ unitSet G)
    (hd : deriv (fun t => f (γ t)) 0 ≠ 0 ∨ deriv (deriv (fun t => f (γ t))) 0 ≠ 0) :
    ¬ ∀ᶠ p in 𝓝[unitSet G] p₀, f p = f p₀ := by
  intro hev
  have hc : Tendsto γ (𝓝 0) (𝓝[unitSet G] p₀) := tendsto_curve hγ.continuousAt hγ0 hγM
  have h1 : ∀ᶠ t in 𝓝 (0 : ℝ), f (γ t) = f p₀ := hc.eventually hev
  have h2 : ∀ᶠ t in 𝓝 (0 : ℝ), deriv (fun t => f (γ t)) t = 0 := by
    filter_upwards [h1.eventually_nhds] with t ht
    have : (fun t => f (γ t)) =ᶠ[𝓝 t] fun _ => f p₀ := ht
    rw [this.deriv_eq, deriv_const]
  rcases hd with hd | hd
  · exact hd h2.self_of_nhds
  · have : deriv (fun t => f (γ t)) =ᶠ[𝓝 0] fun _ => (0 : ℝ) := h2
    exact hd (by rw [this.deriv_eq, deriv_const])

omit [Fintype V] [DecidableEq V] [DecidableRel G.Adj] in
/-- Separation is symmetric. -/
theorem separated_swap {p₀ : V → ℂ} {x y : V} (h : Separated G p₀ x y) : Separated G p₀ y x := by
  refine ⟨fun hev => h.1 (hev.mono fun p hp => ?_), fun hev => h.2 (hev.mono fun p hp => ?_)⟩
  · rwa [norm_sub_rev]
  · rwa [norm_sub_rev]

omit [Fintype V] [DecidableEq V] [DecidableRel G.Adj] in
theorem separated_swap_iff {p₀ : V → ℂ} {x y : V} : Separated G p₀ x y ↔ Separated G p₀ y x :=
  ⟨separated_swap, separated_swap⟩

omit [DecidableEq V] in
/-- `p ↦ |p x - p y|²` is analytic. -/
theorem analyticOnNhd_normSq_sub (x y : V) :
    AnalyticOnNhd ℝ (fun p : V → ℂ => ‖p x - p y‖ ^ 2) Set.univ :=
  fun p _ => analyticAt_norm_sq_comp (analyticAt_apply_sub x y p)

omit [DecidableEq V] in
/-- The continuous linear form `p ↦ ⟪w, p a + p b - p c - p d⟫`. -/
noncomputable def innerFourCLM (w : ℂ) (a b c d : V) : (V → ℂ) →L[ℝ] ℝ :=
  (innerSL ℝ w).comp (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : V => ℂ) a +
      ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : V => ℂ) b -
      ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : V => ℂ) c -
      ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : V => ℂ) d)

omit [Fintype V] [DecidableEq V] in
theorem innerFourCLM_apply (w : ℂ) (a b c d : V) (p : V → ℂ) :
    innerFourCLM w a b c d p = ⟪w, p a + p b - p c - p d⟫_ℝ := by
  simp [innerFourCLM, innerSL_apply_apply]
  ring

omit [DecidableEq V] in
/-- `p ↦ ⟪w, p a + p b - p c - p d⟫` is analytic. -/
theorem analyticOnNhd_inner_four (w : ℂ) (a b c d : V) :
    AnalyticOnNhd ℝ (fun p : V → ℂ => ⟪w, p a + p b - p c - p d⟫_ℝ) Set.univ := by
  intro p _
  have : (fun p : V → ℂ => ⟪w, p a + p b - p c - p d⟫_ℝ) = innerFourCLM w a b c d := by
    funext p
    rw [innerFourCLM_apply]
  rw [this]
  exact (innerFourCLM w a b c d).analyticAt p

omit [DecidableEq V] in
/-- The derivative of `t ↦ ⟪w, γ t a + γ t b - γ t c - γ t d⟫`. -/
theorem hasDerivAt_inner_four (w : ℂ) (a b c d : V) {γ : ℝ → V → ℂ} {q : V → ℂ} {t : ℝ}
    (h : HasDerivAt γ q t) :
    HasDerivAt (fun t => ⟪w, γ t a + γ t b - γ t c - γ t d⟫_ℝ) ⟪w, q a + q b - q c - q d⟫_ℝ t := by
  have := (innerFourCLM w a b c d).hasFDerivAt.comp_hasDerivAt t h
  simp only [Function.comp_def, innerFourCLM_apply] at this
  exact this

/-- `⟪J z, z⟫ = 0`. -/
theorem innerI_self_eq_zero (z : ℂ) : ⟪Complex.I * z, z⟫_ℝ = 0 := by
  rw [Complex.inner]
  simp only [map_mul, Complex.conj_I, Complex.mul_re, Complex.mul_im, Complex.conj_re,
    Complex.conj_im, Complex.I_re, Complex.I_im, Complex.neg_re, Complex.neg_im]
  ring

/-- `⟪J z, J z⟫ = |z|²`. -/
theorem innerI_innerI_eq_sq (z : ℂ) : ⟪Complex.I * z, Complex.I * z⟫_ℝ = ‖z‖ ^ 2 := by
  rw [real_inner_self_eq_norm_sq, norm_mul, Complex.norm_I, one_mul]

/-- Two unit circles, in coordinates. -/
theorem two_unit_circles_real {x₁ y₁ x₂ y₂ p₁ q₁ p₂ q₂ : ℝ} (hc : p₁ ≠ p₂ ∨ q₁ ≠ q₂)
    (e₁₁ : (x₁ - p₁) ^ 2 + (y₁ - q₁) ^ 2 = 1) (e₁₂ : (x₁ - p₂) ^ 2 + (y₁ - q₂) ^ 2 = 1)
    (e₂₁ : (x₂ - p₁) ^ 2 + (y₂ - q₁) ^ 2 = 1) (e₂₂ : (x₂ - p₂) ^ 2 + (y₂ - q₂) ^ 2 = 1) :
    (x₁ - x₂ = 0 ∧ y₁ - y₂ = 0) ∨ (x₁ + x₂ - p₁ - p₂ = 0 ∧ y₁ + y₂ - q₁ - q₂ = 0) := by
  have hAe : (x₁ - x₂) * (p₂ - p₁) + (y₁ - y₂) * (q₂ - q₁) = 0 := by
    linear_combination ((e₁₁ - e₁₂) - (e₂₁ - e₂₂)) / 2
  have hBe : (x₁ + x₂ - p₁ - p₂) * (p₂ - p₁) + (y₁ + y₂ - q₁ - q₂) * (q₂ - q₁) = 0 := by
    linear_combination ((e₁₁ - e₁₂) + (e₂₁ - e₂₂)) / 2
  have hAB : (x₁ - x₂) * (x₁ + x₂ - p₁ - p₂) + (y₁ - y₂) * (y₁ + y₂ - q₁ - q₂) = 0 := by
    linear_combination ((e₁₁ + e₁₂) - (e₂₁ + e₂₂)) / 2
  have hC1 : ((x₁ - x₂) * (y₁ + y₂ - q₁ - q₂) - (y₁ - y₂) * (x₁ + x₂ - p₁ - p₂)) * (p₂ - p₁) = 0 := by
    linear_combination (y₁ + y₂ - q₁ - q₂) * hAe - (y₁ - y₂) * hBe
  have hC2 : ((x₁ - x₂) * (y₁ + y₂ - q₁ - q₂) - (y₁ - y₂) * (x₁ + x₂ - p₁ - p₂)) * (q₂ - q₁) = 0 := by
    linear_combination -(x₁ + x₂ - p₁ - p₂) * hAe + (x₁ - x₂) * hBe
  have hC : (x₁ - x₂) * (y₁ + y₂ - q₁ - q₂) - (y₁ - y₂) * (x₁ + x₂ - p₁ - p₂) = 0 := by
    rcases hc with hc | hc
    · exact (mul_eq_zero.1 hC1).resolve_right (sub_ne_zero.2 (Ne.symm hc))
    · exact (mul_eq_zero.1 hC2).resolve_right (sub_ne_zero.2 (Ne.symm hc))
  have hL : ((x₁ - x₂) ^ 2 + (y₁ - y₂) ^ 2) *
      ((x₁ + x₂ - p₁ - p₂) ^ 2 + (y₁ + y₂ - q₁ - q₂) ^ 2) = 0 := by
    linear_combination
      ((x₁ - x₂) * (x₁ + x₂ - p₁ - p₂) + (y₁ - y₂) * (y₁ + y₂ - q₁ - q₂)) * hAB +
      ((x₁ - x₂) * (y₁ + y₂ - q₁ - q₂) - (y₁ - y₂) * (x₁ + x₂ - p₁ - p₂)) * hC
  rcases mul_eq_zero.1 hL with h | h
  · left
    obtain ⟨h1, h2⟩ := (add_eq_zero_iff_of_nonneg (sq_nonneg _) (sq_nonneg _)).1 h
    exact ⟨pow_eq_zero_iff two_ne_zero |>.1 h1, pow_eq_zero_iff two_ne_zero |>.1 h2⟩
  · right
    obtain ⟨h1, h2⟩ := (add_eq_zero_iff_of_nonneg (sq_nonneg _) (sq_nonneg _)).1 h
    exact ⟨pow_eq_zero_iff two_ne_zero |>.1 h1, pow_eq_zero_iff two_ne_zero |>.1 h2⟩

/-- **Two unit circles** (Section 7.4, proof of Theorem 7.1): if `z₁` and `z₂` are both at distance one from two
distinct centres `c₁ ≠ c₂`, then `z₁ = z₂` or `z₁ + z₂ = c₁ + c₂` (the two intersection points of
the circles are interchanged by the point reflection in the midpoint of the centres). -/
theorem two_unit_circles {c₁ c₂ z₁ z₂ : ℂ} (hc : c₁ ≠ c₂) (h₁₁ : ‖z₁ - c₁‖ = 1)
    (h₁₂ : ‖z₁ - c₂‖ = 1) (h₂₁ : ‖z₂ - c₁‖ = 1) (h₂₂ : ‖z₂ - c₂‖ = 1) :
    z₁ = z₂ ∨ z₁ + z₂ = c₁ + c₂ := by
  have hsq : ∀ z c : ℂ, ‖z - c‖ = 1 → (z.re - c.re) ^ 2 + (z.im - c.im) ^ 2 = 1 := by
    intro z c h
    have h2 : ‖z - c‖ ^ 2 = 1 := by rw [h, one_pow]
    rw [Complex.sq_norm, Complex.normSq_apply] at h2
    simp only [Complex.sub_re, Complex.sub_im] at h2
    linear_combination h2
  have hc' : c₁.re ≠ c₂.re ∨ c₁.im ≠ c₂.im := by
    by_contra! H
    exact hc (Complex.ext H.1 H.2)
  rcases two_unit_circles_real hc' (hsq _ _ h₁₁) (hsq _ _ h₁₂) (hsq _ _ h₂₁) (hsq _ _ h₂₂) with
    ⟨h1, h2⟩ | ⟨h1, h2⟩
  · left
    exact Complex.ext (sub_eq_zero.1 h1) (sub_eq_zero.1 h2)
  · right
    apply Complex.ext
    · simp only [Complex.add_re]; linear_combination h1
    · simp only [Complex.add_im]; linear_combination h2

end FaithfulUnitDistance
