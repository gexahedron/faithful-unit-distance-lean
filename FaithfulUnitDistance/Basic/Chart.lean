module

public import FaithfulUnitDistance.Basic.Flex
public import Mathlib.Analysis.Calculus.Deriv.Comp
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.LinearAlgebra.Dimension.Finrank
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
* Lemma 6.4 (`second_derivative_of_multipliers`).
-/

namespace FaithfulUnitDistance

open SimpleGraph Filter Topology
open scoped InnerProductSpace

variable {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

/-- `|q u - q v|²` on the edge `e = uv`. -/
noncomputable def edgeSqNorm (q : V → ℂ) (e : G.edgeSet) : ℝ :=
  Sym2.lift ⟨fun u v => ‖q u - q v‖ ^ 2, fun u v => by simp only [norm_sub_rev]⟩ e.1

variable {G} {p₀ : V → ℂ}

/-- **Lemma 2.2** (dimension). -/
theorem finrank_flexSpace (hreg : IsRegular G p₀) :
    Module.finrank ℝ (flexSpace G p₀) = 2 * Fintype.card V - Fintype.card G.edgeSet := by
  sorry

/-- **Lemma 2.2** (regularity is open). -/
theorem eventually_isRegular (hreg : IsRegular G p₀) : ∀ᶠ p in 𝓝 p₀, IsRegular G p := by
  sorry

/-- **Lemma 2.2** (curves). Every infinitesimal flex at a regular point of `M_G` is the velocity of
an analytic curve in `M_G`. -/
theorem exists_analytic_curve (hp : p₀ ∈ unitSet G) (hreg : IsRegular G p₀) {q : V → ℂ}
    (hq : q ∈ flexSpace G p₀) :
    ∃ γ : ℝ → V → ℂ, AnalyticAt ℝ γ 0 ∧ γ 0 = p₀ ∧ HasDerivAt γ q 0 ∧
      ∀ᶠ t in 𝓝 0, γ t ∈ unitSet G := by
  sorry

/-- **Lemma 2.3** (principle). -/
theorem principle (hp : p₀ ∈ unitSet G) (hreg : IsRegular G p₀)
    (hsep : ∀ x y, x ≠ y → ¬ G.Adj x y → Separated G p₀ x y) :
    ∀ U ∈ 𝓝 p₀, ∃ p ∈ U, p ∈ unitSet G ∧ IsFaithfulC G p ∧ IsRegular G p := by
  sorry

/-- A pair whose distance in `p₀` is neither `0` nor `1` is separated. -/
theorem separated_of_dist (hp : p₀ ∈ unitSet G) {x y : V} (h0 : ‖p₀ x - p₀ y‖ ≠ 0)
    (h1 : ‖p₀ x - p₀ y‖ ≠ 1) : Separated G p₀ x y := by
  sorry

/-- Separation from curves: it suffices to exhibit curves in `M_G` through `p₀` along which the
distance is not eventually `0`, respectively not eventually `1`. -/
theorem separated_of_curves (hp : p₀ ∈ unitSet G) {x y : V}
    (h0 : ∃ γ : ℝ → V → ℂ, ContinuousAt γ 0 ∧ γ 0 = p₀ ∧ (∀ᶠ t in 𝓝 0, γ t ∈ unitSet G) ∧
      ∃ᶠ t in 𝓝 0, ‖γ t x - γ t y‖ ≠ 0)
    (h1 : ∃ γ : ℝ → V → ℂ, ContinuousAt γ 0 ∧ γ 0 = p₀ ∧ (∀ᶠ t in 𝓝 0, γ t ∈ unitSet G) ∧
      ∃ᶠ t in 𝓝 0, ‖γ t x - γ t y‖ ≠ 1) :
    Separated G p₀ x y := by
  sorry

/-- **Lemma 2.4 (a)** (first-order test, unit pairs). -/
theorem separated_of_first_order_unit (hp : p₀ ∈ unitSet G) (hreg : IsRegular G p₀) {x y : V}
    (hd : ‖p₀ x - p₀ y‖ = 1) {q : V → ℂ} (hq : q ∈ flexSpace G p₀)
    (h : ⟪p₀ x - p₀ y, q x - q y⟫_ℝ ≠ 0) : Separated G p₀ x y := by
  sorry

/-- **Lemma 2.4 (b)** (first-order test, coincident pairs). -/
theorem separated_of_first_order_coincident (hp : p₀ ∈ unitSet G) (hreg : IsRegular G p₀)
    {x y : V} (hd : p₀ x = p₀ y) {q : V → ℂ} (hq : q ∈ flexSpace G p₀) (h : q x ≠ q y) :
    Separated G p₀ x y := by
  sorry

/-- **Lemma 2.5** (multipliers): a linear form that vanishes on the flexes at a regular point is a
unique combination of the edge forms. -/
theorem exists_multipliers (hreg : IsRegular G p₀) {ℓ : (V → ℂ) →ₗ[ℝ] ℝ}
    (hℓ : ∀ q ∈ flexSpace G p₀, ℓ q = 0) :
    ∃! μ : G.edgeSet → ℝ, ∀ q, ℓ q = ∑ e, μ e * rigidityMap G p₀ q e := by
  sorry

/-- **Lemma 6.4** (second-order functional). If `ℓ = ∑ μ_e (p₀ u - p₀ v) · (q u - q v)` and `γ` is
a `C²` curve in `M_G` through `p₀`, then `(ℓ ∘ γ)''(0) = -∑ μ_e |γ'(0)_u - γ'(0)_v|²`. -/
theorem second_derivative_of_multipliers {μ : G.edgeSet → ℝ} {ℓ : (V → ℂ) →ₗ[ℝ] ℝ}
    (hℓ : ∀ q, ℓ q = ∑ e, μ e * rigidityMap G p₀ q e) {γ : ℝ → V → ℂ}
    (hγ : ContDiffAt ℝ 2 γ 0) (hγ0 : γ 0 = p₀) (hγM : ∀ᶠ t in 𝓝 0, γ t ∈ unitSet G) :
    deriv (deriv (fun t => ℓ (γ t))) 0 = -∑ e, μ e * edgeSqNorm G (deriv γ 0) e := by
  sorry

/-- **Lemma 2.5** (second-order test). Let `|p₀ x - p₀ y| = 1` and let the first-order form of the
pair be `∑ μ_e` times the edge forms. If `H(q) = |q x - q y|² - ∑ μ_e |q u - q v|²` is non-zero
for some flex `q`, the pair is separated. -/
theorem separated_of_second_order (hp : p₀ ∈ unitSet G) (hreg : IsRegular G p₀) {x y : V}
    (hd : ‖p₀ x - p₀ y‖ = 1) {μ : G.edgeSet → ℝ}
    (hμ : ∀ q, ⟪p₀ x - p₀ y, q x - q y⟫_ℝ = ∑ e, μ e * rigidityMap G p₀ q e)
    {q : V → ℂ} (hq : q ∈ flexSpace G p₀)
    (hH : ‖q x - q y‖ ^ 2 - ∑ e, μ e * edgeSqNorm G q e ≠ 0) : Separated G p₀ x y := by
  sorry

/-- Second-order test for coincident pairs: if `p₀ x = p₀ y` and a linear form `ℓ` of `q x - q y`,
written through multipliers, has non-zero second derivative along a flex, the pair is separated.
(Used for the coincident pairs of Proposition 6.6.) -/
theorem separated_of_second_order_coincident (hp : p₀ ∈ unitSet G) (hreg : IsRegular G p₀)
    {x y : V} (hd : p₀ x = p₀ y) (w : ℂ) {μ : G.edgeSet → ℝ}
    (hμ : ∀ q, ⟪w, q x - q y⟫_ℝ = ∑ e, μ e * rigidityMap G p₀ q e)
    {q : V → ℂ} (hq : q ∈ flexSpace G p₀) (hH : ∑ e, μ e * edgeSqNorm G q e ≠ 0) :
    Separated G p₀ x y := by
  sorry

end FaithfulUnitDistance
