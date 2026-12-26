module

public import FaithfulUnitDistance.DenseWalk.Pairs

@[expose] public section

/-!
# The second-order form (Section 6.3: Lemma 6.6, Proposition 6.7)

`PhiGen κ τ α β i j x q` is the right-hand side of (30) with general `κ, τ` and weights
`weight κ τ`; `Phi i j α β` is (30) for a pair (with its own `κ`, `τ`), and the same expression with
`κ = 0`, `τ = 1`, `α = β = 0` is the form of Lemma 7.3 (`PhiOpp` in `DenseWalk.Opposite`).
-/

namespace FaithfulUnitDistance

namespace DenseSetting

open SimpleGraph Finset Complex Filter Topology
open scoped InnerProductSpace ComplexConjugate

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
  {ι : Type*} [Fintype ι] (S : DenseSetting G ι)

/-- **Lemma 6.6** (second-order functional). This is `second_derivative_of_multipliers` of
`FaithfulUnitDistance.Basic.Chart`. -/
theorem second_order_functional {p₀ : V → ℂ} {μ : G.edgeSet → ℝ} {ℓ : (V → ℂ) →ₗ[ℝ] ℝ}
    (hℓ : ∀ q, ℓ q = ∑ e, μ e * rigidityMap G p₀ q e) {γ : ℝ → V → ℂ}
    (hγ : ContDiffAt ℝ 2 γ 0) (hγ0 : γ 0 = p₀) (hγM : ∀ᶠ t in 𝓝 0, γ t ∈ unitSet G) :
    deriv (deriv (fun t => ℓ (γ t))) 0 = -∑ e, μ e * edgeSqNorm G (deriv γ 0) e :=
  second_derivative_of_multipliers hℓ hγ hγ0 hγM

/-- The expression (30) with general `κ`, `τ`, the weights `weight κ τ` and coefficients
`α`, `β`. -/
noncomputable def PhiGen (κ τ α β : ℝ) (i j : ℕ) (x : ι → ℝ) (q : V → ℂ) : ℝ :=
  (∑ l ∈ Icc i j, S.weight κ τ i j l *
      (S.X x q l ^ 2 / 3 + 2 * S.Y x q l * S.T x q l - S.T x q l ^ 2)) +
    8 / 3 * (τ * ∑ l ∈ Ico i j, S.σ l * S.X x q l * S.X x q (l + 1) -
      κ * S.X x q i * S.X x q j) +
    α * (S.T x q 0 - S.T0' x q) * (S.T x q 0 + S.T0' x q - 2 * S.Y x q 0) +
    β * (S.T x q S.m - S.Tm' x q) * (S.T x q S.m + S.Tm' x q - 2 * S.Y x q S.m)

/-- **(30)** The second-order form `Φ_ij` of a degenerate pair with load `αρ₀ + βρₘ`. -/
noncomputable def Phi (i j : ℕ) (α β : ℝ) (x : ι → ℝ) (q : V → ℂ) : ℝ :=
  S.PhiGen (S.κ i j) (S.τ i j) α β i j x q

open Classical in
/-- The first-order form of the pair: `(u_i - u_j) · (q_{s_i} - q_{s_j})` for a unit pair and
`-(√3/2) J u_i · (q_{s_i} - q_{s_j})` for a coincident pair (the right-hand side of (29)). -/
noncomputable def pairForm (x : ι → ℝ) (i j : ℕ) (q : V → ℂ) : ℝ :=
  if S.IsCoincident i j then
    -(Real.sqrt 3 / 2) * ⟪Complex.I * S.u x i, q (S.s i) - q (S.s j)⟫_ℝ
  else ⟪S.u x i - S.u x j, q (S.s i) - q (S.s j)⟫_ℝ

/-- **(33)** For a flex, the square of the velocity difference along a path edge. -/
theorem edge_square (x : ι → ℝ) {q : V → ℂ} (hq : q ∈ flexSpace G (S.p0 x)) {l : ℕ}
    (hl : l < S.m) :
    ‖q (S.s l) - q (S.s (l + 1))‖ ^ 2 =
      (S.Y x q l ^ 2 + S.Y x q (l + 1) ^ 2) / 2 + (S.X x q l ^ 2 + S.X x q (l + 1) ^ 2) / 6 -
        8 / 3 * S.X x q l * S.X x q (l + 1) +
        Real.sqrt 3 * S.σ l * (S.X x q l * S.Y x q l - S.X x q (l + 1) * S.Y x q (l + 1)) := by
  sorry

/-- **(34)** For a degenerate unit pair and a flex, the square of the velocity difference along
the chord `s_i s_j`. -/
theorem chord_square {i j : ℕ} {α β : ℝ} (h : S.DegenPair i j α β) (hu : S.IsUnitPair i j)
    (x : ι → ℝ) {q : V → ℂ} (hq : q ∈ flexSpace G (S.p0 x)) :
    ‖q (S.s i) - q (S.s j)‖ ^ 2 =
      (S.Y x q i ^ 2 + S.Y x q j ^ 2) / 2 + (S.X x q i ^ 2 + S.X x q j ^ 2) / 6 -
        8 / 3 * S.X x q i * S.X x q j +
        Real.sqrt 3 * S.τ i j * (S.X x q i * S.Y x q i - S.X x q j * S.Y x q j) := by
  sorry

/-- **Proposition 6.7**, the multipliers (31) and the identity (32): the first-order form of a
degenerate pair is a combination of the edge forms, and the corresponding quadratic form is
`Φ_ij` on the flexes. -/
theorem secondOrder_multipliers {i j : ℕ} {α β : ℝ} (h : S.DegenPair i j α β) (x : ι → ℝ) :
    ∃ μ : G.edgeSet → ℝ, (∀ q, S.pairForm x i j q = ∑ e, μ e * rigidityMap G (S.p0 x) q e) ∧
      ∀ q ∈ flexSpace G (S.p0 x),
        S.κ i j * ‖q (S.s i) - q (S.s j)‖ ^ 2 - ∑ e, μ e * edgeSqNorm G q e =
          S.Phi i j α β x q := by
  sorry

/-- **Proposition 6.7 (i)**. -/
theorem secondOrder_unit {i j : ℕ} {α β : ℝ} (h : S.DegenPair i j α β) (hu : S.IsUnitPair i j)
    (x : ι → ℝ) {γ : ℝ → V → ℂ} (hγ : ContDiffAt ℝ 2 γ 0) (hγ0 : γ 0 = S.p0 x)
    (hγM : ∀ᶠ t in 𝓝 0, γ t ∈ unitSet G) :
    deriv (deriv (fun t => ‖γ t (S.s i) - γ t (S.s j)‖ ^ 2)) 0 =
      2 * S.Phi i j α β x (deriv γ 0) := by
  sorry

/-- **Proposition 6.7 (ii)**. -/
theorem secondOrder_coincident {i j : ℕ} {α β : ℝ} (h : S.DegenPair i j α β)
    (hc : S.IsCoincident i j) (x : ι → ℝ) {γ : ℝ → V → ℂ} (hγ : ContDiffAt ℝ 2 γ 0)
    (hγ0 : γ 0 = S.p0 x) (hγM : ∀ᶠ t in 𝓝 0, γ t ∈ unitSet G) :
    deriv (deriv (fun t => ⟪Complex.I * S.u x i, γ t (S.s i) - γ t (S.s j)⟫_ℝ)) 0 =
      -(2 / Real.sqrt 3) * S.Phi i j α β x (deriv γ 0) := by
  sorry

/-- **Proposition 6.7**, last assertion: if `Φ_ij` is not identically zero on the flexes at a
regular point, the pair is separated (by Lemma 2.5, respectively its coincident analogue
`separated_of_second_order_coincident`). -/
theorem separated_of_Phi {i j : ℕ} {α β : ℝ} (h : S.DegenPair i j α β) {x : ι → ℝ}
    (hreg : IsRegular G (S.p0 x)) {q : V → ℂ} (hq : q ∈ flexSpace G (S.p0 x))
    (hΦ : S.Phi i j α β x q ≠ 0) : Separated G (S.p0 x) (S.s i) (S.s j) := by
  sorry

end DenseSetting

end FaithfulUnitDistance
