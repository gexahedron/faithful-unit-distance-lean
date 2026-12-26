module

public import FaithfulUnitDistance.Basic.Chart
public import FaithfulUnitDistance.Graphs.Named
public import FaithfulUnitDistance.Exceptional.Stress
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.FinCases
public import Mathlib.Tactic.Linarith

@[expose] public section

/-!
# The Heawood graph (Proposition 9.2 of the paper)

The Heawood graph has a faithful unit-distance drawing that is a regular placement.

The vertices are `ℤ/14` (Mathlib's `SimpleGraph.heawoodGraph`); the paper names
`(ℓ, m, r, s, p, u, v) = (0, 7, 2, 9, 1, 10, 5)` and `w⁻ = 13 - w`. Let `a` be the root of
`2a³ + 3a - 1` between `5/16` and `1/3` (`a = -c` for the root `c` of Tan's formalisation
`Counterexamples/HeawoodUnitDistance.lean`), and `h = a² + a/2` (here `η`), `B = 1/2 + h`,
`A = 1/2 - h`, `X = (1 + a)/2`, `D = (1 + 3a)/2`.

## The proof, and deviations from the paper

* *The initial placement* `P0` is the paper's (= Tan's `udMap`, `P0_eq_udMap`); all edges have
  length one (`P0_mem_unitSet`), which uses `(exc:identities)`: `X² + B² = 1`, `D² + A² = 1`.
* *Pairs at distance one*: exactly three pairs of non-adjacent vertices are at distance one, the
  pairs `{r, r⁻}`, `{ℓ⁻, u}`, `{ℓ, u⁻}` of `(exc:bad)` (`P0_dist_one_iff`). The paper's column
  argument is replaced by a direct check of all pairs in coordinates, using `2a³ + 3a - 1 = 0`
  and `0.3129 < a < 0.313`.
* *Regularity* (`P0_isRegular`) follows the paper's computation at `p`, `r`, `u` (giving
  `ω_{pℓ} = ω_{pr} = c`, `ω_{pu} = -2Bc`, `ω_{ru⁻} = c`, `ω_{rm} = -2Xc`, `D ω_{us} = -X ω_{ur⁻}`)
  and then at `m`, `ℓ`, `s`. Instead of first reducing to stresses with `ω_{e⁻} = ε ω_e`, we run
  the computation on both mirror halves at once: with `c' = ω_{p⁻ℓ⁻}` the equations at `u` and
  `u⁻` are `(AX + BD) c' + 2BD c = 0` and `(AX + BD) c + 2BD c' = 0`; their sum and difference
  are the paper's equations `c (ε (AX/D + B) + 2B) = 0` (multiplied by `D`) for `ε = 1` and
  `ε = -1`, and `0 < AX/D < B` gives `c = c' = 0`.
* *The motion*: the paper moves the points along an analytic curve `P_t` (built with the implicit
  function theorem) and shows that `P_t` is faithful and regular for small `t > 0`. We use only
  its velocity `Q = Ṗ_0` (`ṁ = 0`, `ṙ = (0, 1)`, `ṡ = (2ẋ, 0)`, `v̇ = (ẋ, -Xẋ/B)`,
  `ℓ̇ = ((1 + z) ẋ, 0)` with `z = AX/(DB)`, and `ṗ`, `u̇` from the circle conditions), checked
  directly to be an infinitesimal flex (`Q_mem_flexSpace`). The paper's derivatives
  `d/dt |r - r⁻|² = 4` and `d/dt |u - ℓ⁻|² = 4B > 0` say that `Q` separates the three pairs to
  first order; Lemma 2.4(a) (`separated_of_first_order_unit`) then shows that they are separated,
  the other non-adjacent pairs are separated by `separated_of_dist`, and Lemma 2.3 (`principle`)
  gives faithful regular placements arbitrarily close to `P0` (`exists_near`), in place of the
  explicit `P_t`.
-/

namespace FaithfulUnitDistance

namespace HeawoodDrawing

open Filter Topology
open scoped InnerProductSpace

/-! ## The number `a` -/

/-- The root `a ∈ (5/16, 1/3)` of `2a³ + 3a - 1`; Tan's root is `c = -a`. -/
noncomputable def a : ℝ := -SimpleGraph.Heawood.root

theorem a_poly : 2 * a ^ 3 + 3 * a - 1 = 0 := by
  have := SimpleGraph.Heawood.root_equation
  unfold a
  linear_combination (-1) * this

theorem a_poly_mul : a * (2 * a ^ 3 + 3 * a - 1) = 0 := by rw [a_poly, mul_zero]

theorem a_bounds : 0.3129 < a ∧ a < 0.313 := by
  obtain ⟨h1, h2⟩ := SimpleGraph.Heawood.root_bounds
  have ha : 5 / 16 < a := by unfold a; linarith
  have hp := a_poly
  constructor
  · by_contra h
    rw [not_lt] at h
    have h3 : a ^ 3 ≤ 0.3129 ^ 3 := pow_le_pow_left₀ (by linarith) h 3
    have h4 : (0.3129 : ℝ) ^ 3 < 0.030636 := by norm_num
    linarith
  · by_contra h
    rw [not_lt] at h
    have h3 : 0.313 ^ 3 ≤ a ^ 3 := pow_le_pow_left₀ (by norm_num) h 3
    have h4 : (0.030664 : ℝ) < 0.313 ^ 3 := by norm_num
    linarith

theorem a_sq_bounds : 0.0979 < a ^ 2 ∧ a ^ 2 < 0.098 := by
  obtain ⟨h1, h2⟩ := a_bounds
  constructor <;> nlinarith

theorem a_cube_bounds : 0.0306 < a ^ 3 ∧ a ^ 3 < 0.0307 := by
  obtain ⟨h1, h2⟩ := a_bounds
  obtain ⟨h3, h4⟩ := a_sq_bounds
  have : a ^ 3 = a ^ 2 * a := by ring
  rw [this]
  constructor <;> nlinarith

/-- The paper's `h = a² + a/2`. -/
noncomputable def η : ℝ := a ^ 2 + a / 2

/-- `B = 1/2 + h`. -/
noncomputable def B : ℝ := 1 / 2 + η

/-- `A = 1/2 - h`. -/
noncomputable def A : ℝ := 1 / 2 - η

/-- `X = (1 + a)/2`. -/
noncomputable def X : ℝ := (1 + a) / 2

/-- `D = (1 + 3a)/2`. -/
noncomputable def D : ℝ := (1 + 3 * a) / 2

/-- `0 < h < 5/18` and `(exc:identities)`: `1 - X < X < D < 1`, `X² + B² = 1`, `D² + A² = 1`. -/
theorem identities :
    0 < η ∧ η < 5 / 18 ∧ 1 - X < X ∧ X < D ∧ D < 1 ∧ X ^ 2 + B ^ 2 = 1 ∧ D ^ 2 + A ^ 2 = 1 := by
  obtain ⟨h1, h2⟩ := a_bounds
  obtain ⟨h3, h4⟩ := a_sq_bounds
  have hp := a_poly
  have hp1 := a_poly_mul
  simp only [η, B, A, X, D]
  refine ⟨by linarith, by linarith, by linarith, by linarith, by linarith, by linarith,
    by linarith⟩

/-! ## The initial placement -/

/-- The initial placement of the proof of Proposition 9.2:
`ℓ = (-a, 1/2)`, `m = (0, 1/2)`, `r = (1, 1/2)`, `s = (1 + a, 1/2)`, `p = (1 - X, 1 + h)`,
`u = (1 - X, h)`, `v = (X, h)`, and `w⁻` the mirror image of `w` in the horizontal axis. -/
noncomputable def P0 : Fin 14 → ℂ
  | 0 => ⟨-a, 1 / 2⟩
  | 7 => ⟨0, 1 / 2⟩
  | 2 => ⟨1, 1 / 2⟩
  | 9 => ⟨1 + a, 1 / 2⟩
  | 1 => ⟨1 - X, 1 + η⟩
  | 10 => ⟨1 - X, η⟩
  | 5 => ⟨X, η⟩
  | 13 => ⟨-a, -(1 / 2)⟩
  | 6 => ⟨0, -(1 / 2)⟩
  | 11 => ⟨1, -(1 / 2)⟩
  | 4 => ⟨1 + a, -(1 / 2)⟩
  | 12 => ⟨1 - X, -(1 + η)⟩
  | 3 => ⟨1 - X, -η⟩
  | 8 => ⟨X, -η⟩

set_option maxHeartbeats 4000000 in
theorem P0_mem_unitSet : P0 ∈ unitSet heawoodGraph := by
  have h0 := a_poly
  have h1 := a_poly_mul
  intro u v huv
  rw [norm_eq_one_iff_re_im]
  fin_cases u <;> fin_cases v <;>
    first
    | exact absurd huv (by decide)
    | (simp only [P0, X, η, Complex.sub_re, Complex.sub_im]
       linarith)

/-- The three pairs `{r, r⁻}`, `{ℓ⁻, u}`, `{ℓ, u⁻}` of `(exc:bad)`. -/
def IsBad (x y : Fin 14) : Prop := s(x, y) = s(2, 11) ∨ s(x, y) = s(10, 13) ∨ s(x, y) = s(0, 3)

instance : DecidableRel IsBad := fun x y => by unfold IsBad; infer_instance

set_option maxHeartbeats 4000000 in
theorem P0_bad : ∀ x y, IsBad x y → ‖P0 x - P0 y‖ = 1 := by
  have h0 := a_poly
  have h1 := a_poly_mul
  intro x y hb
  rw [norm_eq_one_iff_re_im]
  fin_cases x <;> fin_cases y <;>
    first
    | exact absurd hb (by decide)
    | (simp only [P0, X, η, Complex.sub_re, Complex.sub_im]
       linarith)

set_option maxHeartbeats 4000000 in
/-- All other pairs of distinct non-adjacent vertices have a distance different from `0` and `1`. -/
theorem P0_far : ∀ x y, x ≠ y → ¬ heawoodGraph.Adj x y → ¬ IsBad x y →
    ‖P0 x - P0 y‖ ≠ 0 ∧ ‖P0 x - P0 y‖ ≠ 1 := by
  have h0 := a_poly
  have h1 := a_poly_mul
  obtain ⟨ha1, ha2⟩ := a_bounds
  obtain ⟨ha3, ha4⟩ := a_sq_bounds
  intro x y hxy hadj hb
  rw [Ne, Ne, norm_eq_one_iff_re_im, norm_eq_zero_iff_re_im]
  fin_cases x <;> fin_cases y <;>
    first
    | exact absurd rfl hxy
    | exact absurd (by decide) hadj
    | exact absurd (by decide) hb
    | (simp only [P0, X, η, Complex.sub_re, Complex.sub_im]
       constructor <;> intro hc <;> linarith)

/-- Exactly three pairs of non-adjacent vertices are at distance one in `P0`. -/
theorem P0_dist_one_iff (x y : Fin 14) :
    ‖P0 x - P0 y‖ = 1 ↔ heawoodGraph.Adj x y ∨ IsBad x y := by
  constructor
  · intro h
    by_contra hc
    rw [not_or] at hc
    by_cases hxy : x = y
    · rw [hxy, sub_self, norm_zero] at h
      exact zero_ne_one h
    · exact (P0_far x y hxy hc.1 hc.2).2 h
  · rintro (h | h)
    · exact P0_mem_unitSet x y h
    · exact P0_bad x y h

theorem P0_injective : Function.Injective P0 := by
  intro x y hxy
  by_contra hne
  have h0 : ‖P0 x - P0 y‖ = 0 := by rw [hxy, sub_self, norm_zero]
  by_cases hadj : heawoodGraph.Adj x y
  · rw [P0_mem_unitSet x y hadj] at h0
    exact one_ne_zero h0
  · by_cases hb : IsBad x y
    · rw [P0_bad x y hb] at h0
      exact one_ne_zero h0
    · exact (P0_far x y hne hadj hb).1 h0

/-! ## Regularity -/

set_option maxHeartbeats 4000000 in
/-- The initial placement is regular: its only self-stress is zero. -/
theorem P0_isRegular : IsRegular heawoodGraph P0 := by
  apply isRegular_of_selfStress
  intro ω hsymm hnon hst
  obtain ⟨ha1, ha2⟩ := a_bounds
  obtain ⟨ha3, ha4⟩ := a_sq_bounds
  obtain ⟨ha5, ha6⟩ := a_cube_bounds
  have hX : (1 + a) / 2 ≠ 0 := ne_of_gt (by linarith)
  have hB : (1 / 2 + (a ^ 2 + a / 2)) ≠ 0 := ne_of_gt (by linarith)
  have hD : ((1 + 3 * a) / 2) ≠ 0 := ne_of_gt (by linarith)
  have hnon' : ∀ v w, ¬ heawoodGraph.Adj v w → (ω v w : ℂ) = 0 := fun v w h => by
    rw [hnon v w h, Complex.ofReal_zero]
  -- the stress equations at twelve vertices, real and imaginary parts
  have e1 := hst 1
  simp (disch := decide) only [Fin.sum_univ_succ, Fin.sum_univ_zero, Fin.reduceSucc, hnon',
    zero_mul, add_zero, zero_add] at e1
  rw [hsymm 1 0] at e1
  have e1r := congrArg Complex.re e1
  have e1i := congrArg Complex.im e1
  simp only [P0, X, η, Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.sub_re, Complex.sub_im, Complex.zero_re, Complex.zero_im] at e1r e1i
  have e2 := hst 2
  simp (disch := decide) only [Fin.sum_univ_succ, Fin.sum_univ_zero, Fin.reduceSucc, hnon',
    zero_mul, add_zero, zero_add] at e2
  rw [hsymm 2 1] at e2
  have e2r := congrArg Complex.re e2
  have e2i := congrArg Complex.im e2
  simp only [P0, X, η, Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.sub_re, Complex.sub_im, Complex.zero_re, Complex.zero_im] at e2r e2i
  have e12 := hst 12
  simp (disch := decide) only [Fin.sum_univ_succ, Fin.sum_univ_zero, Fin.reduceSucc, hnon',
    zero_mul, add_zero, zero_add] at e12
  rw [hsymm 12 3, hsymm 12 11] at e12
  have e12r := congrArg Complex.re e12
  have e12i := congrArg Complex.im e12
  simp only [P0, X, η, Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.sub_re, Complex.sub_im, Complex.zero_re, Complex.zero_im] at e12r e12i
  have e11 := hst 11
  simp (disch := decide) only [Fin.sum_univ_succ, Fin.sum_univ_zero, Fin.reduceSucc, hnon',
    zero_mul, add_zero, zero_add] at e11
  rw [hsymm 11 6, hsymm 11 10] at e11
  have e11r := congrArg Complex.re e11
  have e11i := congrArg Complex.im e11
  simp only [P0, X, η, Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.sub_re, Complex.sub_im, Complex.zero_re, Complex.zero_im] at e11r e11i
  have e10 := hst 10
  simp (disch := decide) only [Fin.sum_univ_succ, Fin.sum_univ_zero, Fin.reduceSucc, hnon',
    zero_mul, add_zero, zero_add] at e10
  rw [hsymm 10 1, hsymm 10 9] at e10
  have e10r := congrArg Complex.re e10
  have e10i := congrArg Complex.im e10
  simp only [P0, X, η, Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.sub_re, Complex.sub_im, Complex.zero_re, Complex.zero_im] at e10r e10i
  have e3 := hst 3
  simp (disch := decide) only [Fin.sum_univ_succ, Fin.sum_univ_zero, Fin.reduceSucc, hnon',
    zero_mul, add_zero, zero_add] at e3
  rw [hsymm 3 2] at e3
  have e3r := congrArg Complex.re e3
  have e3i := congrArg Complex.im e3
  simp only [P0, X, η, Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.sub_re, Complex.sub_im, Complex.zero_re, Complex.zero_im] at e3r e3i
  have e7 := hst 7
  simp (disch := decide) only [Fin.sum_univ_succ, Fin.sum_univ_zero, Fin.reduceSucc, hnon',
    zero_mul, add_zero, zero_add] at e7
  rw [hsymm 7 2, hsymm 7 6] at e7
  have e7r := congrArg Complex.re e7
  have e7i := congrArg Complex.im e7
  simp only [P0, X, η, Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.sub_re, Complex.sub_im, Complex.zero_re, Complex.zero_im] at e7r e7i
  have e6 := hst 6
  simp (disch := decide) only [Fin.sum_univ_succ, Fin.sum_univ_zero, Fin.reduceSucc, hnon',
    zero_mul, add_zero, zero_add] at e6
  rw [hsymm 6 5] at e6
  have e6r := congrArg Complex.re e6
  have e6i := congrArg Complex.im e6
  simp only [P0, X, η, Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.sub_re, Complex.sub_im, Complex.zero_re, Complex.zero_im] at e6r e6i
  have e0 := hst 0
  simp (disch := decide) only [Fin.sum_univ_succ, Fin.sum_univ_zero, Fin.reduceSucc, hnon',
    zero_mul, add_zero, zero_add] at e0
  have e0r := congrArg Complex.re e0
  have e0i := congrArg Complex.im e0
  simp only [P0, X, η, Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.sub_re, Complex.sub_im, Complex.zero_re, Complex.zero_im] at e0r e0i
  have e13 := hst 13
  simp (disch := decide) only [Fin.sum_univ_succ, Fin.sum_univ_zero, Fin.reduceSucc, hnon',
    zero_mul, add_zero, zero_add] at e13
  rw [hsymm 13 0, hsymm 13 8, hsymm 13 12] at e13
  have e13r := congrArg Complex.re e13
  have e13i := congrArg Complex.im e13
  simp only [P0, X, η, Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.sub_re, Complex.sub_im, Complex.zero_re, Complex.zero_im] at e13r e13i
  have e9 := hst 9
  simp (disch := decide) only [Fin.sum_univ_succ, Fin.sum_univ_zero, Fin.reduceSucc, hnon',
    zero_mul, add_zero, zero_add] at e9
  rw [hsymm 9 4, hsymm 9 8] at e9
  have e9r := congrArg Complex.re e9
  have e9i := congrArg Complex.im e9
  simp only [P0, X, η, Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.sub_re, Complex.sub_im, Complex.zero_re, Complex.zero_im] at e9r e9i
  have e4 := hst 4
  simp (disch := decide) only [Fin.sum_univ_succ, Fin.sum_univ_zero, Fin.reduceSucc, hnon',
    zero_mul, add_zero, zero_add] at e4
  rw [hsymm 4 3] at e4
  have e4r := congrArg Complex.re e4
  have e4i := congrArg Complex.im e4
  simp only [P0, X, η, Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.sub_re, Complex.sub_im, Complex.zero_re, Complex.zero_im] at e4r e4i
  -- at `p`: `ω_{pℓ} = ω_{pr} = c` and `ω_{pu} = -2Bc`
  have hp1m : ((1 + a) / 2) * (ω 0 1 - ω 1 2) = 0 := by
    linear_combination e1r
  have hp1 : ω 0 1 = ω 1 2 := sub_eq_zero.mp ((mul_eq_zero.mp hp1m).resolve_left hX)
  have hp2 : ω 1 10 = -2 * (1 / 2 + (a ^ 2 + a / 2)) * ω 1 2 := by
    linear_combination e1i + (-(1 / 2) - a ^ 2 - (1 / 2) * a) * hp1
  -- at `r`: `ω_{ru⁻} = c` and `ω_{rm} = -2Xc`
  have hr1m : (1 / 2 + (a ^ 2 + a / 2)) * (ω 2 3 - ω 1 2) = 0 := by
    linear_combination e2i
  have hr1 : ω 2 3 = ω 1 2 := sub_eq_zero.mp ((mul_eq_zero.mp hr1m).resolve_left hB)
  have hr2 : ω 2 7 = -2 * ((1 + a) / 2) * ω 1 2 := by
    linear_combination e2r + (-(1 / 2) - (1 / 2) * a) * hr1
  -- the mirror images, with `c' = ω_{p⁻ℓ⁻}`
  have hpm1m : ((1 + a) / 2) * (ω 12 13 - ω 11 12) = 0 := by
    linear_combination e12r
  have hpm1 : ω 12 13 = ω 11 12 := sub_eq_zero.mp ((mul_eq_zero.mp hpm1m).resolve_left hX)
  have hpm2 : ω 3 12 = -2 * (1 / 2 + (a ^ 2 + a / 2)) * ω 11 12 := by
    linear_combination (-1) * e12i + (-(1 / 2) - a ^ 2 - (1 / 2) * a) * hpm1
  have hrm1m : (1 / 2 + (a ^ 2 + a / 2)) * (ω 10 11 - ω 11 12) = 0 := by
    linear_combination (-1) * e11i
  have hrm1 : ω 10 11 = ω 11 12 := sub_eq_zero.mp ((mul_eq_zero.mp hrm1m).resolve_left hB)
  have hrm2 : ω 6 11 = -2 * ((1 + a) / 2) * ω 11 12 := by
    linear_combination e11r + (-(1 / 2) - (1 / 2) * a) * hrm1
  -- at `u` and `u⁻`, first coordinates
  have hu1 : ((1 + 3 * a) / 2) * ω 9 10 = -((1 + a) / 2) * ω 10 11 := by
    linear_combination (-1) * e10r
  have hum1 : ((1 + 3 * a) / 2) * ω 3 4 = -((1 + a) / 2) * ω 2 3 := by
    linear_combination (-1) * e3r
  -- at `u` and `u⁻`, second coordinates (multiplied by `D`)
  have eqU : ((1 / 2 - (a ^ 2 + a / 2)) * ((1 + a) / 2) + (1 / 2 + (a ^ 2 + a / 2)) * ((1 + 3 * a) / 2)) * ω 11 12 + 2 * (1 / 2 + (a ^ 2 + a / 2)) * ((1 + 3 * a) / 2) * ω 1 2 = 0 := by
    linear_combination ((1 / 2) + (3 / 2) * a) * e10i + ((1 / 2) - a ^ 2 - (1 / 2) * a) * hu1 + ((1 / 2) + (3 / 2) * a) * hp2 + (-(1 / 2) - a - a ^ 3 - (1 / 2) * a ^ 2) * hrm1
  have eqUm : ((1 / 2 - (a ^ 2 + a / 2)) * ((1 + a) / 2) + (1 / 2 + (a ^ 2 + a / 2)) * ((1 + 3 * a) / 2)) * ω 1 2 + 2 * (1 / 2 + (a ^ 2 + a / 2)) * ((1 + 3 * a) / 2) * ω 11 12 = 0 := by
    linear_combination (-(1 / 2) - (3 / 2) * a) * e3i + ((1 / 2) - a ^ 2 - (1 / 2) * a) * hum1 + ((1 / 2) + (3 / 2) * a) * hpm2 + (-(1 / 2) - a - a ^ 3 - (1 / 2) * a ^ 2) * hr1
  -- the paper's equation `c (ε (AX/D + B) + 2B) = 0` for `ε = 1` and `ε = -1`
  have hsum : (((1 / 2 - (a ^ 2 + a / 2)) * ((1 + a) / 2) + (1 / 2 + (a ^ 2 + a / 2)) * ((1 + 3 * a) / 2)) + 2 * (1 / 2 + (a ^ 2 + a / 2)) * ((1 + 3 * a) / 2)) * (ω 1 2 + ω 11 12) = 0 := by
    linear_combination eqU + eqUm
  have hdiff : (((1 / 2 - (a ^ 2 + a / 2)) * ((1 + a) / 2) + (1 / 2 + (a ^ 2 + a / 2)) * ((1 + 3 * a) / 2)) - 2 * (1 / 2 + (a ^ 2 + a / 2)) * ((1 + 3 * a) / 2)) * (ω 11 12 - ω 1 2) = 0 := by
    linear_combination eqU + (-1) * eqUm
  -- `0 < AX < BD`, so both brackets are non-zero
  have hKpos : 0 < (((1 / 2 - (a ^ 2 + a / 2)) * ((1 + a) / 2) + (1 / 2 + (a ^ 2 + a / 2)) * ((1 + 3 * a) / 2)) + 2 * (1 / 2 + (a ^ 2 + a / 2)) * ((1 + 3 * a) / 2)) := by
    linarith
  have hKneg : (((1 / 2 - (a ^ 2 + a / 2)) * ((1 + a) / 2) + (1 / 2 + (a ^ 2 + a / 2)) * ((1 + 3 * a) / 2)) - 2 * (1 / 2 + (a ^ 2 + a / 2)) * ((1 + 3 * a) / 2)) < 0 := by
    linarith
  have hc : ω 1 2 = 0 := by
    have h1 := (mul_eq_zero.mp hsum).resolve_left hKpos.ne'
    have h2 := (mul_eq_zero.mp hdiff).resolve_left hKneg.ne
    linarith
  have hc' : ω 11 12 = 0 := by
    have h1 := (mul_eq_zero.mp hsum).resolve_left hKpos.ne'
    linarith
  -- so `ω` vanishes on `pℓ`, `pr`, `pu`, `ru⁻`, `rm`, `us` and their mirror images
  have z01 : ω 0 1 = 0 := by
    linear_combination hp1 + hc
  have z23 : ω 2 3 = 0 := by
    linear_combination hr1 + hc
  have z1_10 : ω 1 10 = 0 := by
    linear_combination hp2 + (-1 - a - 2 * a ^ 2) * hc
  have z27 : ω 2 7 = 0 := by
    linear_combination hr2 + (-1 - a) * hc
  have z12_13 : ω 12 13 = 0 := by
    linear_combination hpm1 + hc'
  have z10_11 : ω 10 11 = 0 := by
    linear_combination hrm1 + hc'
  have z3_12 : ω 3 12 = 0 := by
    linear_combination hpm2 + (-1 - a - 2 * a ^ 2) * hc'
  have z6_11 : ω 6 11 = 0 := by
    linear_combination hrm2 + (-1 - a) * hc'
  have z9_10m : ((1 + 3 * a) / 2) * ω 9 10 = 0 := by
    linear_combination hu1 + (-(1 / 2) - (1 / 2) * a) * z10_11
  have z9_10 : ω 9 10 = 0 := (mul_eq_zero.mp z9_10m).resolve_left hD
  have z34m : ((1 + 3 * a) / 2) * ω 3 4 = 0 := by
    linear_combination hum1 + (-(1 / 2) - (1 / 2) * a) * z23
  have z34 : ω 3 4 = 0 := (mul_eq_zero.mp z34m).resolve_left hD
  -- at `m`, `ℓ`, `s` and their mirror images two independent vectors remain
  have z78m : ((1 + a) / 2) * ω 7 8 = 0 := by
    linear_combination (-1) * e7r + (-1) * z27
  have z78 : ω 7 8 = 0 := (mul_eq_zero.mp z78m).resolve_left hX
  have z67 : ω 6 7 = 0 := by
    linear_combination e7i + (-(1 / 2) - a ^ 2 - (1 / 2) * a) * z78
  have z56m : ((1 + a) / 2) * ω 5 6 = 0 := by
    linear_combination (-1) * e6r + (-1) * z6_11
  have z56 : ω 5 6 = 0 := (mul_eq_zero.mp z56m).resolve_left hX
  have z05m : ((1 + 3 * a) / 2) * ω 0 5 = 0 := by
    linear_combination (-1) * e0r + (-(1 / 2) - (1 / 2) * a) * z01
  have z05 : ω 0 5 = 0 := (mul_eq_zero.mp z05m).resolve_left hD
  have z0_13 : ω 0 13 = 0 := by
    linear_combination e0i + ((1 / 2) + a ^ 2 + (1 / 2) * a) * z01 + (-(1 / 2) + a ^ 2 + (1 / 2) * a) * z05
  have z8_13m : ((1 + 3 * a) / 2) * ω 8 13 = 0 := by
    linear_combination (-1) * e13r + (-(1 / 2) - (1 / 2) * a) * z12_13
  have z8_13 : ω 8 13 = 0 := (mul_eq_zero.mp z8_13m).resolve_left hD
  have z89m : ((1 + a) / 2) * ω 8 9 = 0 := by
    linear_combination e9r + (-(1 / 2) - (3 / 2) * a) * z9_10
  have z89 : ω 8 9 = 0 := (mul_eq_zero.mp z89m).resolve_left hX
  have z49 : ω 4 9 = 0 := by
    linear_combination e9i + (-(1 / 2) - a ^ 2 - (1 / 2) * a) * z89 + (-(1 / 2) + a ^ 2 + (1 / 2) * a) * z9_10
  have z45m : ((1 + a) / 2) * ω 4 5 = 0 := by
    linear_combination e4r + (-(1 / 2) - (3 / 2) * a) * z34
  have z45 : ω 4 5 = 0 := (mul_eq_zero.mp z45m).resolve_left hX
  -- every edge weight vanishes
  intro v w hvw
  fin_cases v <;> fin_cases w <;>
    first
    | exact absurd hvw (by decide)
    | assumption
    | rwa [hsymm]

/-! ## The motion and the three pairs -/

/-- The velocity `Ṗ_0` of the paper's motion `P_t`. -/
noncomputable def Q : Fin 14 → ℂ
  | 0 => ⟨7 / 6 * a ^ 2 + 11 / 24 * a + 37 / 24, 0⟩
  | 7 => ⟨0, 0⟩
  | 2 => ⟨0, 1⟩
  | 9 => ⟨11 / 6 * a ^ 2 + 43 / 24 * a + 53 / 24, 0⟩
  | 1 => ⟨1 / 4 * a ^ 2 - 7 / 16 * a + 7 / 16, 3 / 8 * a ^ 2 + 3 / 16 * a + 19 / 16⟩
  | 10 => ⟨19 / 12 * a ^ 2 + 107 / 48 * a + 85 / 48, 3 / 8 * a ^ 2 + 3 / 16 * a + 19 / 16⟩
  | 5 => ⟨11 / 12 * a ^ 2 + 43 / 48 * a + 53 / 48, -(3 / 8 * a ^ 2 + 3 / 16 * a + 19 / 16)⟩
  | 13 => ⟨7 / 6 * a ^ 2 + 11 / 24 * a + 37 / 24, 0⟩
  | 6 => ⟨0, 0⟩
  | 11 => ⟨0, -1⟩
  | 4 => ⟨11 / 6 * a ^ 2 + 43 / 24 * a + 53 / 24, 0⟩
  | 12 => ⟨1 / 4 * a ^ 2 - 7 / 16 * a + 7 / 16, -(3 / 8 * a ^ 2 + 3 / 16 * a + 19 / 16)⟩
  | 3 => ⟨19 / 12 * a ^ 2 + 107 / 48 * a + 85 / 48, -(3 / 8 * a ^ 2 + 3 / 16 * a + 19 / 16)⟩
  | 8 => ⟨11 / 12 * a ^ 2 + 43 / 48 * a + 53 / 48, 3 / 8 * a ^ 2 + 3 / 16 * a + 19 / 16⟩

set_option maxHeartbeats 4000000 in
/-- `Q` is an infinitesimal flex of `P0`. -/
theorem Q_mem_flexSpace : Q ∈ flexSpace heawoodGraph P0 := by
  have h0 := a_poly
  have h1 := a_poly_mul
  change ∀ u v, heawoodGraph.Adj u v → ⟪P0 u - P0 v, Q u - Q v⟫_ℝ = 0
  intro u v huv
  rw [real_inner_eq_re_im]
  fin_cases u <;> fin_cases v <;>
    first
    | exact absurd huv (by decide)
    | (simp only [P0, Q, X, η, Complex.sub_re, Complex.sub_im]
       linarith)

set_option maxHeartbeats 4000000 in
/-- The motion separates the three pairs of `(exc:bad)` to first order:
`(r - r⁻) · (ṙ - ṙ⁻) = 2` and `(u - ℓ⁻) · (u̇ - ℓ̇⁻) = (ℓ - u⁻) · (ℓ̇ - u̇⁻) = 2B`. -/
theorem inner_bad : ∀ x y, IsBad x y → ⟪P0 x - P0 y, Q x - Q y⟫_ℝ ≠ 0 := by
  have h0 := a_poly
  have h1 := a_poly_mul
  obtain ⟨ha1, ha2⟩ := a_bounds
  obtain ⟨ha3, ha4⟩ := a_sq_bounds
  intro x y hb
  rw [real_inner_eq_re_im]
  fin_cases x <;> fin_cases y <;>
    first
    | exact absurd hb (by decide)
    | (simp only [P0, Q, X, η, Complex.sub_re, Complex.sub_im]
       intro hc
       linarith)

/-- The initial placement is the Firsching–Tan drawing of Mathlib's `SimpleGraph.Heawood.udMap`,
read in the plane through the identification `z ↦ (re z, im z)`. -/
theorem P0_eq_udMap (i : Fin 14) :
    Complex.orthonormalBasisOneI.repr (P0 i) = SimpleGraph.Heawood.udMap i := by
  fin_cases i <;> ext j <;> fin_cases j <;>
    simp [P0, SimpleGraph.Heawood.udMap, X, η, a] <;> ring

theorem P0_separated :
    ∀ x y, x ≠ y → ¬ heawoodGraph.Adj x y → Separated heawoodGraph P0 x y := by
  intro x y hxy hadj
  by_cases hb : IsBad x y
  · exact separated_of_first_order_unit P0_mem_unitSet P0_isRegular (P0_bad x y hb)
      Q_mem_flexSpace (inner_bad x y hb)
  · obtain ⟨h0, h1⟩ := P0_far x y hxy hadj hb
    exact separated_of_dist P0_mem_unitSet h0 h1

/-! ## Proposition 9.2 -/

/-- Faithful regular placements of the Heawood graph exist arbitrarily close to `P0` (the paper's
`P_t` for small `t > 0`). -/
theorem exists_near : ∀ U ∈ 𝓝 P0, ∃ p ∈ U, p ∈ unitSet heawoodGraph ∧
    IsFaithfulC heawoodGraph p ∧ IsRegular heawoodGraph p :=
  principle P0_mem_unitSet P0_isRegular P0_separated

/-- **Proposition 9.2** (`exc:heawood`): the Heawood graph has a faithful unit-distance drawing
that is a regular placement. -/
theorem heawood_drawing : ∃ p : Fin 14 → ℂ, p ∈ unitSet heawoodGraph ∧
    IsFaithfulC heawoodGraph p ∧ IsRegular heawoodGraph p := by
  obtain ⟨p, -, hp⟩ := exists_near Set.univ Filter.univ_mem
  exact ⟨p, hp⟩

end HeawoodDrawing

/-- **Proposition 9.2** (existence form). -/
theorem heawood_faithful_regular :
    ∃ p : Fin 14 → ℂ, p ∈ unitSet heawoodGraph ∧ IsFaithfulC heawoodGraph p ∧
      IsRegular heawoodGraph p :=
  HeawoodDrawing.heawood_drawing

end FaithfulUnitDistance
