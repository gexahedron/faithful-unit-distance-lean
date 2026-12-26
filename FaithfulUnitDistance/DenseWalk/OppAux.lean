module

public import FaithfulUnitDistance.DenseWalk.TwoAnchors
public import FaithfulUnitDistance.DenseWalk.OppAuxModel

@[expose] public section

/-!
# Auxiliary facts for Section 7.2 (opposite pairs)

General facts used in `DenseWalk.Opposite`:

* powers of the step rotations `ω`, `conj ω` (`stepRot`), and the rotation of the walk along a
  run of steps of constant sign (`DenseSetting.oa_u0_of_const`);
* linearity of `pairing` and of `rotLoad` in the load;
* the weights of coincident pairs summed against a sequence (`DenseSetting.oa_sum_weight01`) and the
  identity (29) for `κ = 0`, `τ = 1` and any `i < j` (`DenseSetting.oa_identity01`);
* edge indicators on `G.edgeSet` (for writing a functional through multipliers) and the fact that
  the velocity of a `C²` curve in `M_G` is a flex (`OppAux.deriv_mem_flexSpace`).

Helpers that do not mention `DenseSetting` live in the namespace `OppAux`; those that do are in
`DenseSetting` with the prefix `oa_`.
-/

namespace FaithfulUnitDistance

open SimpleGraph Finset Complex Filter Topology
open scoped InnerProductSpace ComplexConjugate

namespace OppAux

/-- The rotation of a step with sign `s`. -/
noncomputable def stepRot (s : ℝ) : ℂ := if s = 1 then ω else conj ω

theorem ω_pow_mod (n : ℕ) : ω ^ n = ω ^ (n % 6) := by
  conv_lhs => rw [← Nat.div_add_mod n 6, pow_add, pow_mul, ω_pow_six, one_pow, one_mul]

theorem ω_pow_three : ω ^ 3 = -1 := by
  linear_combination (ω + 1) * ω_sq

theorem ω_pow_eq_neg_one_iff (n : ℕ) : ω ^ n = -1 ↔ n % 6 = 3 := by
  rw [ω_pow_mod]
  have hr : n % 6 < 6 := Nat.mod_lt _ (by norm_num)
  have h2 := ω_sq
  have h3 := ω_pow_three
  have hre := ω_re
  interval_cases h : n % 6
  · simp only [pow_zero]; constructor <;> intro hh
    · have := congrArg Complex.re hh; norm_num at this
    · omega
  · simp only [pow_one]; constructor <;> intro hh
    · have := congrArg Complex.re hh; rw [hre] at this; norm_num at this
    · omega
  · rw [h2]; constructor <;> intro hh
    · have := congrArg Complex.re hh; simp [hre] at this
    · omega
  · simp [h3]
  · have : ω ^ 4 = -ω := by
      have : ω ^ 4 = ω * ω ^ 3 := by ring
      rw [this, h3]; ring
    rw [this]; constructor <;> intro hh
    · have := congrArg Complex.re hh; simp [hre] at this
    · omega
  · have : ω ^ 5 = 1 - ω := by
      have : ω ^ 5 = ω ^ 2 * ω ^ 3 := by ring
      rw [this, h3, h2]; ring
    rw [this]; constructor <;> intro hh
    · have := congrArg Complex.re hh; simp [hre] at this; norm_num at this
    · omega

theorem conj_ω_pow_eq_neg_one_iff (n : ℕ) : conj ω ^ n = -1 ↔ n % 6 = 3 := by
  rw [← ω_pow_eq_neg_one_iff, ← map_pow]
  constructor
  · intro h; have := congrArg conj h; simpa using this
  · intro h; rw [h]; simp

theorem stepRot_pow_eq_neg_one_iff (s : ℝ) (n : ℕ) : stepRot s ^ n = -1 ↔ n % 6 = 3 := by
  unfold stepRot; split_ifs
  · exact ω_pow_eq_neg_one_iff n
  · exact conj_ω_pow_eq_neg_one_iff n

theorem conj_stepRot (s : ℝ) (hs : s = 1 ∨ s = -1) : conj (stepRot s) = stepRot (-s) := by
  unfold stepRot
  rcases hs with rfl | rfl
  · norm_num
  · norm_num

theorem stepRot_mul_conj (s : ℝ) : stepRot s * conj (stepRot s) = 1 := by
  unfold stepRot; split_ifs
  · exact ω_mul_conj
  · rw [Complex.conj_conj, mul_comm]; exact ω_mul_conj

theorem sum_Ico_sub_succ (f : ℕ → ℝ) {i j : ℕ} (h : i ≤ j) :
    ∑ k ∈ Ico i j, (f k - f (k + 1)) = f i - f j := by
  induction j, h using Nat.le_induction with
  | base => simp
  | succ j hij ih => rw [Finset.sum_Ico_succ_top hij, ih]; ring

/-- `|z|² = (d · z)² + (J d · z)²` for a unit vector `d`. -/
theorem norm_sq_eq_inner_sq {d : ℂ} (hd : ‖d‖ = 1) (z : ℂ) :
    ‖z‖ ^ 2 = ⟪d, z⟫_ℝ ^ 2 + ⟪Complex.I * d, z⟫_ℝ ^ 2 := by
  have h2 := re_sq_add_im_sq hd
  rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
  simp only [Complex.inner, Complex.mul_re, Complex.mul_im, Complex.conj_re, Complex.conj_im,
    Complex.I_re, Complex.I_im, map_mul, Complex.conj_I, Complex.neg_re, Complex.neg_im]
  linear_combination (-(z.re ^ 2 + z.im ^ 2)) * h2

/-! ### Rotations by `±120°` and the algebra of triples -/

theorem oa_rot_re (θ : ℝ) : (rot θ).re = Real.cos θ := by
  simp [rot, Complex.exp_ofReal_mul_I_re]

theorem oa_rot_im (θ : ℝ) : (rot θ).im = Real.sin θ := by
  simp [rot, Complex.exp_ofReal_mul_I_im]

theorem oa_rot_third {e : ℝ} (he : e = 1 ∨ e = -1) :
    (rot (e * (2 * Real.pi / 3))).re = -1 / 2 ∧
      (rot (e * (2 * Real.pi / 3))).im = e * (Real.sqrt 3 / 2) := by
  rw [oa_rot_re, oa_rot_im]
  have h1 : 2 * Real.pi / 3 = Real.pi - Real.pi / 3 := by ring
  have hc : Real.cos (2 * Real.pi / 3) = -1 / 2 := by
    rw [h1, Real.cos_pi_sub, Real.cos_pi_div_three]; ring
  have hs : Real.sin (2 * Real.pi / 3) = Real.sqrt 3 / 2 := by
    rw [h1, Real.sin_pi_sub, Real.sin_pi_div_three]
  rcases he with rfl | rfl
  · exact ⟨by rw [one_mul, hc], by rw [one_mul, hs, one_mul]⟩
  · exact ⟨by rw [neg_one_mul, Real.cos_neg, hc], by rw [neg_one_mul, Real.sin_neg, hs]; ring⟩

/-- Coordinates after a rotation by `±120°`. -/
theorem oa_inner_rot_third {e : ℝ} (he : e = 1 ∨ e = -1) (u w : ℂ) :
    ⟪rot (e * (2 * Real.pi / 3)) * u, w⟫_ℝ =
        -(1 / 2) * ⟪u, w⟫_ℝ + e * (Real.sqrt 3 / 2) * ⟪Complex.I * u, w⟫_ℝ ∧
      ⟪Complex.I * (rot (e * (2 * Real.pi / 3)) * u), w⟫_ℝ =
        -(1 / 2) * ⟪Complex.I * u, w⟫_ℝ - e * (Real.sqrt 3 / 2) * ⟪u, w⟫_ℝ := by
  obtain ⟨hre, him⟩ := oa_rot_third he
  simp only [Complex.inner, map_mul, Complex.mul_re, Complex.mul_im, Complex.conj_re,
    Complex.conj_im, Complex.I_re, Complex.I_im, Complex.conj_I, Complex.neg_re, Complex.neg_im,
    hre, him]
  constructor <;> ring

/-- `⟪R_α w₁, R_β w₂⟫` in terms of `β - α`. -/
theorem oa_inner_rot_rot (α β : ℝ) (w₁ w₂ : ℂ) :
    ⟪rot α * w₁, rot β * w₂⟫_ℝ =
      Real.cos (β - α) * (conj w₁ * w₂).re - Real.sin (β - α) * (conj w₁ * w₂).im := by
  simp only [Complex.inner, map_mul, Complex.mul_re, Complex.mul_im, Complex.conj_re,
    Complex.conj_im, oa_rot_re, oa_rot_im, Real.cos_sub, Real.sin_sub]
  ring

theorem oa_inner_self_I (u : ℂ) : ⟪Complex.I * u, u⟫_ℝ = 0 := by
  simp only [Complex.inner, map_mul, Complex.mul_re, Complex.mul_im, Complex.conj_re,
    Complex.conj_im, Complex.I_re, Complex.I_im, Complex.conj_I, Complex.neg_re, Complex.neg_im]
  ring

theorem oa_inner_I_self (u : ℂ) : ⟪u, Complex.I * u⟫_ℝ = 0 := by
  rw [real_inner_comm]; exact oa_inner_self_I u

/-- The algebra of a triple (Lemma 6.8 (iii) and the reverse case). -/
theorem oa_triple_alg {s e r a1 b1 a2 b2 a3 b3 y1 y2 y3 : ℝ} (he : e * e = 1)
    (hr : r ^ 2 = 3)
    (h2 : a2 = -(1 / 2) * a1 + e * (r / 2) * b1) (h2' : b2 = -(1 / 2) * b1 - e * (r / 2) * a1)
    (h3 : a3 = -(1 / 2) * a2 + e * (r / 2) * b2) (h3' : b3 = -(1 / 2) * b2 - e * (r / 2) * a2)
    (hy2 : r * (y1 - y2) = s * (a1 + a2)) (hy3 : r * (y2 - y3) = s * (a2 + a3)) :
    (a1 ^ 2 / 3 + 2 * y1 * b1 - b1 ^ 2) + (a2 ^ 2 / 3 + 2 * y2 * b2 - b2 ^ 2) +
      (a3 ^ 2 / 3 + 2 * y3 * b3 - b3 ^ 2) = (s * e - 1) * (a1 ^ 2 + b1 ^ 2) := by
  have hy2' : y2 = y1 - s * r * (a1 + a2) / 3 := by
    linear_combination (-r / 3) * hy2 + ((y1 - y2) / 3) * hr
  have hy3' : y3 = y2 - s * r * (a2 + a3) / 3 := by
    linear_combination (-r / 3) * hy3 + ((y2 - y3) / 3) * hr
  subst hy3'
  subst hy2'
  subst h3 h3'
  subst h2 h2'
  linear_combination
    (-e*(-a1^2*e^3*r^2 - 3*a1^2*e^3 - 4*a1^2*e^2*r^2*s - 12*a1^2*e^2*s + 26*a1^2*e - 4*a1^2*s +
      2*a1*b1*e^3*r^3*s + 6*a1*b1*e^3*r*s - 16*a1*b1*e^2*r - 4*a1*b1*e*r*s + 3*b1^2*e^3*r^2 +
      9*b1^2*e^3 - 4*b1^2*e^2*r^2*s - 12*b1^2*e^2*s - 14*b1^2*e - 4*b1^2*s + 24*b1*e*y1)/48) * hr +
    (-(-3*a1^2*e^2 - 12*a1^2*e*s + 23*a1^2 + 6*a1*b1*e^2*r*s - 16*a1*b1*e*r + 2*a1*b1*r*s +
      9*b1^2*e^2 - 12*b1^2*e*s - 5*b1^2 + 24*b1*y1)/16) * he

theorem oa_sum_pair_of_zero (f : ℕ → ℝ) {l l' : ℕ} (hll' : l < l')
    (hz : ∀ k, l < k → k < l' → f k = 0) :
    ∑ k ∈ Ico l l', (f k + f (k + 1)) = f l + f l' := by
  have h1 : ∑ k ∈ Ico l l', f k = f l :=
    Finset.sum_eq_single_of_mem l (Finset.mem_Ico.2 ⟨le_rfl, hll'⟩) (fun k hk hne => by
      rw [Finset.mem_Ico] at hk; exact hz k (by omega) (by omega))
  have h2 : ∑ k ∈ Ico l l', f (k + 1) = f l' := by
    rw [Finset.sum_eq_single_of_mem (l' - 1) (Finset.mem_Ico.2 ⟨by omega, by omega⟩)
      (fun k hk hne => by rw [Finset.mem_Ico] at hk; exact hz (k + 1) (by omega) (by omega)),
      Nat.sub_add_cancel (by omega)]
  rw [Finset.sum_add_distrib, h1, h2]

theorem oa_triple_sum_alg {e r a1 b1 a2 b2 a3 b3 : ℝ} (he : e * e = 1) (hr : r ^ 2 = 3)
    (h2 : a2 = -(1 / 2) * a1 + e * (r / 2) * b1) (h2' : b2 = -(1 / 2) * b1 - e * (r / 2) * a1)
    (h3 : a3 = -(1 / 2) * a2 + e * (r / 2) * b2) (h3' : b3 = -(1 / 2) * b2 - e * (r / 2) * a2) :
    a1 + a2 + a3 = 0 ∧ b1 + b2 + b3 = 0 := by
  subst h3 h3'
  subst h2 h2'
  constructor
  · linear_combination (-a1 * e ^ 2 / 4) * hr + (-3 * a1 / 4) * he
  · linear_combination (-b1 * e ^ 2 / 4) * hr + (-3 * b1 / 4) * he

theorem oa_sum_pair_eq (f : ℕ → ℝ) {l l' : ℕ} (h : l + 1 ≤ l') :
    ∑ k ∈ Ico l l', (f k + f (k + 1)) = f l + f l' + 2 * ∑ k ∈ Ico (l + 1) l', f k := by
  induction l', h using Nat.le_induction with
  | base => simp
  | succ n hn ih =>
    rw [Finset.sum_Ico_succ_top (show l ≤ n by omega), ih, Finset.sum_Ico_succ_top hn]
    ring

theorem oa_sum_filter_cases (f : ℕ → ℝ) (O : Finset ℕ) (P : ℕ → Prop) [DecidablePred P]
    (hsum : ∑ k ∈ O, f k = 0) (h : (∀ k ∈ O, ¬ P k) ∨ (∀ k ∈ O, P k)) :
    ∑ k ∈ O.filter P, f k = 0 := by
  rcases h with h | h
  · rw [Finset.filter_false_of_mem h, Finset.sum_empty]
  · rw [Finset.filter_true_of_mem h, hsum]

/-! ### Loads -/

variable {V : Type*}

theorem pairing_add (A : Finset V) (W W' U : V → ℂ) :
    pairing A (W + W') U = pairing A W U + pairing A W' U := by
  simp [pairing, inner_add_left, Finset.sum_add_distrib]

theorem pairing_smul (A : Finset V) (c : ℝ) (W U : V → ℂ) :
    pairing A (c • W) U = c * pairing A W U := by
  simp only [pairing, Pi.smul_apply, real_inner_smul_left, Finset.mul_sum]

theorem pairing_sum {κ : Type*} (A : Finset V) (s : Finset κ) (W : κ → V → ℂ) (U : V → ℂ) :
    pairing A (∑ k ∈ s, W k) U = ∑ k ∈ s, pairing A (W k) U := by
  simp only [pairing, Finset.sum_apply, sum_inner]
  exact Finset.sum_comm

theorem pairing_single [DecidableEq V] {A : Finset V} {y : V} (hy : y ∈ A) (w : ℂ)
    (U : V → ℂ) : pairing A (single y w) U = ⟪w, U y⟫_ℝ := by
  unfold pairing
  rw [Finset.sum_eq_single y]
  · simp [single]
  · intro b _ hb; simp [single, hb]
  · intro h; exact absurd hy h

/-! ### Edge indicators and curves -/

variable [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]

/-- The indicator of the edge `uv` on `G.edgeSet`. -/
noncomputable def edgeInd (u v : V) (e : G.edgeSet) : ℝ := if (e : Sym2 V) = s(u, v) then 1 else 0

theorem sum_edgeInd_mul {u v : V} (h : G.Adj u v) (f : G.edgeSet → ℝ) :
    ∑ e, edgeInd (G := G) u v e * f e = f ⟨s(u, v), (G.mem_edgeSet).2 h⟩ := by
  rw [Finset.sum_eq_single ⟨s(u, v), (G.mem_edgeSet).2 h⟩]
  · simp [edgeInd]
  · intro e _ he
    have : (e : Sym2 V) ≠ s(u, v) := fun h' => he (Subtype.ext h')
    simp [edgeInd, this]
  · intro h'; exact absurd (Finset.mem_univ _) h'

omit [DecidableEq V] [DecidableRel G.Adj] in
/-- The velocity of a `C²` curve in `M_G` is an infinitesimal flex. -/
theorem deriv_mem_flexSpace {p₀ : V → ℂ} {γ : ℝ → V → ℂ} (hγ : ContDiffAt ℝ 2 γ 0)
    (hγ0 : γ 0 = p₀) (hγM : ∀ᶠ t in 𝓝 0, γ t ∈ unitSet G) : deriv γ 0 ∈ flexSpace G p₀ := by
  intro u v huv
  obtain ⟨hd, -⟩ := curve_facts hγ
  have h1 : ∀ᶠ t in 𝓝 0, ‖γ t u - γ t v‖ = 1 := hγM.mono fun t ht => ht u v huv
  have hD : HasDerivAt (fun t => ‖γ t u - γ t v‖ ^ 2)
      (2 * ⟪γ 0 u - γ 0 v, deriv γ 0 u - deriv γ 0 v⟫_ℝ) 0 :=
    HasDerivAt.norm_sq (HasDerivAt.sub (hasDerivAt_pi.1 hd.self_of_nhds u)
      (hasDerivAt_pi.1 hd.self_of_nhds v))
  have hD1 : HasDerivAt (fun t => ‖γ t u - γ t v‖ ^ 2) 0 0 :=
    HasDerivAt.congr_of_eventuallyEq (hasDerivAt_const (0 : ℝ) (1 : ℝ))
      (h1.mono fun s hs => by simp only [hs, one_pow])
  have := HasDerivAt.unique hD hD1
  rw [hγ0] at this
  linarith

/-- The algebra of a triple, with `X`-sums `g₁, g₂` over its two gaps. -/
theorem oa_triple_alg_gap {s e r a1 b1 a2 b2 a3 b3 y1 y2 y3 g1 g2 : ℝ} (he : e * e = 1)
    (hr : r ^ 2 = 3)
    (h2 : a2 = -(1 / 2) * a1 + e * (r / 2) * b1) (h2' : b2 = -(1 / 2) * b1 - e * (r / 2) * a1)
    (h3 : a3 = -(1 / 2) * a2 + e * (r / 2) * b2) (h3' : b3 = -(1 / 2) * b2 - e * (r / 2) * a2)
    (hy2 : r * (y1 - y2) = s * (a1 + a2 + 2 * g1))
    (hy3 : r * (y2 - y3) = s * (a2 + a3 + 2 * g2)) :
    (a1 ^ 2 / 3 + 2 * y1 * b1 - b1 ^ 2) + (a2 ^ 2 / 3 + 2 * y2 * b2 - b2 ^ 2) +
      (a3 ^ 2 / 3 + 2 * y3 * b3 - b3 ^ 2) =
        (s * e - 1) * (a1 ^ 2 + b1 ^ 2) - 4 * s * r / 3 * (g1 * b2 + (g1 + g2) * b3) := by
  have hy2' : y2 = y1 - s * r * (a1 + a2 + 2 * g1) / 3 := by
    linear_combination (-r / 3) * hy2 + ((y1 - y2) / 3) * hr
  have hy3' : y3 = y2 - s * r * (a2 + a3 + 2 * g2) / 3 := by
    linear_combination (-r / 3) * hy3 + ((y2 - y3) / 3) * hr
  have key := oa_triple_alg (s := s) (y1 := y1) (y2 := y1 - s * r * (a1 + a2) / 3)
    (y3 := y1 - s * r * (a1 + a2) / 3 - s * r * (a2 + a3) / 3) he hr h2 h2' h3 h3'
    (by linear_combination (s * (a1 + a2) / 3) * hr)
    (by linear_combination (s * (a2 + a3) / 3) * hr)
  rw [hy3', hy2']
  linear_combination key

/-- `⟪u, uζ⟫ = Re ζ` and `⟪Ju, uζ⟫ = Im ζ` for a unit vector `u`. -/
theorem oa_inner_u_mul {u : ℂ} (hu : ‖u‖ = 1) (ζ : ℂ) :
    ⟪u, u * ζ⟫_ℝ = ζ.re ∧ ⟪Complex.I * u, u * ζ⟫_ℝ = ζ.im := by
  have h2 := re_sq_add_im_sq hu
  simp only [Complex.inner, map_mul, Complex.mul_re, Complex.mul_im, Complex.conj_re,
    Complex.conj_im, Complex.I_re, Complex.I_im, Complex.conj_I, Complex.neg_re, Complex.neg_im]
  constructor
  · linear_combination ζ.re * h2
  · linear_combination ζ.im * h2

/-- The values of `X, T` (doubled) along a forward triple started at `(1, 0)` or `(0, 1)`. -/
theorem tripleXT_spec {sig : ℤ} (hsig : sig = 1 ∨ sig = -1) (z : Bool)
    {a1 b1 a2 b2 a3 b3 : ℝ} (ha1 : a1 = if z then 0 else 1) (hb1 : b1 = if z then 1 else 0)
    (h2 : a2 = -(1 / 2) * a1 + (sig : ℝ) * (Real.sqrt 3 / 2) * b1)
    (h2' : b2 = -(1 / 2) * b1 - (sig : ℝ) * (Real.sqrt 3 / 2) * a1)
    (h3 : a3 = -(1 / 2) * a2 + (sig : ℝ) * (Real.sqrt 3 / 2) * b2)
    (h3' : b3 = -(1 / 2) * b2 - (sig : ℝ) * (Real.sqrt 3 / 2) * a2) :
    a1 = z3val (tripleXT sig z 0).1 / 2 ∧ b1 = z3val (tripleXT sig z 0).2 / 2 ∧
      a2 = z3val (tripleXT sig z 1).1 / 2 ∧ b2 = z3val (tripleXT sig z 1).2 / 2 ∧
      a3 = z3val (tripleXT sig z 2).1 / 2 ∧ b3 = z3val (tripleXT sig z 2).2 / 2 := by
  have hr := Real.sq_sqrt (show (0 : ℝ) ≤ 3 by norm_num)
  have he : (sig : ℝ) * (sig : ℝ) = 1 := by rcases hsig with rfl | rfl <;> norm_num
  have ha3 : a3 = -(1 / 2) * a1 - (sig : ℝ) * (Real.sqrt 3 / 2) * b1 := by
    rw [h3, h2, h2']
    linear_combination (-(a1 * (sig : ℝ) ^ 2) / 4) * hr + (-(3 * a1) / 4) * he
  have hb3 : b3 = -(1 / 2) * b1 + (sig : ℝ) * (Real.sqrt 3 / 2) * a1 := by
    rw [h3', h2, h2']
    linear_combination (-(b1 * (sig : ℝ) ^ 2) / 4) * hr + (-(3 * b1) / 4) * he
  rw [ha3, hb3, h2, h2', ha1, hb1]
  cases z <;> simp only [Bool.false_eq_true, ↓reduceIte, tripleXT, z3val] <;> push_cast <;>
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> ring

/-- Two sorted triples with the same elements are equal. -/
theorem oa_triple_eq {a b c a' b' c' : ℕ} (h1 : a < b) (h2 : b < c) (h1' : a' < b')
    (h2' : b' < c') (h : ({a, b, c} : Finset ℕ) = {a', b', c'}) : a = a' ∧ b = b' ∧ c = c' := by
  have ha : a ∈ ({a', b', c'} : Finset ℕ) := by rw [← h]; simp
  have hb : b ∈ ({a', b', c'} : Finset ℕ) := by rw [← h]; simp
  have hc : c ∈ ({a', b', c'} : Finset ℕ) := by rw [← h]; simp
  have ha' : a' ∈ ({a, b, c} : Finset ℕ) := by rw [h]; simp
  have hb' : b' ∈ ({a, b, c} : Finset ℕ) := by rw [h]; simp
  have hc' : c' ∈ ({a, b, c} : Finset ℕ) := by rw [h]; simp
  simp only [Finset.mem_insert, Finset.mem_singleton] at ha hb hc ha' hb' hc'
  omega

end OppAux

namespace DenseSetting

open OppAux

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
  {ι : Type*} [Fintype ι] (S : DenseSetting G ι)

theorem oa_u0_ne_zero (l : ℕ) : S.u0 l ≠ 0 := by
  intro h; have := S.norm_u0 l; rw [h, norm_zero] at this; exact zero_ne_one this

/-- Along steps of constant sign the direction rotates by a power. -/
theorem oa_u0_of_const {i j : ℕ} (hij : i ≤ j) {s : ℝ} (hs : ∀ k, i ≤ k → k < j → S.σ k = s) :
    S.u0 j = S.u0 i * stepRot s ^ (j - i) := by
  induction j, hij using Nat.le_induction with
  | base => simp
  | succ j hij ih =>
    rw [S.u0_succ, ih (fun k hk1 hk2 => hs k hk1 (by omega)), hs j hij (by omega),
      Nat.succ_sub hij, pow_succ, mul_assoc]
    rfl

theorem oa_σ_sq (k : ℕ) : S.σ k * S.σ k = 1 := by
  rcases S.σ_cases k with h | h <;> rw [h] <;> norm_num

theorem oa_σ_ne_zero (k : ℕ) : S.σ k ≠ 0 := by
  rcases S.σ_cases k with h | h <;> rw [h] <;> norm_num

theorem oa_isUniform_of_le {i j : ℕ} (h : j ≤ i + 1) : S.IsUniform i j := by
  intro k hk1 hk2; have : k = i := by omega
  rw [this]

theorem oa_rotLoad_add (x : ι → ℝ) (W W' : V → ℂ) :
    S.rotLoad x (W + W') = S.rotLoad x W + S.rotLoad x W' := by
  funext v; simp [rotLoad, mul_add]

theorem oa_rotLoad_smul (x : ι → ℝ) (c : ℝ) (W : V → ℂ) :
    S.rotLoad x (c • W) = c • S.rotLoad x W := by
  funext v; simp only [rotLoad, Pi.smul_apply, Complex.real_smul]; ring

theorem oa_rotLoad_sum {κ : Type*} (x : ι → ℝ) (s : Finset κ) (W : κ → V → ℂ) :
    S.rotLoad x (∑ k ∈ s, W k) = ∑ k ∈ s, S.rotLoad x (W k) := by
  funext v; simp [rotLoad, Finset.sum_apply, Finset.mul_sum]

theorem oa_rotLoad_single (x : ι → ℝ) (y : V) (w : ℂ) :
    S.rotLoad x (single y w) = single y (rot (x S.φ) * w) := by
  funext v; by_cases h : v = y
  · subst h; simp [rotLoad, single]
  · simp [rotLoad, single, h]

/-- The weights of coincident pairs, summed against `f`. -/
theorem oa_sum_weight01 (f : ℕ → ℝ) {i j : ℕ} (hij : i + 1 ≤ j) :
    ∑ k ∈ Icc i j, S.weight 0 1 i j k * f k =
      -(1 / 2) * ∑ k ∈ Ico i j, S.σ k * (f k + f (k + 1)) := by
  induction j, hij using Nat.le_induction with
  | base =>
    have h1 : Icc i (i + 1) = {i, i + 1} := by
      ext k; simp only [Finset.mem_Icc, Finset.mem_insert, Finset.mem_singleton]; omega
    rw [h1, Finset.sum_pair (by omega), Nat.Ico_succ_singleton, Finset.sum_singleton]
    simp [weight]; ring
  | succ j hij ih =>
    rw [Finset.sum_Icc_succ_top (by omega), Finset.sum_Ico_succ_top (by omega)]
    have hpt : ∀ k ∈ Icc i j, S.weight 0 1 i (j + 1) k * f k =
        S.weight 0 1 i j k * f k - (if k = j then S.σ j / 2 * f k else 0) := by
      intro k hk
      rw [Finset.mem_Icc] at hk
      rcases (show k = i ∨ (i < k ∧ k < j) ∨ k = j by omega) with h | ⟨h1, h2⟩ | h
      · have : k ≠ j := by omega
        simp [weight, h, (show ¬ i = j by omega)]
      · simp [weight, h1.ne', h2.ne, h1, h2, (show k < j + 1 by omega),
          (show k ≠ j + 1 by omega)]
      · subst h
        simp [weight, (show k ≠ i by omega), (show i < k by omega)]; ring
    rw [Finset.sum_congr rfl hpt, Finset.sum_sub_distrib, ih, Finset.sum_ite_eq']
    simp only [Finset.mem_Icc, (show i ≤ j by omega), le_refl, and_self, ite_true]
    simp [weight, (show j + 1 ≠ i by omega)]
    ring

/-- `Σ σ_k E_k + Σ c_k X_k = -(√3/2)(Y_i - Y_j)` with the weights of coincident pairs, for every
velocity vector (the identity (29) with `κ = 0`, `τ = 1`, for any `i < j`). -/
theorem oa_identity01 {i j : ℕ} (hij : i < j) (x : ι → ℝ) (q : V → ℂ) :
    ∑ k ∈ Ico i j, S.σ k * S.E x q k + ∑ k ∈ Icc i j, S.weight 0 1 i j k * S.X x q k =
      -(Real.sqrt 3 / 2) * (S.Y x q i - S.Y x q j) := by
  rw [S.oa_sum_weight01 _ hij]
  have hpt : ∀ k ∈ Ico i j, S.σ k * S.E x q k =
      S.σ k * (S.X x q k + S.X x q (k + 1)) / 2 -
        Real.sqrt 3 / 2 * (S.Y x q k - S.Y x q (k + 1)) := by
    intro k _
    rw [S.E_eq]
    linear_combination (-(Real.sqrt 3 / 2) * (S.Y x q k - S.Y x q (k + 1))) * S.oa_σ_sq k
  rw [Finset.sum_congr rfl hpt, Finset.sum_sub_distrib, ← Finset.sum_div, ← Finset.mul_sum,
    sum_Ico_sub_succ (fun k => S.Y x q k) hij.le]
  ring

end DenseSetting

end FaithfulUnitDistance
