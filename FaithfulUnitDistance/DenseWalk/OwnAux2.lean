module

public import FaithfulUnitDistance.DenseWalk.OwnAux

@[expose] public section

/-!
# Proposition 7.6: the form on six positions of one sign

Along `Ω` all steps have one sign `s`; with `r = Im ζ = s √3 / 2` the recursion of `Y_l` reads
`Y_{l+1} = Y_l - (2r/3)(X_l + X_{l+1})` (`Y_Omega`). The polynomial `Gform` is the part of (ds:Phi)
that lives on `Ω`; `Phi_Omega` expresses `Φ_ij` through it. The values of `X_l`, `T_l` for an
anchor velocity `u_p w` at the offset `k` are `X_hex`, `T_hex`, in terms of the integer tables
`hexA`, `hexB` of `SixAux`.
-/

namespace FaithfulUnitDistance

namespace DenseSetting

open SimpleGraph Finset Complex Filter Topology
open scoped InnerProductSpace ComplexConjugate

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
  {ι : Type*} [Fintype ι] (S : DenseSetting G ι)

/-! ### The polynomial on `Ω` -/

/-- `Y` along six positions of one sign, from the value `y₀` at the first. -/
noncomputable def Yv (X : ℕ → ℝ) (r y₀ : ℝ) : ℕ → ℝ
  | 0 => y₀
  | k + 1 => Yv X r y₀ k - 2 * r / 3 * (X k + X (k + 1))

/-- The part of (ds:Phi) on `Ω` (without the weight `c`). -/
noncomputable def Gform (X T : ℕ → ℝ) (r y₀ : ℝ) : ℝ :=
  ∑ k ∈ range 6, (X k ^ 2 / 3 + 2 * Yv X r y₀ k * T k - T k ^ 2) -
    8 / 3 * ∑ k ∈ range 5, X k * X (k + 1)

theorem Yv_eq (X : ℕ → ℝ) (r y₀ : ℝ) (k : ℕ) : Yv X r y₀ k = y₀ + Yv X r 0 k := by
  induction k with
  | zero => simp [Yv]
  | succ k ih => simp only [Yv]; rw [ih]; ring

theorem Gform_eq (X T : ℕ → ℝ) (r y₀ : ℝ) :
    Gform X T r y₀ = Gform X T r 0 + 2 * y₀ * ∑ k ∈ range 6, T k := by
  simp only [Gform, Finset.sum_range_succ, Finset.sum_range_zero, Yv_eq X r y₀]
  ring

theorem Gform_of_sum_zero (X T : ℕ → ℝ) (r y₀ : ℝ) (h : ∑ k ∈ range 6, T k = 0) :
    Gform X T r y₀ = Gform X T r 0 := by
  rw [Gform_eq, h, mul_zero, add_zero]

/-! ### The step rotations -/

theorem stepRot_re (s : ℝ) : (s7_stepRot s).re = 1 / 2 := by
  unfold s7_stepRot; split_ifs
  · exact ω_re
  · rw [Complex.conj_re, ω_re]

theorem stepRot_im_eq {s : ℝ} (hs : s = 1 ∨ s = -1) : (s7_stepRot s).im = s * Real.sqrt 3 / 2 := by
  rcases hs with rfl | rfl
  · simp only [s7_stepRot, ite_true]; rw [ω_im]; ring
  · have : ((-1 : ℝ) = 1) = False := by norm_num
    simp only [s7_stepRot, this, ite_false]; rw [Complex.conj_im, ω_im]; ring

theorem stepRot_im_sq {s : ℝ} (hs : s = 1 ∨ s = -1) : (s7_stepRot s).im ^ 2 = 3 / 4 := by
  rw [stepRot_im_eq hs]
  have h3 := sqrt3_sq
  rcases hs with rfl | rfl <;> nlinarith [h3]

theorem div_sqrt3 {s : ℝ} (hs : s = 1 ∨ s = -1) : s / Real.sqrt 3 = 2 * (s7_stepRot s).im / 3 := by
  rw [stepRot_im_eq hs]
  have h3 : Real.sqrt 3 ≠ 0 := by positivity
  have h3' := sqrt3_sq
  field_simp
  linear_combination (-s) * h3'

theorem stepRot_pow_re (s : ℝ) {k : ℕ} (hk : k < 6) :
    (s7_stepRot s ^ k).re = (hexA k : ℝ) + (hexB k : ℝ) / 2 := by
  rw [hex_pow (stepRot_sq s) hk]
  simp [stepRot_re]
  ring

theorem stepRot_pow_im (s : ℝ) {k : ℕ} (hk : k < 6) :
    (s7_stepRot s ^ k).im = (hexB k : ℝ) * (s7_stepRot s).im := by
  rw [hex_pow (stepRot_sq s) hk]
  simp

/-! ### Inner products -/

theorem inner_unit_mul {u : ℂ} (hu : ‖u‖ = 1) (z w : ℂ) : ⟪u * z, u * w⟫_ℝ = ⟪z, w⟫_ℝ := by
  rw [Complex.inner, Complex.inner, map_mul]
  have h : u * conj u = 1 := by
    rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, hu]; simp
  congr 1
  linear_combination (w * conj z) * h

theorem inner_eq_re_im (z w : ℂ) : ⟪z, w⟫_ℝ = z.re * w.re + z.im * w.im := by
  rw [Complex.inner]
  simp [Complex.mul_re]
  ring

/-- `X` at the offset `k` for the anchor velocity `u_p w`. -/
theorem X_hex {p n : ℕ} (hunif : ∀ k, p ≤ k → k < p + n → S.σ k = S.σ p) {k : ℕ} (hkn : k ≤ n)
    (hk : k < 6) (w : ℂ) :
    ⟪S.u0 (p + k), S.u0 p * w⟫_ℝ =
      ((hexA k : ℝ) + (hexB k : ℝ) / 2) * w.re + (hexB k : ℝ) * (s7_stepRot (S.σ p)).im * w.im := by
  rw [S.u0_add hunif k hkn, inner_unit_mul (S.norm_u0 p), inner_eq_re_im,
    stepRot_pow_re _ hk, stepRot_pow_im _ hk]

/-- `T` at the offset `k` for the anchor velocity `u_p w`. -/
theorem T_hex {p n : ℕ} (hunif : ∀ k, p ≤ k → k < p + n → S.σ k = S.σ p) {k : ℕ} (hkn : k ≤ n)
    (hk : k < 6) (w : ℂ) :
    ⟪Complex.I * S.u0 (p + k), S.u0 p * w⟫_ℝ =
      -((hexB k : ℝ) * (s7_stepRot (S.σ p)).im) * w.re + ((hexA k : ℝ) + (hexB k : ℝ) / 2) * w.im := by
  rw [S.u0_add hunif k hkn, mul_left_comm, inner_unit_mul (S.norm_u0 p), inner_eq_re_im]
  simp only [Complex.mul_re, Complex.mul_im, Complex.I_re, Complex.I_im, zero_mul, one_mul,
    zero_sub, zero_add]
  rw [stepRot_pow_re _ hk, stepRot_pow_im _ hk]

/-! ### `Y` and `Φ` along `Ω` -/

theorem Y_Omega {x : ι → ℝ} {q : V → ℂ} (hq : q ∈ flexSpace G (S.p0 x)) {p : ℕ}
    (hp : p + 5 ≤ S.m) {s : ℝ} (hs : s = 1 ∨ s = -1)
    (hσ : ∀ k, p ≤ k → k < p + 5 → S.σ k = s) :
    ∀ k ≤ 5, S.Y x q (p + k) = Yv (fun k => S.X x q (p + k)) (s7_stepRot s).im (S.Y x q p) k := by
  intro k hk
  induction k with
  | zero => simp [Yv]
  | succ k ih =>
    rw [← add_assoc, S.Y_succ hq (by omega), ih (by omega), hσ (p + k) (by omega) (by omega)]
    show _ = Yv (fun k => S.X x q (p + k)) (s7_stepRot s).im (S.Y x q p) k -
      2 * (s7_stepRot s).im / 3 * (S.X x q (p + k) + S.X x q (p + (k + 1)))
    rw [← add_assoc, mul_div_right_comm, div_sqrt3 hs]

theorem Phi_Omega {i j p : ℕ} {α β : ℝ} {out : Finset ℕ} {x : ι → ℝ} {q : V → ℂ}
    (hq : q ∈ flexSpace G (S.p0 x))
    (hpart : S.partSet i j = Icc p (p + 5) ∪ out) (hdisj : Disjoint (Icc p (p + 5)) out)
    (hpi : i ≤ p) (hpj : p + 5 ≤ j) (hp : p + 5 ≤ S.m) {s : ℝ} (hs : s = 1 ∨ s = -1)
    (hσ : ∀ k, p ≤ k → k < p + 5 → S.σ k = s) {c : ℝ}
    (hcΩ : ∀ l ∈ Icc p (p + 5), S.c i j l = c ∨ (S.X x q l = 0 ∧ S.T x q l = 0))
    (hτ : S.τ i j * s = -c)
    (hout : ∀ l ∈ out, S.X x q l = 0 ∧ S.T x q l = 0)
    (hXX : ∀ l ∈ Ico i j, l ∉ Ico p (p + 5) → S.X x q l * S.X x q (l + 1) = 0) :
    S.Phi i j α β x q =
      c * Gform (fun k => S.X x q (p + k)) (fun k => S.T x q (p + k)) (s7_stepRot s).im (S.Y x q p) -
      8 / 3 * S.κ i j * S.X x q i * S.X x q j +
      (α * (S.T x q 0 - S.T0' x q) * (S.T x q 0 + S.T0' x q - 2 * S.Y x q 0) +
        β * (S.T x q S.m - S.Tm' x q) * (S.T x q S.m + S.Tm' x q - 2 * S.Y x q S.m)) := by
  rw [S.Phi_local x q hpart hdisj hpi hpj hcΩ (fun l h1 h2 => by rw [hσ l h1 h2]; exact hτ)
    hout hXX]
  have hY := S.Y_Omega hq hp hs hσ
  unfold Gform
  have e1 : ∑ k ∈ range 6, (S.X x q (p + k) ^ 2 / 3 + 2 * S.Y x q (p + k) * S.T x q (p + k) -
      S.T x q (p + k) ^ 2) =
      ∑ k ∈ range 6, (S.X x q (p + k) ^ 2 / 3 + 2 * Yv (fun k => S.X x q (p + k))
        (s7_stepRot s).im (S.Y x q p) k * S.T x q (p + k) - S.T x q (p + k) ^ 2) := by
    refine Finset.sum_congr rfl (fun k hk => ?_)
    rw [hY k (by have := Finset.mem_range.1 hk; omega)]
  have e2 : ∑ k ∈ range 5, S.X x q (p + k) * S.X x q (p + k + 1) =
      ∑ k ∈ range 5, S.X x q (p + k) * S.X x q (p + (k + 1)) := by
    refine Finset.sum_congr rfl (fun k _ => ?_)
    rw [← add_assoc]
  rw [e1, e2]
  ring

end DenseSetting

end FaithfulUnitDistance
