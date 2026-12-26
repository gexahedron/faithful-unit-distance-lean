module

public import FaithfulUnitDistance.Collapsed.Defs
public import FaithfulUnitDistance.Anchors.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Analysis.SpecialFunctions.Complex.Circle

@[expose] public section

/-!
# Basic facts on the collapsed configuration

* The rotation `ω`: `ω = 1/2 + (√3/2) i`, `|ω| = 1`, `ω⁶ = 1`, `1 - ω = conj ω`, `ω² = ω - 1`.
* Components of `G - A`: adjacent sites lie in one component; the component of an isolate is the
  isolate; two distinct elements of `T` in one component are mates.
* Hexagon walks: the sixth power of the base direction is constant on a component; the ratio of
  the directions of two mates is a sixth root of unity different from `±1`.
* The "cross product" `cross z w = Im (conj z * w)` and the fact that two real multiples of
  non-parallel vectors that cancel are zero.
-/

namespace FaithfulUnitDistance

open SimpleGraph Finset Complex
open scoped InnerProductSpace ComplexConjugate

/-! ## The rotation `ω` -/

theorem ω_re : ω.re = 1 / 2 := by
  rw [ω, Complex.exp_ofReal_mul_I_re, Real.cos_pi_div_three]

theorem ω_im : ω.im = Real.sqrt 3 / 2 := by
  rw [ω, Complex.exp_ofReal_mul_I_im, Real.sin_pi_div_three]

theorem sqrt3_sq : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)

theorem sqrt3_pos : 0 < Real.sqrt 3 := Real.sqrt_pos.2 (by norm_num)

theorem norm_ω : ‖ω‖ = 1 := by
  rw [ω]; exact Complex.norm_exp_ofReal_mul_I _

theorem ω_pow_six : ω ^ 6 = 1 := by
  rw [ω, ← Complex.exp_nat_mul]
  have : ((6 : ℕ) : ℂ) * (↑(Real.pi / 3) * Complex.I) = 2 * Real.pi * Complex.I := by
    push_cast; ring
  rw [this, Complex.exp_two_pi_mul_I]

theorem conj_ω_pow_six : conj ω ^ 6 = 1 := by
  rw [← map_pow, ω_pow_six, map_one]

theorem conj_ω_ne_ω : conj ω ≠ ω := by
  intro h
  have := congrArg Complex.im h
  rw [Complex.conj_im, ω_im] at this
  have := sqrt3_pos
  linarith

theorem one_sub_ω : 1 - ω = conj ω := by
  apply Complex.ext <;> simp [ω_re, ω_im] <;> norm_num

theorem ω_sq : ω ^ 2 = ω - 1 := by
  apply Complex.ext
  · simp [sq, Complex.mul_re, ω_re, ω_im]; nlinarith [sqrt3_sq]
  · simp [sq, Complex.mul_im, ω_re, ω_im]; ring

theorem ω_mul_conj : ω * conj ω = 1 := by
  rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, norm_ω]; simp

theorem norm_one_sub_ω : ‖1 - ω‖ = 1 := by
  rw [one_sub_ω, Complex.norm_conj, norm_ω]

theorem norm_one_sub_conj_ω : ‖1 - conj ω‖ = 1 := by
  rw [← map_one (starRingEnd ℂ), ← map_sub, Complex.norm_conj, norm_one_sub_ω]

/-! ## The cross product -/

/-- `cross z w = Im (conj z * w)`; for unit vectors it is the sine of the angle from `z` to `w`. -/
noncomputable def cross (z w : ℂ) : ℝ := (conj z * w).im

theorem cross_self (z : ℂ) : cross z z = 0 := by
  simp [cross, Complex.mul_im]; ring

theorem cross_swap (z w : ℂ) : cross w z = -cross z w := by
  simp [cross, Complex.mul_im]; ring

theorem cross_add_right (z w w' : ℂ) : cross z (w + w') = cross z w + cross z w' := by
  simp [cross, mul_add]

theorem cross_smul_right (z w : ℂ) (r : ℝ) : cross z (r • w) = r * cross z w := by
  simp [cross, Complex.mul_im]; ring

theorem cross_zero_right (z : ℂ) : cross z 0 = 0 := by simp [cross]

theorem cross_unit_mul (e z w : ℂ) (he : ‖e‖ = 1) : cross (e * z) (e * w) = cross z w := by
  have h : conj (e * z) * (e * w) = (conj e * e) * (conj z * w) := by
    rw [map_mul]; ring
  rw [cross, cross, h]
  have : conj e * e = 1 := by
    rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq, he]; simp
  rw [this, one_mul]

/-- Two real multiples of non-parallel vectors that cancel vanish. -/
theorem eq_zero_of_cross_ne_zero {z w : ℂ} (h : cross z w ≠ 0) {a b : ℝ}
    (hab : a • z + b • w = 0) : a = 0 ∧ b = 0 := by
  have h1 : cross z (a • z + b • w) = 0 := by rw [hab, cross_zero_right]
  rw [cross_add_right, cross_smul_right, cross_smul_right, cross_self, mul_zero, zero_add] at h1
  have hb : b = 0 := by
    rcases mul_eq_zero.1 h1 with h' | h'
    · exact h'
    · exact absurd h' h
  refine ⟨?_, hb⟩
  have h2 : cross w (a • z + b • w) = 0 := by rw [hab, cross_zero_right]
  rw [cross_add_right, cross_smul_right, cross_smul_right, cross_self, mul_zero, add_zero,
    cross_swap] at h2
  rcases mul_eq_zero.1 h2 with h' | h'
  · exact h'
  · exact absurd (neg_eq_zero.1 h') h

/-- A unit complex number that is not `±1` has non-zero imaginary part. -/
theorem im_ne_zero_of_norm_one {ρ : ℂ} (hn : ‖ρ‖ = 1) (h1 : ρ ≠ 1) (h2 : ρ ≠ -1) : ρ.im ≠ 0 := by
  intro him
  have hre : ρ.re ^ 2 = 1 := by
    have := Complex.sq_norm ρ
    rw [hn, Complex.normSq_apply, him] at this
    nlinarith
  have : ρ.re = 1 ∨ ρ.re = -1 := by
    have : (ρ.re - 1) * (ρ.re + 1) = 0 := by nlinarith
    rcases mul_eq_zero.1 this with h | h
    · left; linarith
    · right; linarith
  rcases this with h | h
  · exact h1 (Complex.ext (by simp [h]) (by simp [him]))
  · exact h2 (Complex.ext (by simp [h]) (by simp [him]))

/-- A sixth root of unity different from `±1` does not have square `±1`. -/
theorem sq_ne_of_pow_six {ρ : ℂ} (h6 : ρ ^ 6 = 1) (h1 : ρ ≠ 1) (h2 : ρ ≠ -1) :
    ρ ^ 2 ≠ 1 ∧ ρ ^ 2 ≠ -1 := by
  constructor
  · intro h
    have : (ρ - 1) * (ρ + 1) = 0 := by ring_nf; rw [h]; ring
    rcases mul_eq_zero.1 this with h' | h'
    · exact h1 (sub_eq_zero.1 h')
    · exact h2 (eq_neg_of_add_eq_zero_left h')
  · intro h
    have : ρ ^ 6 = (ρ ^ 2) ^ 3 := by ring
    rw [this, h] at h6
    norm_num at h6

/-! ## Components of `G - A` -/

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
  {A : Finset V}

theorem comp_eq_of_forest_adj {s s' : V} (h : (forestGraph G A).Adj s s') :
    comp G A s' = comp G A s :=
  (SimpleGraph.ConnectedComponent.eq.2 h.reachable).symm

theorem reachable_of_comp_eq {s s' : V} (h : comp G A s = comp G A s') :
    (forestGraph G A).Reachable s s' :=
  SimpleGraph.ConnectedComponent.exact h

theorem IsIsolate.eq_of_reachable {s s' : V} (hs : IsIsolate G A s)
    (h : (forestGraph G A).Reachable s s') : s' = s := by
  obtain ⟨p⟩ := h
  cases p with
  | nil => rfl
  | cons hadj _ =>
    exfalso
    have hd := hs.2
    rw [SimpleGraph.degree, Finset.card_eq_zero] at hd
    have : _ ∈ (forestGraph G A).neighborFinset s := (SimpleGraph.mem_neighborFinset _ _ _).2 hadj
    rw [hd] at this
    exact Finset.notMem_empty _ this

/-- Two distinct elements of `T` in one component of `G - A` are mates. -/
theorem areMates_of_comp_eq {t t' : V} (ht : InT G A t) (ht' : InT G A t') (hne : t ≠ t')
    (hc : comp G A t = comp G A t') : AreMates G A t t' := by
  have hr := reachable_of_comp_eq hc
  have h1 : (forestGraph G A).degree t = 1 := by
    rcases Nat.lt_or_ge ((forestGraph G A).degree t) 1 with h | h
    · exfalso
      exact hne (IsIsolate.eq_of_reachable ⟨ht.1, by omega⟩ hr).symm
    · exact le_antisymm ht.2 h
  have h2 : (forestGraph G A).degree t' = 1 := by
    rcases Nat.lt_or_ge ((forestGraph G A).degree t') 1 with h | h
    · exfalso
      exact hne (IsIsolate.eq_of_reachable ⟨ht'.1, by omega⟩ hr.symm)
    · exact le_antisymm ht'.2 h
  exact ⟨⟨ht.1, h1⟩, ⟨ht'.1, h2⟩, hne, hc⟩

theorem AreMates.inT_left {t t' : V} (h : AreMates G A t t') : InT G A t :=
  ⟨h.1.1, h.1.2.le⟩

theorem AreMates.inT_right {t t' : V} (h : AreMates G A t t') : InT G A t' :=
  ⟨h.2.1.1, h.2.1.2.le⟩

/-! ## Hexagon walks -/

namespace HexWalk

variable (W : HexWalk G A)

theorem u_ne_zero {s : V} (hs : s ∉ A) : W.u s ≠ 0 := by
  intro h; have := W.norm_u s hs; rw [h, norm_zero] at this; exact zero_ne_one this

theorem u_pow_six_of_reachable {s s' : V} (h : (forestGraph G A).Reachable s s') :
    W.u s' ^ 6 = W.u s ^ 6 := by
  obtain ⟨p⟩ := h
  induction p with
  | nil => rfl
  | cons hadj p ih =>
    rw [ih]
    rcases W.step _ _ hadj with h | h <;> rw [h, mul_pow]
    · rw [ω_pow_six, mul_one]
    · rw [conj_ω_pow_six, mul_one]

theorem norm_exp_phase (φ : Phase G A) (s : V) :
    ‖Complex.exp (↑(φ (comp G A s)) * Complex.I)‖ = 1 :=
  Complex.norm_exp_ofReal_mul_I _

theorem norm_dir (φ : Phase G A) {s : V} (hs : s ∉ A) : ‖W.dir φ s‖ = 1 := by
  rw [HexWalk.dir, norm_mul, norm_exp_phase, W.norm_u s hs, one_mul]

theorem dir_ne_zero (φ : Phase G A) {s : V} (hs : s ∉ A) : W.dir φ s ≠ 0 := by
  intro h; have := W.norm_dir φ hs; rw [h, norm_zero] at this; exact zero_ne_one this

/-- The ratio of the base directions of two mates. -/
theorem mate_ratio (hW : W.Nonparallel) {t t' : V} (h : AreMates G A t t') :
    (W.u t' / W.u t) ^ 6 = 1 ∧ W.u t' / W.u t ≠ 1 ∧ W.u t' / W.u t ≠ -1 ∧
      ‖W.u t' / W.u t‖ = 1 := by
  have h0 := W.u_ne_zero h.1.1
  have h0' := W.u_ne_zero h.2.1.1
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [div_pow, W.u_pow_six_of_reachable (reachable_of_comp_eq h.2.2.2), div_self
      (pow_ne_zero _ h0)]
  · intro h1; rw [div_eq_one_iff_eq h0] at h1; exact (hW t t' h).1 h1
  · intro h1; rw [div_eq_iff h0] at h1; exact (hW t t' h).2 (by rw [h1]; ring)
  · rw [norm_div, W.norm_u t h.1.1, W.norm_u t' h.2.1.1, div_one]

/-- Mates have non-parallel directions, for all phases. -/
theorem cross_dir_mates (hW : W.Nonparallel) (φ : Phase G A) {t t' : V}
    (h : AreMates G A t t') : cross (W.dir φ t) (W.dir φ t') ≠ 0 := by
  rw [HexWalk.dir, HexWalk.dir, h.2.2.2, cross_unit_mul _ _ _ (norm_exp_phase φ t')]
  obtain ⟨_, h1, h2, hn⟩ := W.mate_ratio hW h
  have h0 := W.u_ne_zero h.1.1
  have e : W.u t' = W.u t * (W.u t' / W.u t) := by field_simp
  rw [cross, e, ← mul_assoc, Complex.conj_mul', W.norm_u t h.1.1]
  simpa using im_ne_zero_of_norm_one hn h1 h2

end HexWalk

end FaithfulUnitDistance
