module

public import FaithfulUnitDistance.DenseWalk.Six

@[expose] public section

/-!
# Auxiliary facts for Proposition 7.6

* Rotations preserve the real inner product (`inner_rot`).
* Flexes with prescribed velocities of saturated anchors of `A_P` (`exists_flex`), and the values
  `X_l`, `T_l`, `T₀'`, `Tₘ'` of such a flex in terms of the anchor velocities at phase `0`
  (`X_flex`, `T_flex`, `T0'_flex`, `Tm'_flex`); the recursion of `Y_l` along `P` (`Y_succ`).
* The form `Φ_ij` when only the positions of `Ω` carry anchor motion (`Phi_local`), the first step
  of (ds:Phi) in the proof of Proposition 7.6.
-/

namespace FaithfulUnitDistance

namespace DenseSetting

open SimpleGraph Finset Complex Filter Topology
open scoped InnerProductSpace ComplexConjugate

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
  {ι : Type*} [Fintype ι] (S : DenseSetting G ι)

/-! ### Rotations -/

theorem rot_mul_conj (θ : ℝ) : rot θ * conj (rot θ) = 1 := by
  rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, rot, Complex.norm_exp_ofReal_mul_I]
  simp

theorem inner_rot (θ : ℝ) (z w : ℂ) : ⟪rot θ * z, rot θ * w⟫_ℝ = ⟪z, w⟫_ℝ := by
  rw [Complex.inner, Complex.inner, map_mul]
  have := rot_mul_conj θ
  congr 1
  linear_combination (w * conj z) * this

/-! ### Flexes with prescribed velocities of saturated anchors -/

/-- A copy of `mem_K_of_saturated` (proved here so that the flexes can be built before
`Own.lean`). -/
theorem mem_K_of_saturated' {x : ι → ℝ} (hx : S.LoadExtAt x) {ξ : V → ℂ}
    (hξ : ∀ v, ξ v ≠ 0 → v ∈ S.AP ∧ S.IsSaturated v)
    (h0 : ⟪S.u x 0, ξ S.a - ξ S.a'⟫_ℝ = 0) (hm : ⟪S.u x S.m, ξ S.b - ξ S.b'⟫_ℝ = 0) :
    ξ ∈ S.K x := by
  have hAo : ∀ v, v ∉ S.Ao → ξ v = 0 := by
    intro v hv; by_contra hne; exact hv (S.AP_subset_Ao (hξ v hne).1)
  have key : ∀ t ∈ Tset G S.A, ∀ y ∈ N G S.A t, ∀ z ∈ N G S.A t,
      ⟪S.p0 x t, ξ y - ξ z⟫_ℝ = 0 := by
    intro t ht y hy z hz
    by_cases hyz : ξ y - ξ z = 0
    · rw [hyz, inner_zero_right]
    have hw : ∃ w ∈ N G S.A t, ξ w ≠ 0 := by
      by_contra hno
      have hno' : ∀ w ∈ N G S.A t, ξ w = 0 := fun w hw => by
        by_contra hw'; exact hno ⟨w, hw, hw'⟩
      exact hyz (by rw [hno' y hy, hno' z hz, sub_self])
    obtain ⟨w, hw, hξw⟩ := hw
    have hadj : G.Adj w t := by
      have := (Finset.mem_filter.1 hw).1
      exact ((G.mem_neighborFinset t w).1 this).symm
    obtain ⟨l, hl, rfl⟩ := (hξ w hξw).2 t hadj
    rcases (S.s_mem_Tset_iff hl).1 ht with rfl | rfl
    · rw [S.N_zero] at hy hz
      rw [S.p0_s x hl]
      simp only [Finset.mem_insert, Finset.mem_singleton] at hy hz
      rcases hy with rfl | rfl <;> rcases hz with rfl | rfl
      · simp
      · exact h0
      · rw [← neg_sub, inner_neg_right, h0, neg_zero]
      · simp
    · rw [S.N_last] at hy hz
      rw [S.p0_s x hl]
      simp only [Finset.mem_insert, Finset.mem_singleton] at hy hz
      rcases hy with rfl | rfl <;> rcases hz with rfl | rfl
      · simp
      · exact hm
      · rw [← neg_sub, inner_neg_right, hm, neg_zero]
      · simp
  have := hx 0 (Submodule.zero_mem _) ξ hAo key
  rwa [zero_add] at this

/-- A flex whose anchor velocities are `rot φ · U` for velocities `U` (at phase `0`) of saturated
anchors of `A_P` on which the rows vanish, with a prescribed tangential velocity `Y₀`. -/
theorem exists_flex {x : ι → ℝ} (hx : S.ExtendsAt x) (hx' : S.LoadExtAt x) {U : V → ℂ}
    (hU : ∀ v, U v ≠ 0 → v ∈ S.AP ∧ S.IsSaturated v)
    (h0 : ⟪S.u0 0, U S.a - U S.a'⟫_ℝ = 0) (hm : ⟪S.u0 S.m, U S.b - U S.b'⟫_ℝ = 0) (η : ℝ) :
    ∃ q ∈ flexSpace G (S.p0 x), (∀ v ∈ S.Ao, q v = rot (x S.φ) * U v) ∧ S.Y x q 0 = η := by
  have hξ : ∀ v, rot (x S.φ) * U v ≠ 0 → v ∈ S.AP ∧ S.IsSaturated v := fun v hv =>
    hU v (fun h => hv (by rw [h, mul_zero]))
  have hK := S.mem_K_of_saturated' hx' (ξ := fun v => rot (x S.φ) * U v) hξ
    (by show ⟪rot (x S.φ) * S.u0 0, rot (x S.φ) * U S.a - rot (x S.φ) * U S.a'⟫_ℝ = 0
        rw [← mul_sub, inner_rot]; exact h0)
    (by show ⟪rot (x S.φ) * S.u0 S.m, rot (x S.φ) * U S.b - rot (x S.φ) * U S.b'⟫_ℝ = 0
        rw [← mul_sub, inner_rot]; exact hm)
  obtain ⟨q, hq, hqU, hqY⟩ := hx _ hK η
  refine ⟨q, hq, hqU, ?_⟩
  unfold Y
  rw [← S.p0_s x (Nat.zero_le _)]
  exact hqY

theorem X_flex {x : ι → ℝ} {q : V → ℂ} (hq : q ∈ flexSpace G (S.p0 x)) {U : V → ℂ}
    (hqU : ∀ v ∈ S.Ao, q v = rot (x S.φ) * U v) {l : ℕ} (hl : l ≤ S.m) {y : V}
    (hy : y ∈ N G S.A (S.s l)) : S.X x q l = ⟪S.u0 l, U y⟫_ℝ := by
  rw [S.flex_spoke x hq hl hy, hqU y (S.N_subset l hl hy)]
  exact inner_rot _ _ _

theorem X_flex_anc {x : ι → ℝ} {q : V → ℂ} (hq : q ∈ flexSpace G (S.p0 x)) {U : V → ℂ}
    (hqU : ∀ v ∈ S.Ao, q v = rot (x S.φ) * U v) {l : ℕ} (hl : l ≤ S.m) :
    S.X x q l = ⟪S.u0 l, U (S.anc l)⟫_ℝ := S.X_flex hq hqU hl (S.anc_mem_N hl)

theorem T_flex {x : ι → ℝ} {q : V → ℂ} {U : V → ℂ}
    (hqU : ∀ v ∈ S.Ao, q v = rot (x S.φ) * U v) {l : ℕ} (hl : l ≤ S.m) :
    S.T x q l = ⟪Complex.I * S.u0 l, U (S.anc l)⟫_ℝ := by
  unfold T
  rw [hqU _ (S.anc_mem_Ao hl)]
  show ⟪Complex.I * (rot (x S.φ) * S.u0 l), rot (x S.φ) * U (S.anc l)⟫_ℝ = _
  rw [mul_left_comm]
  exact inner_rot _ _ _

theorem T0'_flex {x : ι → ℝ} {q : V → ℂ} {U : V → ℂ}
    (hqU : ∀ v ∈ S.Ao, q v = rot (x S.φ) * U v) :
    S.T0' x q = ⟪Complex.I * S.u0 0, U S.a'⟫_ℝ := by
  unfold T0'
  have ha' : S.a' ∈ S.Ao := S.N_subset 0 (Nat.zero_le _) (by rw [S.N_zero]; simp)
  rw [hqU _ ha']
  show ⟪Complex.I * (rot (x S.φ) * S.u0 0), rot (x S.φ) * U S.a'⟫_ℝ = _
  rw [mul_left_comm]
  exact inner_rot _ _ _

theorem Tm'_flex {x : ι → ℝ} {q : V → ℂ} {U : V → ℂ}
    (hqU : ∀ v ∈ S.Ao, q v = rot (x S.φ) * U v) :
    S.Tm' x q = ⟪Complex.I * S.u0 S.m, U S.b'⟫_ℝ := by
  unfold Tm'
  have hb' : S.b' ∈ S.Ao := S.N_subset S.m le_rfl (by rw [S.N_last]; simp)
  rw [hqU _ hb']
  show ⟪Complex.I * (rot (x S.φ) * S.u0 S.m), rot (x S.φ) * U S.b'⟫_ℝ = _
  rw [mul_left_comm]
  exact inner_rot _ _ _

/-- The recursion of `Y_l` along `P` (from (6)). -/
theorem Y_succ {x : ι → ℝ} {q : V → ℂ} (hq : q ∈ flexSpace G (S.p0 x)) {l : ℕ} (hl : l < S.m) :
    S.Y x q (l + 1) = S.Y x q l - S.σ l * (S.X x q l + S.X x q (l + 1)) / Real.sqrt 3 := by
  have h := S.flex_path x hq hl
  have h3 : Real.sqrt 3 ≠ 0 := by positivity
  rcases S.σ_cases l with hs | hs <;> rw [hs] at h ⊢ <;> field_simp <;> linarith

/-! ### The form `Φ_ij` localized at `Ω` -/

theorem sum_Icc_eq_sum_range {M : Type*} [AddCommMonoid M] (f : ℕ → M) (p n : ℕ) :
    ∑ l ∈ Icc p (p + n), f l = ∑ k ∈ range (n + 1), f (p + k) := by
  symm
  refine Finset.sum_nbij' (fun k => p + k) (fun l => l - p) ?_ ?_ ?_ ?_ ?_
  · intro k hk
    have := Finset.mem_range.1 hk
    exact Finset.mem_Icc.2 ⟨by omega, by omega⟩
  · intro l hl
    have := Finset.mem_Icc.1 hl
    exact Finset.mem_range.2 (by omega)
  · intro k _; simp
  · intro l hl
    have := Finset.mem_Icc.1 hl
    omega
  · intro k _; rfl

/-- The form `Φ_ij` when the anchor motion is visible only at the positions of `Ω`. -/
theorem Phi_local {i j p : ℕ} {α β : ℝ} {out : Finset ℕ} (x : ι → ℝ) (q : V → ℂ)
    (hpart : S.partSet i j = Icc p (p + 5) ∪ out) (hdisj : Disjoint (Icc p (p + 5)) out)
    (hpi : i ≤ p) (hpj : p + 5 ≤ j) {c : ℝ}
    (hcΩ : ∀ l ∈ Icc p (p + 5), S.c i j l = c ∨ (S.X x q l = 0 ∧ S.T x q l = 0))
    (hτ : ∀ l, p ≤ l → l < p + 5 → S.τ i j * S.σ l = -c)
    (hout : ∀ l ∈ out, S.X x q l = 0 ∧ S.T x q l = 0)
    (hXX : ∀ l ∈ Ico i j, l ∉ Ico p (p + 5) → S.X x q l * S.X x q (l + 1) = 0) :
    S.Phi i j α β x q =
      c * ∑ k ∈ range 6, (S.X x q (p + k) ^ 2 / 3 +
        2 * S.Y x q (p + k) * S.T x q (p + k) - S.T x q (p + k) ^ 2) -
      8 / 3 * c * ∑ k ∈ range 5, S.X x q (p + k) * S.X x q (p + k + 1) -
      8 / 3 * S.κ i j * S.X x q i * S.X x q j +
      (α * (S.T x q 0 - S.T0' x q) * (S.T x q 0 + S.T0' x q - 2 * S.Y x q 0) +
        β * (S.T x q S.m - S.Tm' x q) * (S.T x q S.m + S.Tm' x q - 2 * S.Y x q S.m)) := by
  unfold Phi PhiGen
  have h1 : ∑ l ∈ Icc i j, S.weight (S.κ i j) (S.τ i j) i j l *
      (S.X x q l ^ 2 / 3 + 2 * S.Y x q l * S.T x q l - S.T x q l ^ 2) =
      c * ∑ k ∈ range 6, (S.X x q (p + k) ^ 2 / 3 +
        2 * S.Y x q (p + k) * S.T x q (p + k) - S.T x q (p + k) ^ 2) := by
    change ∑ l ∈ Icc i j, S.c i j l *
      (S.X x q l ^ 2 / 3 + 2 * S.Y x q l * S.T x q l - S.T x q l ^ 2) = _
    have hsub : S.partSet i j ⊆ Icc i j := fun l hl => Finset.mem_Icc.2 (S.mem_partSet.1 hl).1
    rw [← Finset.sum_subset hsub (fun l hl hlP => by
      have : S.c i j l = 0 := by
        by_contra hc; exact hlP (S.mem_partSet.2 ⟨Finset.mem_Icc.1 hl, hc⟩)
      rw [this, zero_mul])]
    rw [hpart, Finset.sum_union hdisj,
      Finset.sum_eq_zero (s := out) (fun l hl => by
        obtain ⟨e1, e2⟩ := hout l hl
        rw [e1, e2]; ring), add_zero,
      Finset.sum_congr rfl (fun l hl => by
        rcases hcΩ l hl with e | ⟨e1, e2⟩
        · rw [e]
        · rw [e1, e2]; ring), ← Finset.mul_sum,
      sum_Icc_eq_sum_range (fun l => S.X x q l ^ 2 / 3 + 2 * S.Y x q l * S.T x q l -
        S.T x q l ^ 2) p 5]
  have h2 : S.τ i j * ∑ l ∈ Ico i j, S.σ l * S.X x q l * S.X x q (l + 1) =
      -c * ∑ k ∈ range 5, S.X x q (p + k) * S.X x q (p + k + 1) := by
    rw [Finset.mul_sum]
    have hsub : Ico p (p + 5) ⊆ Ico i j := fun l hl => by
      have := Finset.mem_Ico.1 hl; exact Finset.mem_Ico.2 ⟨by omega, by omega⟩
    rw [← Finset.sum_subset hsub (fun l hl hlP => by
      rw [mul_assoc (S.σ l), hXX l hl hlP, mul_zero, mul_zero])]
    rw [Finset.sum_Ico_eq_sum_range, Nat.add_sub_cancel_left, Finset.mul_sum]
    refine Finset.sum_congr rfl (fun k hk => ?_)
    have hk' := Finset.mem_range.1 hk
    have := hτ (p + k) (by omega) (by omega)
    linear_combination (S.X x q (p + k) * S.X x q (p + k + 1)) * this
  rw [h1, h2]
  ring

end DenseSetting

end FaithfulUnitDistance
