module

public import FaithfulUnitDistance.DenseWalk.Pairs

@[expose] public section

/-!
# Auxiliary facts for the second-order form (Section 6.3)

* Plane algebra: `⟪u, z⟫ = Re (conj u z)`, `⟪J u, z⟫ = Im (conj u z)`, `|z|² = X² + Y²` for a unit
  `u`, and the algebra behind (33)/(34) (`edge_algebra`): for `u' = u e` with
  `e = ½ + i s √3/2`, the form `(u - u')·(z - z')` and, on its kernel, `|z - z'|²`.
* The walk: `σ_l² = 1`, the step `u_{l+1} = u_l e_l`, the ratio of a unit pair, the signs of the
  steps inside a pair (`sign_eq`) and the interior weights (`weight_inner`).
* Indicators of edges and the multipliers (31) (`mult`, `sum_mult_mul`).
* The action of loads at phase `0` on velocity vectors (`loadForm`), and its vanishing on flexes
  for loads in `span(ρ₀, ρₘ)`.
* The summation identities behind (32) (`phi_algebra`).
* The velocity of a curve in `M_G` is a flex (`so_deriv_mem_flexSpace`).
-/

namespace FaithfulUnitDistance

namespace DenseSetting

open SimpleGraph Finset Complex Filter Topology
open scoped InnerProductSpace ComplexConjugate

/-! ### Plane algebra -/

theorem inner_eq_re (u z : ℂ) : ⟪u, z⟫_ℝ = (conj u * z).re := by
  rw [Complex.inner, mul_comm]

theorem inner_I_eq_im (u z : ℂ) : ⟪Complex.I * u, z⟫_ℝ = (conj u * z).im := by
  rw [Complex.inner]
  simp only [map_mul, Complex.conj_I, Complex.mul_re, Complex.mul_im, Complex.neg_re,
    Complex.neg_im, Complex.I_re, Complex.I_im, Complex.conj_re, Complex.conj_im]
  ring

theorem so_norm_sq_eq_inner_sq {u : ℂ} (hu : ‖u‖ = 1) (z : ℂ) :
    ‖z‖ ^ 2 = ⟪u, z⟫_ℝ ^ 2 + ⟪Complex.I * u, z⟫_ℝ ^ 2 := by
  have h1 : ‖z‖ = ‖conj u * z‖ := by rw [norm_mul, Complex.norm_conj, hu, one_mul]
  rw [h1, inner_eq_re, inner_I_eq_im, Complex.sq_norm, Complex.normSq_apply]
  ring

theorem inner_mul_right_eq (u ρ v : ℂ) :
    ⟪u * ρ, v⟫_ℝ = ρ.re * ⟪u, v⟫_ℝ + ρ.im * ⟪Complex.I * u, v⟫_ℝ := by
  rw [inner_eq_re (u * ρ), inner_eq_re u, inner_I_eq_im u, map_mul]
  simp only [Complex.mul_re, Complex.mul_im, Complex.conj_re, Complex.conj_im]
  ring

theorem inner_I_mul_right_eq (u ρ v : ℂ) :
    ⟪Complex.I * (u * ρ), v⟫_ℝ = ρ.re * ⟪Complex.I * u, v⟫_ℝ - ρ.im * ⟪u, v⟫_ℝ := by
  rw [inner_I_eq_im (u * ρ), inner_eq_re u, inner_I_eq_im u, map_mul]
  simp only [Complex.mul_re, Complex.mul_im, Complex.conj_re, Complex.conj_im]
  ring

theorem inner_self_I (u : ℂ) : ⟪u, Complex.I * u⟫_ℝ = 0 := by
  rw [inner_eq_re]
  simp only [Complex.mul_re, Complex.mul_im, Complex.conj_re, Complex.conj_im, Complex.I_re,
    Complex.I_im]
  ring

theorem inner_I_I {u : ℂ} (hu : ‖u‖ = 1) : ⟪Complex.I * u, Complex.I * u⟫_ℝ = 1 := by
  rw [real_inner_self_eq_norm_sq, norm_mul, Complex.norm_I, one_mul, hu, one_pow]

theorem sqrt3_ne_zero : Real.sqrt 3 ≠ 0 := sqrt3_pos.ne'

/-- **The algebra of (33) and (34).** Let `u` be a unit vector and `u' = u e` with
`e = ½ + i s √3/2`, `s = ±1`; put `X = u · z`, `Y = J u · z`, `X' = u' · z'`, `Y' = J u' · z'`.
Then `(u - u') · (z - z') = ½(X + X') - (√3/2) s (Y - Y')`, and if this vanishes,
`|z - z'|² = ½(Y² + Y'²) + ⅙(X² + X'²) - ⁸⁄₃ X X' + √3 s (X Y - X' Y')`. -/
theorem edge_algebra {u e z z' : ℂ} {s : ℝ} (hu : ‖u‖ = 1) (her : e.re = 1 / 2)
    (hei : e.im = s * Real.sqrt 3 / 2) (hs : s ^ 2 = 1) :
    ⟪u - u * e, z - z'⟫_ℝ = (⟪u, z⟫_ℝ + ⟪u * e, z'⟫_ℝ) / 2 -
        Real.sqrt 3 / 2 * s * (⟪Complex.I * u, z⟫_ℝ - ⟪Complex.I * (u * e), z'⟫_ℝ) ∧
      (⟪u, z⟫_ℝ + ⟪u * e, z'⟫_ℝ =
          s * Real.sqrt 3 * (⟪Complex.I * u, z⟫_ℝ - ⟪Complex.I * (u * e), z'⟫_ℝ) →
        ‖z - z'‖ ^ 2 = (⟪Complex.I * u, z⟫_ℝ ^ 2 + ⟪Complex.I * (u * e), z'⟫_ℝ ^ 2) / 2 +
          (⟪u, z⟫_ℝ ^ 2 + ⟪u * e, z'⟫_ℝ ^ 2) / 6 - 8 / 3 * ⟪u, z⟫_ℝ * ⟪u * e, z'⟫_ℝ +
          Real.sqrt 3 * s * (⟪u, z⟫_ℝ * ⟪Complex.I * u, z⟫_ℝ -
            ⟪u * e, z'⟫_ℝ * ⟪Complex.I * (u * e), z'⟫_ℝ)) := by
  have hr : Real.sqrt 3 ^ 2 = 3 := sqrt3_sq
  set W := conj u * z with hW
  set P := conj (u * e) * z' with hP
  have hee : e * conj e = 1 := by
    rw [Complex.mul_conj, Complex.normSq_apply, her, hei]
    have : (1 / 2 : ℝ) * (1 / 2) + s * Real.sqrt 3 / 2 * (s * Real.sqrt 3 / 2) = 1 := by
      linear_combination (3 / 4 : ℝ) * hs + s ^ 2 / 4 * hr
    rw [this, Complex.ofReal_one]
  have hz' : conj u * z' = e * P := by
    rw [hP, map_mul]
    linear_combination (-(conj u * z')) * hee
  have hX : ⟪u, z⟫_ℝ = W.re := inner_eq_re u z
  have hY : ⟪Complex.I * u, z⟫_ℝ = W.im := inner_I_eq_im u z
  have hX' : ⟪u * e, z'⟫_ℝ = P.re := inner_eq_re (u * e) z'
  have hY' : ⟪Complex.I * (u * e), z'⟫_ℝ = P.im := inner_I_eq_im (u * e) z'
  have hform : ⟪u - u * e, z - z'⟫_ℝ = ((1 - conj e) * (W - e * P)).re := by
    rw [inner_eq_re, ← hz', hW]
    congr 1
    simp only [map_sub, map_mul]
    ring
  have hnorm : ‖z - z'‖ ^ 2 = (W - e * P).re ^ 2 + (W - e * P).im ^ 2 := by
    have h1 : ‖z - z'‖ = ‖conj u * (z - z')‖ := by rw [norm_mul, Complex.norm_conj, hu, one_mul]
    rw [h1, mul_sub, hz', ← hW, Complex.sq_norm, Complex.normSq_apply]
    ring
  rw [hX, hY, hX', hY']
  constructor
  · rw [hform]
    simp only [Complex.mul_re, Complex.mul_im, Complex.sub_re, Complex.sub_im, Complex.one_re,
      Complex.one_im, Complex.conj_re, Complex.conj_im, her, hei]
    linear_combination (P.re * Real.sqrt 3 ^ 2 / 4) * hs + (P.re / 4) * hr
  · intro h
    rw [hnorm]
    simp only [Complex.mul_re, Complex.mul_im, Complex.sub_re, Complex.sub_im, her, hei]
    linear_combination (5 * W.re + 5 * P.re - Real.sqrt 3 * s * (W.im - P.im)) / 6 * h +
      Real.sqrt 3 ^ 2 * (3 * P.re ^ 2 - 2 * W.im ^ 2 + 4 * W.im * P.im + P.im ^ 2) / 12 * hs +
      (3 * P.re ^ 2 - 2 * W.im ^ 2 + 4 * W.im * P.im + P.im ^ 2) / 12 * hr

theorem norm_rot (θ : ℝ) : ‖rot θ‖ = 1 := by
  rw [rot]; exact Complex.norm_exp_ofReal_mul_I θ

/-- Unit vectors at distance one differ by a rotation through `±60°`. -/
theorem eq_mul_ω_or_conj {a b : ℂ} (ha : ‖a‖ = 1) (hb : ‖b‖ = 1) (hab : ‖a - b‖ = 1) :
    b = a * ω ∨ b = a * conj ω := by
  set z := conj a * b with hz
  have hb' : b = a * z := by
    rw [hz, ← mul_assoc, Complex.mul_conj, Complex.normSq_eq_norm_sq, ha]; simp
  have hzn : ‖z‖ = 1 := by rw [hz, norm_mul, Complex.norm_conj, ha, hb, one_mul]
  have h1z : ‖1 - z‖ = 1 := by
    have : a - b = a * (1 - z) := by rw [hb']; ring
    rw [this, norm_mul, ha, one_mul] at hab; exact hab
  have e1 : z.re ^ 2 + z.im ^ 2 = 1 := by
    have := congrArg (· ^ 2) hzn
    simp only [one_pow, Complex.sq_norm, Complex.normSq_apply] at this
    linear_combination this
  have e2 : (1 - z.re) ^ 2 + z.im ^ 2 = 1 := by
    have := congrArg (· ^ 2) h1z
    simp only [one_pow, Complex.sq_norm, Complex.normSq_apply, Complex.sub_re, Complex.sub_im,
      Complex.one_re, Complex.one_im] at this
    linear_combination this
  have hre : z.re = 1 / 2 := by linear_combination (e1 - e2) / 2
  have him : (z.im - Real.sqrt 3 / 2) * (z.im + Real.sqrt 3 / 2) = 0 := by
    linear_combination e1 - (z.re + 1 / 2) * hre - (1 / 4 : ℝ) * sqrt3_sq
  rcases mul_eq_zero.1 him with h | h
  · left
    rw [hb']; congr 1
    apply Complex.ext <;> simp [ω_re, ω_im, hre] <;> linarith
  · right
    rw [hb']; congr 1
    apply Complex.ext <;> simp [ω_re, ω_im, hre] <;> linarith

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
  {ι : Type*} [Fintype ι] (S : DenseSetting G ι)

/-! ### The walk -/

theorem so_σ_sq (l : ℕ) : S.σ l ^ 2 = 1 := by
  rcases S.σ_cases l with h | h <;> rw [h] <;> norm_num

theorem σ_ne_zero (l : ℕ) : S.σ l ≠ 0 := by
  rcases S.σ_cases l with h | h <;> rw [h] <;> norm_num

/-- The step `e_l` with `u_{l+1} = u_l e_l`. -/
noncomputable def step (l : ℕ) : ℂ := if S.σ l = 1 then ω else conj ω

theorem step_re (l : ℕ) : (S.step l).re = 1 / 2 := by
  unfold step; split_ifs
  · exact ω_re
  · rw [Complex.conj_re]; exact ω_re

theorem step_im (l : ℕ) : (S.step l).im = S.σ l * Real.sqrt 3 / 2 := by
  unfold step; split_ifs with h
  · rw [ω_im, h]; ring
  · have : S.σ l = -1 := (S.σ_cases l).resolve_left h
    rw [Complex.conj_im, ω_im, this]; ring

theorem so_u_succ (x : ι → ℝ) (l : ℕ) : S.u x (l + 1) = S.u x l * S.step l := by
  simp only [DenseSetting.u, S.u0_succ, step]
  ring

theorem u_def (x : ι → ℝ) (l : ℕ) : S.u x l = rot (x S.φ) * S.u0 l := rfl

theorem pairSign_cases (i j : ℕ) : S.pairSign i j = 1 ∨ S.pairSign i j = -1 := S.σ_cases _

theorem pairSign_sq (i j : ℕ) : S.pairSign i j ^ 2 = 1 := S.so_σ_sq _

theorem so_τ_cases (i j : ℕ) : S.τ i j = 1 ∨ S.τ i j = -1 := by
  unfold τ; split_ifs <;> simp

theorem τ_sq (i j : ℕ) : S.τ i j ^ 2 = 1 := by
  rcases S.so_τ_cases i j with h | h <;> rw [h] <;> norm_num

theorem τσ_ne_zero (i j : ℕ) : S.τ i j * S.pairSign i j ≠ 0 :=
  mul_ne_zero (by rcases S.so_τ_cases i j with h | h <;> rw [h] <;> norm_num)
    (by rcases S.pairSign_cases i j with h | h <;> rw [h] <;> norm_num)

theorem so_u0_ne_zero (l : ℕ) : S.u0 l ≠ 0 := by
  intro h; have := S.norm_u0 l; rw [h, norm_zero] at this; exact zero_ne_one this

theorem so_not_coincident_of_unit {i j : ℕ} (h : S.IsUnitPair i j) : ¬ S.IsCoincident i j := by
  intro hc; unfold IsUnitPair at h; unfold IsCoincident at hc
  rw [hc, sub_self, norm_zero] at h; exact zero_ne_one h

theorem so_κ_of_unit {i j : ℕ} (h : S.IsUnitPair i j) : S.κ i j = 1 := by
  unfold κ; exact ite_eq_right (S.so_not_coincident_of_unit h)

theorem so_κ_of_coincident {i j : ℕ} (h : S.IsCoincident i j) : S.κ i j = 0 := by
  unfold κ; exact ite_eq_left h

theorem u_eq_of_coincident (x : ι → ℝ) {i j : ℕ} (h : S.IsCoincident i j) :
    S.u x j = S.u x i := by
  simp only [DenseSetting.u]; unfold IsCoincident at h; rw [h]

theorem so_τ_of_coincident {i j : ℕ} (h : S.IsCoincident i j) : S.τ i j = 1 := by
  unfold τ; rw [ite_eq_right]
  intro h'
  unfold IsCoincident at h
  have : S.u0 i * 1 = S.u0 i * conj ω := by rw [mul_one, ← h', h]
  have := mul_left_cancel₀ (S.so_u0_ne_zero i) this
  have h2 := congrArg Complex.im this
  rw [Complex.one_im, Complex.conj_im, ω_im] at h2
  have := sqrt3_pos; linarith

/-- A unit pair: `u_j = u_i e` with `e = ½ + i τ √3/2`. -/
theorem unit_step {i j : ℕ} (h : S.IsUnitPair i j) :
    ∃ e : ℂ, S.u0 j = S.u0 i * e ∧ e.re = 1 / 2 ∧ e.im = S.τ i j * Real.sqrt 3 / 2 := by
  rcases eq_mul_ω_or_conj (S.norm_u0 i) (S.norm_u0 j) h with h1 | h1
  · refine ⟨ω, h1, ω_re, ?_⟩
    have : S.τ i j = 1 := by
      unfold τ; rw [ite_eq_right]
      intro h2
      rw [h1] at h2
      exact conj_ω_ne_ω (mul_left_cancel₀ (S.so_u0_ne_zero i) h2).symm
    rw [this, ω_im]; ring
  · refine ⟨conj ω, h1, by rw [Complex.conj_re, ω_re], ?_⟩
    have : S.τ i j = -1 := by unfold τ; rw [ite_eq_left h1]
    rw [this, Complex.conj_im, ω_im]; ring

theorem norm_u_sub_of_unit (x : ι → ℝ) {i j : ℕ} (h : S.IsUnitPair i j) :
    ‖S.u x i - S.u x j‖ = 1 := by
  simp only [DenseSetting.u]
  rw [← mul_sub, norm_mul, norm_rot, one_mul]; exact h

/-- The steps inside a pair `i < j` have the sign `σ` of the pair, except the step `0` of a pair
across the turn. -/
theorem sign_eq {i j : ℕ} (hij : i + 2 ≤ j) (hj : j ≤ S.m) {k : ℕ} (hik : i ≤ k) (hkj : k < j)
    (hk0 : k ≠ 0) : S.σ k = S.pairSign i j := by
  by_cases hU : S.IsUniform i j
  · have h1 := hU k hik hkj
    have h2 := hU (j - 1) (by omega) (by omega)
    unfold pairSign; rw [h1, h2]
  · obtain ⟨-, -, h3, -⟩ := S.not_isUniform hij hj hU
    exact h3 k (by omega) (by omega)

/-- Interior weights: `c_k = -τσ` for `i < k < j`, `k ≥ 2`. -/
theorem weight_inner {i j : ℕ} (hij : i + 2 ≤ j) (hj : j ≤ S.m) {k : ℕ} (hik : i < k)
    (hkj : k < j) (hk : 2 ≤ k) : S.c i j k = -(S.τ i j * S.pairSign i j) := by
  have h1 := S.sign_eq hij hj (k := k - 1) (by omega) (by omega) (by omega)
  have h2 := S.sign_eq hij hj (k := k) (by omega) (by omega) (by omega)
  unfold c weight
  rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left ⟨hik, hkj⟩, h1, h2]
  ring

/-! ### Anchors -/

theorem mem_N_adj {A : Finset V} {t y : V} (h : y ∈ N G A t) : G.Adj t y :=
  (G.mem_neighborFinset t y).1 (Finset.mem_filter.1 h).1

theorem a_mem_N : S.a ∈ N G S.A (S.s 0) := by rw [S.N_zero]; simp

theorem a'_mem_N : S.a' ∈ N G S.A (S.s 0) := by rw [S.N_zero]; simp

theorem b_mem_N : S.b ∈ N G S.A (S.s S.m) := by rw [S.N_last]; simp

theorem b'_mem_N : S.b' ∈ N G S.A (S.s S.m) := by rw [S.N_last]; simp

theorem so_a_mem_Ao : S.a ∈ S.Ao := S.N_subset 0 (Nat.zero_le _) S.a_mem_N

theorem so_a'_mem_Ao : S.a' ∈ S.Ao := S.N_subset 0 (Nat.zero_le _) S.a'_mem_N

theorem so_b_mem_Ao : S.b ∈ S.Ao := S.N_subset S.m le_rfl S.b_mem_N

theorem so_b'_mem_Ao : S.b' ∈ S.Ao := S.N_subset S.m le_rfl S.b'_mem_N

theorem anc_zero : S.anc 0 = S.a := by simp [anc]

theorem anc_last : S.anc S.m = S.b := by
  have : S.m ≠ 0 := by have := S.one_le_m; omega
  simp [anc, this]

theorem not_mem_AP {y : V} (hy : y ∉ S.AP) : y ≠ S.a ∧ y ≠ S.a' ∧ y ≠ S.b ∧ y ≠ S.b' := by
  simp only [AP, Finset.mem_insert, Finset.mem_singleton, not_or] at hy
  exact hy

theorem not_occupies_zero {y : V} (hy : y ∉ S.AP) : ¬ S.Occupies y 0 := by
  rw [S.occupies_zero_iff]
  obtain ⟨h1, h2, -, -⟩ := S.not_mem_AP hy
  tauto

theorem not_occupies_last {y : V} (hy : y ∉ S.AP) : ¬ S.Occupies y S.m := by
  rw [S.occupies_last_iff]
  obtain ⟨-, -, h1, h2⟩ := S.not_mem_AP hy
  tauto

theorem occupies_of_anc {y : V} {l : ℕ} (hl : l ≤ S.m) (h : S.anc l = y) : S.Occupies y l :=
  ⟨hl, h ▸ S.anc_mem_N hl⟩

theorem anc_eq_of_occupies {y : V} (hy : y ∉ S.AP) {l : ℕ} (h : S.Occupies y l) :
    S.anc l = y := by
  have hl := h.1
  rcases Nat.eq_zero_or_pos l with h0 | h0
  · subst h0; exact absurd h (S.not_occupies_zero hy)
  rcases eq_or_lt_of_le hl with hm | hm
  · subst hm; exact absurd h (S.not_occupies_last hy)
  exact ((S.occupies_iff_anc h0 hm).1 h).symm

theorem anc_eq_iff_occupies {y : V} (hy : y ∉ S.AP) {l : ℕ} (hl : l ≤ S.m) :
    S.anc l = y ↔ S.Occupies y l :=
  ⟨S.occupies_of_anc hl, S.anc_eq_of_occupies hy⟩

theorem mem_Ao_of_occupies {y : V} {l : ℕ} (h : S.Occupies y l) : y ∈ S.Ao :=
  S.N_subset l h.1 h.2

/-- An anchor occupies at most three positions. -/
theorem card_le_three_of_occupies {y : V} {O : Finset ℕ} (hO : ∀ l ∈ O, S.Occupies y l) :
    O.card ≤ 3 := by
  have hinj : Set.InjOn S.s O := fun l hl l' hl' h =>
    S.s_injOn l (hO l hl).1 l' (hO l' hl').1 h
  rw [← Finset.card_image_of_injOn hinj]
  calc (O.image S.s).card ≤ (G.neighborFinset y).card := by
        apply Finset.card_le_card
        intro v hv
        obtain ⟨l, hl, rfl⟩ := Finset.mem_image.1 hv
        rw [mem_neighborFinset]
        exact (mem_N_adj (hO l hl).2).symm
    _ = 3 := by rw [card_neighborFinset_eq_degree]; exact S.cubic.cubic y

/-! ### Indicators of edges and the multipliers (31) -/

/-- The indicator of the edge `uv`. -/
noncomputable def so_edgeInd (u v : V) (e : G.edgeSet) : ℝ := if e.1 = s(u, v) then 1 else 0

theorem so_sum_edgeInd_mul {u v : V} (h : G.Adj u v) (F : G.edgeSet → ℝ) :
    ∑ e, so_edgeInd u v e * F e = F ⟨s(u, v), h⟩ := by
  rw [Finset.sum_eq_single ⟨s(u, v), h⟩]
  · simp [so_edgeInd]
  · intro e _ he
    have : e.1 ≠ s(u, v) := fun h' => he (Subtype.ext h')
    simp [so_edgeInd, this]
  · intro h'; exact absurd (Finset.mem_univ _) h'

theorem sum_sum_edgeInd_mul (s : Finset ℕ) (a : ℕ → ℝ) (u v : ℕ → V)
    (hadj : ∀ l ∈ s, G.Adj (u l) (v l)) (F : G.edgeSet → ℝ) (g : V → V → ℝ)
    (hF : ∀ x y (h : G.Adj x y), F ⟨s(x, y), h⟩ = g x y) :
    ∑ e, (∑ l ∈ s, a l * so_edgeInd (u l) (v l) e) * F e = ∑ l ∈ s, a l * g (u l) (v l) := by
  simp_rw [Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun l hl => ?_
  simp_rw [mul_assoc]
  rw [← Finset.mul_sum, so_sum_edgeInd_mul (hadj l hl), hF]

/-- **(31)** The multipliers of a pair with load `α ρ₀ + β ρₘ`. -/
noncomputable def mult (i j : ℕ) (α β : ℝ) (e : G.edgeSet) : ℝ :=
  (∑ l ∈ Ico i j, S.τ i j * S.σ l * so_edgeInd (S.s l) (S.s (l + 1)) e) +
    (∑ l ∈ Icc i j, S.c i j l * so_edgeInd (S.s l) (S.anc l) e) +
    α * (so_edgeInd (S.s 0) S.a' e - so_edgeInd (S.s 0) S.a e) +
    β * (so_edgeInd (S.s S.m) S.b' e - so_edgeInd (S.s S.m) S.b e)

theorem sum_mult_mul {i j : ℕ} (hj : j ≤ S.m) (α β : ℝ) (F : G.edgeSet → ℝ) (g : V → V → ℝ)
    (hF : ∀ x y (h : G.Adj x y), F ⟨s(x, y), h⟩ = g x y) :
    ∑ e, S.mult i j α β e * F e =
      S.τ i j * ∑ l ∈ Ico i j, S.σ l * g (S.s l) (S.s (l + 1)) +
        ∑ l ∈ Icc i j, S.c i j l * g (S.s l) (S.anc l) +
        α * (g (S.s 0) S.a' - g (S.s 0) S.a) + β * (g (S.s S.m) S.b' - g (S.s S.m) S.b) := by
  have h1 := sum_sum_edgeInd_mul (Ico i j) (fun l => S.τ i j * S.σ l) S.s (fun l => S.s (l + 1))
    (fun l hl => S.s_adj l (by simp at hl; omega)) F g hF
  have h2 := sum_sum_edgeInd_mul (Icc i j) (fun l => S.c i j l) S.s S.anc
    (fun l hl => mem_N_adj (S.anc_mem_N (by simp at hl; omega))) F g hF
  beta_reduce at h1 h2
  have h1' : ∑ l ∈ Ico i j, S.τ i j * S.σ l * g (S.s l) (S.s (l + 1)) =
      S.τ i j * ∑ l ∈ Ico i j, S.σ l * g (S.s l) (S.s (l + 1)) := by
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun l _ => by ring
  have ha := so_sum_edgeInd_mul (mem_N_adj S.a_mem_N) F
  have ha' := so_sum_edgeInd_mul (mem_N_adj S.a'_mem_N) F
  have hb := so_sum_edgeInd_mul (mem_N_adj S.b_mem_N) F
  have hb' := so_sum_edgeInd_mul (mem_N_adj S.b'_mem_N) F
  rw [hF] at ha ha' hb hb'
  have hsplit : ∀ e, S.mult i j α β e * F e =
      (∑ l ∈ Ico i j, S.τ i j * S.σ l * so_edgeInd (S.s l) (S.s (l + 1)) e) * F e +
      (∑ l ∈ Icc i j, S.c i j l * so_edgeInd (S.s l) (S.anc l) e) * F e +
      α * (so_edgeInd (S.s 0) S.a' e * F e) - α * (so_edgeInd (S.s 0) S.a e * F e) +
      β * (so_edgeInd (S.s S.m) S.b' e * F e) - β * (so_edgeInd (S.s S.m) S.b e * F e) := by
    intro e; unfold mult; ring
  rw [Finset.sum_congr rfl fun e _ => hsplit e]
  simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
  rw [h1, h2, ha, ha', hb, hb', h1']
  ring

/-! ### Loads acting on velocity vectors -/

/-- The load `w` at phase `0`, rotated by the phase of `P`, paired with the anchor velocities of
`q`. -/
noncomputable def loadForm (x : ι → ℝ) (q : V → ℂ) : (V → ℂ) →ₗ[ℝ] ℝ where
  toFun w := pairing S.Ao (S.rotLoad x w) q
  map_add' w w' := by
    simp only [pairing, rotLoad, Pi.add_apply, mul_add, inner_add_left, Finset.sum_add_distrib]
  map_smul' r w := by
    simp only [pairing, rotLoad, Pi.smul_apply, RingHom.id_apply, smul_eq_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun v _ => ?_
    rw [mul_smul_comm, real_inner_smul_left]

theorem loadForm_apply (x : ι → ℝ) (q : V → ℂ) (w : V → ℂ) :
    S.loadForm x q w = pairing S.Ao (S.rotLoad x w) q := rfl

theorem loadForm_single (x : ι → ℝ) (q : V → ℂ) {y : V} (hy : y ∈ S.Ao) (w : ℂ) :
    S.loadForm x q (single y w) = ⟪rot (x S.φ) * w, q y⟫_ℝ := by
  rw [loadForm_apply, pairing, Finset.sum_eq_single y]
  · simp [rotLoad, single]
  · intro v _ hv
    simp [rotLoad, single, hv]
  · intro h; exact absurd hy h

theorem loadForm_termRow (x : ι → ℝ) (q : V → ℂ) {y z : V} (hy : y ∈ S.Ao) (hz : z ∈ S.Ao)
    (w : ℂ) : S.loadForm x q (termRow w y z) =
      ⟪rot (x S.φ) * w, q y⟫_ℝ - ⟪rot (x S.φ) * w, q z⟫_ℝ := by
  rw [termRow, map_sub, S.loadForm_single x q hy, S.loadForm_single x q hz]

theorem loadForm_row0 (x : ι → ℝ) (q : V → ℂ) :
    S.loadForm x q S.row0 = ⟪S.u x 0, q S.a⟫_ℝ - ⟪S.u x 0, q S.a'⟫_ℝ :=
  S.loadForm_termRow x q S.so_a_mem_Ao S.so_a'_mem_Ao _

theorem loadForm_rowm (x : ι → ℝ) (q : V → ℂ) :
    S.loadForm x q S.rowm = ⟪S.u x S.m, q S.b⟫_ℝ - ⟪S.u x S.m, q S.b'⟫_ℝ :=
  S.loadForm_termRow x q S.so_b_mem_Ao S.so_b'_mem_Ao _

theorem loadForm_pairLoad (x : ι → ℝ) (q : V → ℂ) {i j : ℕ} (hj : j ≤ S.m) :
    S.loadForm x q (S.pairLoad i j) = ∑ l ∈ Icc i j, S.c i j l * ⟪S.u x l, q (S.anc l)⟫_ℝ := by
  rw [pairLoad, map_sum]
  refine Finset.sum_congr rfl fun l hl => ?_
  rw [map_smul, S.loadForm_single x q (S.anc_mem_Ao (by simp at hl; omega)), smul_eq_mul]
  rfl

/-- Loads in `span(ρ₀, ρₘ)` vanish on the anchor velocities of flexes. -/
theorem loadForm_eq_zero_of_mem_rowSpan (x : ι → ℝ) {q : V → ℂ} (hq : q ∈ flexSpace G (S.p0 x))
    {W : V → ℂ} (hW : W ∈ S.rowSpan) : S.loadForm x q W = 0 := by
  obtain ⟨r, t, rfl⟩ := Submodule.mem_span_pair.1 hW
  obtain ⟨h0, hm⟩ := S.pairing_row0_flex x hq
  rw [map_add, map_smul, map_smul, loadForm_apply, loadForm_apply, h0, hm]
  simp

theorem pairLoad_flex_eq_zero {i j : ℕ} {α β : ℝ} (h : S.DegenPair i j α β) (x : ι → ℝ)
    {q : V → ℂ} (hq : q ∈ flexSpace G (S.p0 x)) :
    pairing S.Ao (S.rotLoad x (S.pairLoad i j)) q = 0 := by
  rw [← loadForm_apply]
  refine S.loadForm_eq_zero_of_mem_rowSpan x hq ?_
  rw [h.load]
  have hr0 : S.row0 ∈ S.rowSpan := Submodule.subset_span (by simp)
  have hrm : S.rowm ∈ S.rowSpan := Submodule.subset_span (by simp)
  exact Submodule.add_mem _ (Submodule.smul_mem _ _ hr0) (Submodule.smul_mem _ _ hrm)

/-- Elements of `span(ρ₀, ρₘ)` vanish outside `A_P`. -/
theorem rowSpan_apply_eq_zero {W : V → ℂ} (hW : W ∈ S.rowSpan) {y : V} (hy : y ∉ S.AP) :
    W y = 0 := by
  obtain ⟨r, t, rfl⟩ := Submodule.mem_span_pair.1 hW
  obtain ⟨h1, h2, h3, h4⟩ := S.not_mem_AP hy
  simp [row0, rowm, termRow, single, h1, h2, h3, h4]

/-- For a coincident degenerate pair and a flex, `X_i = X_j` and `Y_i = Y_j`. -/
theorem coincident_XY {i j : ℕ} {α β : ℝ} (h : S.DegenPair i j α β) (hc : S.IsCoincident i j)
    (x : ι → ℝ) {q : V → ℂ} (hq : q ∈ flexSpace G (S.p0 x)) :
    S.X x q i = S.X x q j ∧ S.Y x q i = S.Y x q j := by
  obtain ⟨-, h2, h3, h4⟩ := S.firstOrder_coincident h.two_le h.le_m hc x hq
  rw [← loadForm_apply, S.loadForm_eq_zero_of_mem_rowSpan x hq (h.coinc_row hc)] at h2
  rw [S.pairLoad_flex_eq_zero h x hq] at h4
  rw [h4] at h3
  have hne : -(Real.sqrt 3 / 2) ≠ 0 := by have := sqrt3_pos; intro h0; linarith
  have h5 := (mul_eq_zero.1 h3).resolve_left hne
  constructor
  · linarith
  · linarith

/-! ### The summation identities behind (32) -/

theorem sum_Ico_telescope (P : ℕ → ℝ) {i j : ℕ} (h : i ≤ j) :
    ∑ l ∈ Ico i j, (P l - P (l + 1)) = P i - P j := by
  induction j, h using Nat.le_induction with
  | base => simp
  | succ n hn ih => rw [Finset.sum_Ico_succ_top hn, ih]; ring

/-- Summation by parts on a path. -/
theorem sum_Ico_pairs (f Z : ℕ → ℝ) (i : ℕ) : ∀ n : ℕ,
    ∑ l ∈ Ico i (i + n + 1), f l * (Z l + Z (l + 1)) =
      f i * Z i + ∑ l ∈ Ioo i (i + n + 1), (f (l - 1) + f l) * Z l + f (i + n) * Z (i + n + 1)
  | 0 => by
    have h1 : Ico i (i + 0 + 1) = {i} := by ext a; simp only [Finset.mem_Ioo, Finset.mem_Ico, Finset.mem_Icc, Finset.mem_singleton, Finset.notMem_empty, Finset.mem_insert, iff_false, not_and, not_lt]; omega
    have h2 : Ioo i (i + 0 + 1) = ∅ := by ext a; simp only [Finset.mem_Ioo, Finset.mem_Ico, Finset.mem_Icc, Finset.mem_singleton, Finset.notMem_empty, Finset.mem_insert, iff_false, not_and, not_lt]; omega
    rw [h1, h2]
    simp only [Finset.sum_singleton, Finset.sum_empty, add_zero]
    ring
  | n + 1 => by
    have h1 : Ico i (i + (n + 1) + 1) = insert (i + n + 1) (Ico i (i + n + 1)) := by
      ext a; simp only [Finset.mem_Ioo, Finset.mem_Ico, Finset.mem_Icc, Finset.mem_singleton, Finset.notMem_empty, Finset.mem_insert, iff_false, not_and, not_lt]; omega
    have h2 : Ioo i (i + (n + 1) + 1) = insert (i + n + 1) (Ioo i (i + n + 1)) := by
      ext a; simp only [Finset.mem_Ioo, Finset.mem_Ico, Finset.mem_Icc, Finset.mem_singleton, Finset.notMem_empty, Finset.mem_insert, iff_false, not_and, not_lt]; omega
    rw [h1, h2, Finset.sum_insert (by simp), Finset.sum_insert (by simp), sum_Ico_pairs f Z i n,
      show i + n + 1 - 1 = i + n by omega, show i + (n + 1) = i + n + 1 by ring]
    ring

theorem sum_Icc_split (f : ℕ → ℝ) {i j : ℕ} (h : i < j) :
    ∑ l ∈ Icc i j, f l = f i + ∑ l ∈ Ioo i j, f l + f j := by
  have h1 : Icc i j = insert i (insert j (Ioo i j)) := by ext a; simp only [Finset.mem_Ioo, Finset.mem_Ico, Finset.mem_Icc, Finset.mem_singleton, Finset.notMem_empty, Finset.mem_insert, iff_false, not_and, not_lt]; omega
  rw [h1, Finset.sum_insert (by simp; omega), Finset.sum_insert (by simp)]
  ring

/-- **The algebra of (32)**, for arbitrary sequences `X, Y, T` and the weights `weight κ τ`. The
extra term on the right vanishes for unit pairs (`κ = 1`) and, when `X_i = X_j`, `Y_i = Y_j`, for
coincident pairs. -/
theorem phi_algebra {i j : ℕ} (hij : i < j) (κ τ α β : ℝ) (X Y T : ℕ → ℝ) (T0' Tm' : ℝ) :
    κ * ((Y i ^ 2 + Y j ^ 2) / 2 + (X i ^ 2 + X j ^ 2) / 6 - 8 / 3 * X i * X j +
        Real.sqrt 3 * τ * (X i * Y i - X j * Y j)) -
      (τ * ∑ l ∈ Ico i j, S.σ l * ((Y l ^ 2 + Y (l + 1) ^ 2) / 2 +
          (X l ^ 2 + X (l + 1) ^ 2) / 6 - 8 / 3 * X l * X (l + 1) +
          Real.sqrt 3 * S.σ l * (X l * Y l - X (l + 1) * Y (l + 1))) +
        ∑ l ∈ Icc i j, S.weight κ τ i j l * (Y l - T l) ^ 2 +
        α * ((Y 0 - T0') ^ 2 - (Y 0 - T 0) ^ 2) +
        β * ((Y S.m - Tm') ^ 2 - (Y S.m - T S.m) ^ 2)) =
    (∑ l ∈ Icc i j, S.weight κ τ i j l * (X l ^ 2 / 3 + 2 * Y l * T l - T l ^ 2)) +
      8 / 3 * (τ * ∑ l ∈ Ico i j, S.σ l * X l * X (l + 1) - κ * X i * X j) +
      α * (T 0 - T0') * (T 0 + T0' - 2 * Y 0) + β * (T S.m - Tm') * (T S.m + Tm' - 2 * Y S.m) +
      Real.sqrt 3 * τ * (κ - 1) * (X i * Y i - X j * Y j) := by
  obtain ⟨n, rfl⟩ : ∃ n, j = i + n + 1 := ⟨j - i - 1, by omega⟩
  set Z : ℕ → ℝ := fun l => Y l ^ 2 + X l ^ 2 / 3 with hZ
  have hE : ∑ l ∈ Ico i (i + n + 1), S.σ l * ((Y l ^ 2 + Y (l + 1) ^ 2) / 2 +
        (X l ^ 2 + X (l + 1) ^ 2) / 6 - 8 / 3 * X l * X (l + 1) +
        Real.sqrt 3 * S.σ l * (X l * Y l - X (l + 1) * Y (l + 1))) =
      1 / 2 * ∑ l ∈ Ico i (i + n + 1), S.σ l * (Z l + Z (l + 1)) -
        8 / 3 * ∑ l ∈ Ico i (i + n + 1), S.σ l * X l * X (l + 1) +
        Real.sqrt 3 * ∑ l ∈ Ico i (i + n + 1), (X l * Y l - X (l + 1) * Y (l + 1)) := by
    rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib,
      ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun l _ => ?_
    have := S.so_σ_sq l
    simp only [hZ]
    linear_combination (Real.sqrt 3 * (X l * Y l - X (l + 1) * Y (l + 1))) * this
  have hP := sum_Ico_pairs S.σ Z i n
  have htel := sum_Ico_telescope (fun l => X l * Y l) (show i ≤ i + n + 1 by omega)
  beta_reduce at htel
  have hw_i : S.weight κ τ i (i + n + 1) i = κ / 2 - τ * S.σ i / 2 := by simp [weight]
  have hw_j : S.weight κ τ i (i + n + 1) (i + n + 1) = κ / 2 - τ * S.σ (i + n) / 2 := by
    unfold weight; rw [ite_eq_right (by omega), ite_eq_left rfl, show i + n + 1 - 1 = i + n by omega]
  have hA := sum_Icc_split (fun l => S.weight κ τ i (i + n + 1) l * (Y l - T l) ^ 2)
    (show i < i + n + 1 by omega)
  have hB := sum_Icc_split
    (fun l => S.weight κ τ i (i + n + 1) l * (X l ^ 2 / 3 + 2 * Y l * T l - T l ^ 2))
    (show i < i + n + 1 by omega)
  beta_reduce at hA hB
  have hC : ∑ l ∈ Ioo i (i + n + 1),
        S.weight κ τ i (i + n + 1) l * (X l ^ 2 / 3 + 2 * Y l * T l - T l ^ 2) =
      -(τ / 2) * ∑ l ∈ Ioo i (i + n + 1), (S.σ (l - 1) + S.σ l) * Z l -
        ∑ l ∈ Ioo i (i + n + 1), S.weight κ τ i (i + n + 1) l * (Y l - T l) ^ 2 := by
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun l hl => ?_
    have hl' := Finset.mem_Ioo.1 hl
    have : S.weight κ τ i (i + n + 1) l = -(τ / 2) * (S.σ (l - 1) + S.σ l) := by
      unfold weight; rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left hl']
    rw [this]; simp only [hZ]; ring
  rw [hE, hP, htel, hA, hB, hC, hw_i, hw_j]
  simp only [hZ]
  ring

/-! ### Curves -/

/-- The velocity of a `C²` curve in `M_G` is a flex. -/
theorem so_deriv_mem_flexSpace {p : V → ℂ} {γ : ℝ → V → ℂ} (hγ : ContDiffAt ℝ 2 γ 0)
    (hγ0 : γ 0 = p) (hγM : ∀ᶠ t in 𝓝 0, γ t ∈ unitSet G) : deriv γ 0 ∈ flexSpace G p := by
  intro u v huv
  obtain ⟨hd, -⟩ := curve_facts hγ
  have hd0 : HasDerivAt γ (deriv γ 0) 0 := hd.self_of_nhds
  have hD : HasDerivAt (fun t => ‖γ t u - γ t v‖ ^ 2)
      (2 * ⟪γ 0 u - γ 0 v, deriv γ 0 u - deriv γ 0 v⟫_ℝ) 0 :=
    HasDerivAt.norm_sq (HasDerivAt.sub (hasDerivAt_pi.1 hd0 u) (hasDerivAt_pi.1 hd0 v))
  have h1 : (fun t => ‖γ t u - γ t v‖ ^ 2) =ᶠ[𝓝 0] fun _ => (1 : ℝ) :=
    hγM.mono fun t ht => by simp only [ht u v huv, one_pow]
  have hD1 : HasDerivAt (fun t => ‖γ t u - γ t v‖ ^ 2) 0 0 :=
    HasDerivAt.congr_of_eventuallyEq (hasDerivAt_const (0 : ℝ) (1 : ℝ)) h1
  have := HasDerivAt.unique hD hD1
  rw [hγ0] at this
  linarith

end DenseSetting

end FaithfulUnitDistance
