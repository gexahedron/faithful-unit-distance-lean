module

public import FaithfulUnitDistance.DenseWalk.SpanAux

@[expose] public section

/-!
# The hexagon walk in normal form (auxiliary to Section 6.2)

The direction of `s_l` is `u_l = base · ω^{e_l}`, where the exponent `e_l = walkExp σ l` adds `1`
for a step with sign `+1` and `5` for a step with sign `-1` (`conj ω = ω⁵`). The pair `i ≤ j`
then has `u_j = u_i · ω^{r}` with `r = e_j - e_i` (`rr`), and the kind of the pair (coincident,
unit, distance `√3` or `2`), the sign `τ` and the number `κ` depend only on `r mod 6`
(`norm_one_sub_ω_pow_cases`). For the dense walk `r` is an explicit linear expression in `i` and
`j` (`regime`), so the table of Lemma 6.4 reduces to linear arithmetic modulo `6` (`omega`).

Also: the telescoping identity behind (29), the decomposition `z = (u·z) u + (Ju·z) Ju`, and three
unit vectors with sum zero (rotations through `±120°`).
-/

namespace FaithfulUnitDistance

open SimpleGraph Finset Complex
open scoped InnerProductSpace ComplexConjugate

/-! ### Powers of `ω` -/

theorem ω_ne_zero : ω ≠ 0 := Complex.exp_ne_zero _

theorem ω_pow_three : ω ^ 3 = -1 := by
  have h := ω_sq
  calc ω ^ 3 = ω * ω ^ 2 := by ring
    _ = ω * (ω - 1) := by rw [h]
    _ = ω ^ 2 - ω := by ring
    _ = -1 := by rw [h]; ring

theorem ω_pow_four : ω ^ 4 = -ω := by
  calc ω ^ 4 = ω ^ 3 * ω := by ring
    _ = -ω := by rw [ω_pow_three]; ring

theorem ω_pow_five : ω ^ 5 = 1 - ω := by
  calc ω ^ 5 = ω ^ 3 * ω ^ 2 := by ring
    _ = 1 - ω := by rw [ω_pow_three, ω_sq]; ring

theorem conj_ω_eq_pow : conj ω = ω ^ 5 := by rw [ω_pow_five, one_sub_ω]

theorem ω_pow_mod (n : ℕ) : ω ^ n = ω ^ (n % 6) := by
  conv_lhs => rw [← Nat.div_add_mod n 6, pow_add, pow_mul, ω_pow_six, one_pow, one_mul]

theorem norm_eq_sqrt_three {z : ℂ} (h : z.re * z.re + z.im * z.im = 3) : ‖z‖ = Real.sqrt 3 := by
  rw [Complex.norm_def, Complex.normSq_apply, h]

theorem sqrt3_ne_one : Real.sqrt 3 ≠ 1 := by
  intro h
  have := sqrt3_sq
  rw [h] at this
  norm_num at this

theorem sqrt3_ne_zero : Real.sqrt 3 ≠ 0 := ne_of_gt sqrt3_pos

/-- The distance `|1 - ω^n|` by the residue of `n` modulo `6`. -/
theorem norm_one_sub_ω_pow_cases (n : ℕ) :
    (n % 6 = 0 ∧ ‖1 - ω ^ n‖ = 0) ∨ ((n % 6 = 1 ∨ n % 6 = 5) ∧ ‖1 - ω ^ n‖ = 1) ∨
      ((n % 6 = 2 ∨ n % 6 = 4) ∧ ‖1 - ω ^ n‖ = Real.sqrt 3) ∨ (n % 6 = 3 ∧ ‖1 - ω ^ n‖ = 2) := by
  rw [ω_pow_mod n]
  have h6 : n % 6 = 0 ∨ n % 6 = 1 ∨ n % 6 = 2 ∨ n % 6 = 3 ∨ n % 6 = 4 ∨ n % 6 = 5 := by omega
  rcases h6 with h | h | h | h | h | h <;> rw [h]
  · left; simp
  · right; left; refine ⟨Or.inl rfl, ?_⟩; rw [pow_one, norm_one_sub_ω]
  · right; right; left; refine ⟨Or.inl rfl, ?_⟩
    apply norm_eq_sqrt_three
    rw [ω_sq]
    simp only [Complex.sub_re, Complex.sub_im, Complex.one_re, Complex.one_im, ω_re, ω_im]
    linear_combination (1 / 4 : ℝ) * sqrt3_sq
  · right; right; right; refine ⟨rfl, ?_⟩; rw [ω_pow_three]; norm_num
  · right; right; left; refine ⟨Or.inr rfl, ?_⟩
    apply norm_eq_sqrt_three
    rw [ω_pow_four]
    simp only [Complex.sub_re, Complex.sub_im, Complex.one_re, Complex.one_im, Complex.neg_re,
      Complex.neg_im, ω_re, ω_im]
    linear_combination (1 / 4 : ℝ) * sqrt3_sq
  · right; left; refine ⟨Or.inr rfl, ?_⟩; rw [← conj_ω_eq_pow, norm_one_sub_conj_ω]

theorem ω_pow_eq_one_iff (n : ℕ) : ω ^ n = 1 ↔ n % 6 = 0 := by
  have key : ω ^ n = 1 ↔ ‖1 - ω ^ n‖ = 0 := by
    rw [norm_eq_zero, sub_eq_zero, eq_comm]
  rw [key]
  rcases norm_one_sub_ω_pow_cases n with ⟨h, h'⟩ | ⟨h, h'⟩ | ⟨h, h'⟩ | ⟨h, h'⟩ <;> rw [h']
  · simp [h]
  · constructor <;> intro h'' <;> [norm_num at h''; omega]
  · constructor <;> intro h'' <;> [exact absurd h'' sqrt3_ne_zero; omega]
  · constructor <;> intro h'' <;> [norm_num at h''; omega]

theorem ω_pow_eq_pow_iff (a b : ℕ) : ω ^ a = ω ^ b ↔ a % 6 = b % 6 := by
  have main : ∀ a b : ℕ, a ≤ b → (ω ^ a = ω ^ b ↔ a % 6 = b % 6) := by
    intro a b hab
    have hb : ω ^ b = ω ^ a * ω ^ (b - a) := by rw [← pow_add, Nat.add_sub_cancel' hab]
    rw [hb]
    constructor
    · intro h
      have h1 : ω ^ (b - a) = 1 := by
        have h' : ω ^ a * ω ^ (b - a) = ω ^ a * 1 := by rw [← h, mul_one]
        exact mul_left_cancel₀ (pow_ne_zero _ ω_ne_zero) h'
      have := (ω_pow_eq_one_iff _).1 h1
      omega
    · intro h
      have : (b - a) % 6 = 0 := by omega
      rw [(ω_pow_eq_one_iff _).2 this, mul_one]
  rcases le_total a b with h | h
  · exact main a b h
  · rw [eq_comm, main b a h, eq_comm]

theorem norm_one_sub_ω_pow_eq_one_iff (n : ℕ) : ‖1 - ω ^ n‖ = 1 ↔ n % 6 = 1 ∨ n % 6 = 5 := by
  rcases norm_one_sub_ω_pow_cases n with ⟨h, h'⟩ | ⟨h, h'⟩ | ⟨h, h'⟩ | ⟨h, h'⟩ <;> rw [h']
  · constructor <;> intro h'' <;> [norm_num at h''; omega]
  · simp [h]
  · constructor <;> intro h'' <;> [exact absurd h'' sqrt3_ne_one; omega]
  · constructor <;> intro h'' <;> [norm_num at h''; omega]

/-! ### Rotations through multiples of `60°` -/

theorem rot_two_pi : rot (2 * Real.pi) = 1 := by
  unfold rot
  rw [show ((2 * Real.pi : ℝ) : ℂ) * Complex.I = 2 * Real.pi * Complex.I by push_cast; ring]
  exact Complex.exp_two_pi_mul_I

theorem rot_nat_mul (n : ℕ) : rot (n * (Real.pi / 3)) = ω ^ n := by
  unfold rot ω
  rw [← Complex.exp_natCast_mul]
  congr 1
  push_cast
  ring

theorem rot_two_thirds : rot (1 * (2 * Real.pi / 3)) = ω ^ 2 := by
  rw [← rot_nat_mul]
  congr 1
  push_cast
  ring

theorem rot_neg_two_thirds : rot (-1 * (2 * Real.pi / 3)) = ω ^ 4 := by
  calc rot (-1 * (2 * Real.pi / 3)) = rot (-1 * (2 * Real.pi / 3)) * rot (2 * Real.pi) := by
        rw [rot_two_pi, mul_one]
    _ = rot (-1 * (2 * Real.pi / 3) + 2 * Real.pi) := (rot_add _ _).symm
    _ = rot ((4 : ℕ) * (Real.pi / 3)) := by congr 1; push_cast; ring
    _ = ω ^ 4 := rot_nat_mul 4

/-! ### Unit vectors -/

theorem normSq_of_norm_one {z : ℂ} (h : ‖z‖ = 1) : z.re * z.re + z.im * z.im = 1 := by
  have := Complex.sq_norm z
  rw [h, Complex.normSq_apply] at this
  linarith

/-- `z = (u · z) u + (J u · z) J u` for a unit vector `u`. -/
theorem decomp_unit {u : ℂ} (hu : ‖u‖ = 1) (z : ℂ) :
    z = ⟪u, z⟫_ℝ • u + ⟪Complex.I * u, z⟫_ℝ • (Complex.I * u) := by
  have h := normSq_of_norm_one hu
  apply Complex.ext
  · simp only [Complex.add_re, Complex.smul_re, smul_eq_mul, Complex.inner, Complex.mul_re,
      Complex.mul_im, Complex.conj_re, Complex.conj_im, Complex.I_re, Complex.I_im]
    linear_combination (-z.re) * h
  · simp only [Complex.add_im, Complex.smul_im, smul_eq_mul, Complex.inner, Complex.mul_re,
      Complex.mul_im, Complex.conj_re, Complex.conj_im, Complex.I_re, Complex.I_im]
    linear_combination (-z.im) * h

/-- Coordinates of three unit vectors with sum zero. -/
theorem unit_triple_coord {a b c d : ℝ} (n1 : a * a + b * b = 1) (n2 : c * c + d * d = 1)
    (n3 : (-a - c) * (-a - c) + (-b - d) * (-b - d) = 1) :
    (c = -a / 2 - b * (Real.sqrt 3 / 2) ∧ d = -b / 2 + a * (Real.sqrt 3 / 2)) ∨
      (c = -a / 2 + b * (Real.sqrt 3 / 2) ∧ d = -b / 2 - a * (Real.sqrt 3 / 2)) := by
  have hs : a * c + b * d = -1 / 2 := by linear_combination n3 / 2 - n1 / 2 - n2 / 2
  have ht2 : (a * d - b * c) * (a * d - b * c) = (Real.sqrt 3 / 2) * (Real.sqrt 3 / 2) := by
    linear_combination (c * c + d * d) * n1 + n2 - (a * c + b * d - 1 / 2) * hs -
      (1 / 4 : ℝ) * sqrt3_sq
  rcases mul_self_eq_mul_self_iff.1 ht2 with ht | ht
  · left
    exact ⟨by linear_combination (-c) * n1 + a * hs - b * ht,
      by linear_combination (-d) * n1 + b * hs + a * ht⟩
  · right
    exact ⟨by linear_combination (-c) * n1 + a * hs - b * ht,
      by linear_combination (-d) * n1 + b * hs + a * ht⟩

/-- Three unit vectors with sum zero differ by rotations through `120°` or through `-120°`. -/
theorem unit_triple {z₁ z₂ z₃ : ℂ} (h1 : ‖z₁‖ = 1) (h2 : ‖z₂‖ = 1) (h3 : ‖z₃‖ = 1)
    (h : z₁ + z₂ + z₃ = 0) :
    (z₂ = ω ^ 2 * z₁ ∧ z₃ = ω ^ 2 * z₂) ∨ (z₂ = ω ^ 4 * z₁ ∧ z₃ = ω ^ 4 * z₂) := by
  have hz3 : z₃ = -z₁ - z₂ := by linear_combination h
  have n1 := normSq_of_norm_one h1
  have n2 := normSq_of_norm_one h2
  have n3 := normSq_of_norm_one h3
  rw [hz3] at n3
  simp only [Complex.sub_re, Complex.sub_im, Complex.neg_re, Complex.neg_im] at n3
  rcases unit_triple_coord n1 n2 n3 with ⟨hc, hd⟩ | ⟨hc, hd⟩
  · left
    refine ⟨?_, ?_⟩
    · apply Complex.ext
      · simp only [ω_sq, Complex.mul_re, Complex.sub_re, Complex.sub_im, Complex.one_re,
          Complex.one_im, ω_re, ω_im]
        rw [hc]; ring
      · simp only [ω_sq, Complex.mul_im, Complex.sub_re, Complex.sub_im, Complex.one_re,
          Complex.one_im, ω_re, ω_im]
        rw [hd]; ring
    · rw [hz3]
      apply Complex.ext
      · simp only [ω_sq, Complex.mul_re, Complex.sub_re, Complex.sub_im, Complex.one_re,
          Complex.one_im, ω_re, ω_im, Complex.neg_re]
        rw [hc, hd]; linear_combination (z₁.re / 4) * sqrt3_sq
      · simp only [ω_sq, Complex.mul_im, Complex.sub_re, Complex.sub_im, Complex.one_re,
          Complex.one_im, ω_re, ω_im, Complex.neg_im]
        rw [hc, hd]; linear_combination (z₁.im / 4) * sqrt3_sq
  · right
    refine ⟨?_, ?_⟩
    · apply Complex.ext
      · simp only [ω_pow_four, Complex.mul_re, Complex.neg_re, Complex.neg_im, ω_re, ω_im]
        rw [hc]; ring
      · simp only [ω_pow_four, Complex.mul_im, Complex.neg_re, Complex.neg_im, ω_re, ω_im]
        rw [hd]; ring
    · rw [hz3]
      apply Complex.ext
      · simp only [ω_pow_four, Complex.mul_re, Complex.neg_re, Complex.neg_im, ω_re, ω_im,
          Complex.sub_re]
        rw [hc, hd]; linear_combination (z₁.re / 4) * sqrt3_sq
      · simp only [ω_pow_four, Complex.mul_im, Complex.neg_re, Complex.neg_im, ω_re, ω_im,
          Complex.sub_im]
        rw [hc, hd]; linear_combination (z₁.im / 4) * sqrt3_sq

/-! ### Sorted triples of naturals -/

theorem exists_sorted_three {O : Finset ℕ} (h : O.card = 3) :
    ∃ l₁ l₂ l₃, l₁ < l₂ ∧ l₂ < l₃ ∧ O = {l₁, l₂, l₃} := by
  obtain ⟨x, y, z, hxy, hxz, hyz, rfl⟩ := Finset.card_eq_three.1 h
  rcases lt_or_gt_of_ne hxy with h1 | h1 <;> rcases lt_or_gt_of_ne hxz with h2 | h2 <;>
    rcases lt_or_gt_of_ne hyz with h3 | h3
  · exact ⟨x, y, z, h1, h3, rfl⟩
  · exact ⟨x, z, y, h2, h3, by ext v; simp only [Finset.mem_insert, Finset.mem_singleton]; tauto⟩
  · omega
  · exact ⟨z, x, y, h2, h1, by ext v; simp only [Finset.mem_insert, Finset.mem_singleton]; tauto⟩
  · exact ⟨y, x, z, h1, h2, by ext v; simp only [Finset.mem_insert, Finset.mem_singleton]; tauto⟩
  · omega
  · exact ⟨y, z, x, h3, h2, by ext v; simp only [Finset.mem_insert, Finset.mem_singleton]; tauto⟩
  · exact ⟨z, y, x, h3, h1, by ext v; simp only [Finset.mem_insert, Finset.mem_singleton]; tauto⟩

theorem sorted_three_unique {l₁ l₂ l₃ m₁ m₂ m₃ : ℕ} (h12 : l₁ < l₂) (h23 : l₂ < l₃)
    (g12 : m₁ < m₂) (g23 : m₂ < m₃) (h : ({l₁, l₂, l₃} : Finset ℕ) = {m₁, m₂, m₃}) :
    l₁ = m₁ ∧ l₂ = m₂ ∧ l₃ = m₃ := by
  have hm : ∀ v, (v = l₁ ∨ v = l₂ ∨ v = l₃) ↔ (v = m₁ ∨ v = m₂ ∨ v = m₃) := by
    intro v
    have := congrArg (v ∈ ·) h
    simpa using this
  have a1 := (hm m₁).2 (Or.inl rfl)
  have a2 := (hm m₂).2 (Or.inr (Or.inl rfl))
  have a3 := (hm m₃).2 (Or.inr (Or.inr rfl))
  have b1 := (hm l₁).1 (Or.inl rfl)
  have b2 := (hm l₂).1 (Or.inr (Or.inl rfl))
  have b3 := (hm l₃).1 (Or.inr (Or.inr rfl))
  omega

/-! ### The telescoping identity behind (29) -/

theorem telescope (σ X Y : ℕ → ℝ) (hσ : ∀ l, σ l * σ l = 1) (κ τ : ℝ) (i : ℕ) :
    ∀ n, 1 ≤ n →
      τ * ∑ l ∈ Finset.Ico i (i + n),
          σ l * ((X l + X (l + 1)) / 2 - Real.sqrt 3 / 2 * σ l * (Y l - Y (l + 1))) +
        ∑ l ∈ Finset.Ico i (i + n),
          (if l = i then κ / 2 - τ * σ i / 2 else -(τ / 2) * (σ (l - 1) + σ l)) * X l =
      κ / 2 * X i + τ / 2 * σ (i + n - 1) * X (i + n) -
        τ * (Real.sqrt 3 / 2) * (Y i - Y (i + n)) := by
  intro n hn
  induction n, hn using Nat.le_induction with
  | base =>
    rw [Finset.sum_Ico_succ_top le_rfl, Finset.sum_Ico_succ_top le_rfl, Finset.Ico_self,
      Finset.sum_empty, Finset.sum_empty, if_pos rfl, Nat.add_sub_cancel]
    linear_combination (-τ * (Real.sqrt 3 / 2) * (Y i - Y (i + 1))) * hσ i
  | succ n hn ih =>
    rw [show i + (n + 1) = i + n + 1 by ring, Finset.sum_Ico_succ_top (by omega),
      Finset.sum_Ico_succ_top (by omega), if_neg (by omega), Nat.add_sub_cancel]
    linear_combination ih + (-τ * (Real.sqrt 3 / 2) * (Y (i + n) - Y (i + n + 1))) * hσ (i + n)

/-! ### Exponents of the walk -/

/-- The exponent of `ω` of a step with sign `s`. -/
noncomputable def kk (s : ℝ) : ℕ := if s = 1 then 1 else 5

theorem kk_one : kk 1 = 1 := by simp [kk]

theorem kk_neg_one : kk (-1) = 5 := by norm_num [kk]

/-- The exponent `e_l` with `walkVec σ l = ω ^ e_l`. -/
noncomputable def walkExp (σ : ℕ → ℝ) : ℕ → ℕ
  | 0 => 0
  | l + 1 => walkExp σ l + kk (σ l)

theorem walkExp_zero (σ : ℕ → ℝ) : walkExp σ 0 = 0 := rfl

theorem walkExp_succ (σ : ℕ → ℝ) (l : ℕ) : walkExp σ (l + 1) = walkExp σ l + kk (σ l) := rfl

theorem step_eq_pow (s : ℝ) : (if s = 1 then ω else conj ω) = ω ^ kk s := by
  unfold kk
  split_ifs <;> simp [conj_ω_eq_pow]

theorem walkVec_eq_pow (σ : ℕ → ℝ) (l : ℕ) : walkVec σ l = ω ^ walkExp σ l := by
  induction l with
  | zero => rfl
  | succ l ih =>
    rw [walkExp_succ, pow_add, ← ih, ← step_eq_pow]
    rfl

theorem walkExp_mono (σ : ℕ → ℝ) {i j : ℕ} (h : i ≤ j) : walkExp σ i ≤ walkExp σ j := by
  induction j, h using Nat.le_induction with
  | base => exact le_rfl
  | succ n _ ih => rw [walkExp_succ]; omega

theorem walkExp_add_of_const (σ : ℕ → ℝ) {i : ℕ} {s : ℝ} :
    ∀ d, (∀ k, i ≤ k → k < i + d → σ k = s) → walkExp σ (i + d) = walkExp σ i + d * kk s := by
  intro d
  induction d with
  | zero => intro _; simp
  | succ d ih =>
    intro h
    rw [← Nat.add_assoc, walkExp_succ, ih (fun k h1 h2 => h k h1 (by omega)),
      h (i + d) (by omega) (by omega)]
    ring

namespace DenseSetting

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
  {ι : Type*} [Fintype ι] (S : DenseSetting G ι)

/-- The exponent `r` of the pair `i ≤ j`: `u_j = u_i · ω^r`. -/
noncomputable def rr (i j : ℕ) : ℕ := walkExp S.σ j - walkExp S.σ i

theorem u0_eq_pow (l : ℕ) : S.u0 l = S.base * ω ^ walkExp S.σ l := by
  unfold u0; rw [walkVec_eq_pow]

theorem u0_ratio {i j : ℕ} (h : i ≤ j) : S.u0 j = S.u0 i * ω ^ S.rr i j := by
  rw [S.u0_eq_pow, S.u0_eq_pow, mul_assoc, ← pow_add, rr,
    Nat.add_sub_cancel' (walkExp_mono S.σ h)]

theorem rr_of_const {i j : ℕ} (hij : i ≤ j) {s : ℝ} (h : ∀ k, i ≤ k → k < j → S.σ k = s) :
    S.rr i j = (j - i) * kk s := by
  have := walkExp_add_of_const S.σ (i := i) (s := s) (j - i)
    (fun k h1 h2 => h k h1 (by omega))
  rw [Nat.add_sub_cancel' hij] at this
  unfold rr
  rw [this]
  omega

theorem u0_eq_iff {i j : ℕ} (h : i ≤ j) : S.u0 i = S.u0 j ↔ S.rr i j % 6 = 0 := by
  rw [S.u0_ratio h, ← ω_pow_eq_one_iff]
  constructor
  · intro h'
    have h'' : S.u0 i * ω ^ S.rr i j = S.u0 i * 1 := by rw [← h', mul_one]
    exact mul_left_cancel₀ (S.u0_ne_zero i) h''
  · intro h'
    rw [h', mul_one]

theorem norm_sub_u0 {i j : ℕ} (h : i ≤ j) : ‖S.u0 i - S.u0 j‖ = ‖1 - ω ^ S.rr i j‖ := by
  rw [S.u0_ratio h, show S.u0 i - S.u0 i * ω ^ S.rr i j = S.u0 i * (1 - ω ^ S.rr i j) by ring,
    norm_mul, S.norm_u0, one_mul]

theorem norm_sub_u0_eq_one_iff {i j : ℕ} (h : i ≤ j) :
    ‖S.u0 i - S.u0 j‖ = 1 ↔ S.rr i j % 6 = 1 ∨ S.rr i j % 6 = 5 := by
  rw [S.norm_sub_u0 h, norm_one_sub_ω_pow_eq_one_iff]

theorem u0_eq_mul_conj_iff {i j : ℕ} (h : i ≤ j) :
    S.u0 j = S.u0 i * conj ω ↔ S.rr i j % 6 = 5 := by
  rw [S.u0_ratio h, conj_ω_eq_pow]
  constructor
  · intro h'
    have := (ω_pow_eq_pow_iff _ _).1 (mul_left_cancel₀ (S.u0_ne_zero i) h')
    omega
  · intro h'
    rw [(ω_pow_eq_pow_iff (S.rr i j) 5).2 (by omega)]

/-- Distance one: `u_j = u_i ω` (`r ≡ 1`) or `u_j = u_i conj ω` (`r ≡ 5`). -/
theorem u0_unit_cases {i j : ℕ} (h : i ≤ j) (hu : ‖S.u0 i - S.u0 j‖ = 1) :
    (S.u0 j = S.u0 i * ω ∧ S.rr i j % 6 = 1) ∨ (S.u0 j = S.u0 i * conj ω ∧ S.rr i j % 6 = 5) := by
  rcases (S.norm_sub_u0_eq_one_iff h).1 hu with h1 | h5
  · left
    exact ⟨by rw [S.u0_ratio h, ω_pow_mod, h1, pow_one], h1⟩
  · right
    exact ⟨by rw [S.u0_ratio h, ω_pow_mod, h5, conj_ω_eq_pow], h5⟩

/-- Distances other than `0` and `1` are `√3` or `2`. -/
theorem norm_sub_u0_other {i j : ℕ} (h : i ≤ j) (h0 : S.rr i j % 6 ≠ 0)
    (h1 : S.rr i j % 6 ≠ 1) (h5 : S.rr i j % 6 ≠ 5) :
    ‖S.u0 i - S.u0 j‖ = Real.sqrt 3 ∨ ‖S.u0 i - S.u0 j‖ = 2 := by
  rw [S.norm_sub_u0 h]
  rcases norm_one_sub_ω_pow_cases (S.rr i j) with ⟨h', -⟩ | ⟨h', -⟩ | ⟨-, h'⟩ | ⟨-, h'⟩
  · exact absurd h' h0
  · omega
  · exact Or.inl h'
  · exact Or.inr h'

/-! ### Signs of the dense walk -/

theorem ε_ne_zero : S.ε ≠ 0 := by
  rcases S.ε_cases with h | h <;> rw [h] <;> norm_num

theorem σ_zero' : S.σ 0 = S.ε := by
  simp [σ, denseSign]

theorem σ_of_not_dvd (h : ¬ 3 ∣ S.m) (k : ℕ) : S.σ k = S.ε := by
  unfold σ denseSign
  rw [if_neg h, mul_one]

theorem σ_of_dvd (h : 3 ∣ S.m) {k : ℕ} (hk : k ≠ 0) : S.σ k = -S.ε := by
  unfold σ denseSign
  rw [if_pos h, if_neg hk]
  ring

theorem σ_sq (l : ℕ) : S.σ l * S.σ l = 1 := by
  rcases S.σ_cases l with h | h <;> rw [h] <;> norm_num

/-- **Normal form of a pair** `i < j`, `j - i ≥ 2`, of the dense walk: either all signs from `i`
on are equal and `r = (j - i)·k(σ_i)`; or the walk has a turn, `i = 0`, and
`r = k(ε) + (j - 1)·k(-ε)`. -/
theorem regime {i j : ℕ} (hij : i + 2 ≤ j) :
    ((∀ k, i ≤ k → S.σ k = S.σ i) ∧ S.rr i j = (j - i) * kk (S.σ i)) ∨
    (3 ∣ S.m ∧ i = 0 ∧ S.σ 0 = S.ε ∧ (∀ k, 1 ≤ k → S.σ k = -S.ε) ∧
      S.rr i j = kk S.ε + (j - 1) * kk (-S.ε)) := by
  by_cases h3 : 3 ∣ S.m
  · rcases Nat.eq_zero_or_pos i with rfl | hi
    · right
      have h1 : ∀ k, 1 ≤ k → S.σ k = -S.ε := fun k hk => S.σ_of_dvd h3 (by omega)
      refine ⟨h3, rfl, S.σ_zero', h1, ?_⟩
      have h2 := walkExp_add_of_const S.σ (i := 1) (s := -S.ε) (j - 1)
        (fun k hk _ => h1 k hk)
      rw [show 1 + (j - 1) = j by omega] at h2
      unfold rr
      rw [h2, walkExp_succ, walkExp_zero, S.σ_zero']
      omega
    · left
      have h1 : ∀ k, i ≤ k → S.σ k = S.σ i := fun k hk => by
        rw [S.σ_of_dvd h3 (by omega), S.σ_of_dvd h3 (by omega)]
      exact ⟨h1, S.rr_of_const (by omega) (fun k hk _ => h1 k hk)⟩
  · left
    have h1 : ∀ k, i ≤ k → S.σ k = S.σ i := fun k _ => by
      rw [S.σ_of_not_dvd h3, S.σ_of_not_dvd h3]
    exact ⟨h1, S.rr_of_const (by omega) (fun k hk _ => h1 k hk)⟩

/-- A ratio `u_j = ω^k u_i` determines `r mod 6`. -/
theorem rr_mod_of_eq {i j : ℕ} (hij : i ≤ j) {k : ℕ} (h : S.u0 j = ω ^ k * S.u0 i) :
    S.rr i j % 6 = k % 6 := by
  rw [S.u0_ratio hij, mul_comm (ω ^ k)] at h
  exact (ω_pow_eq_pow_iff _ _).1 (mul_left_cancel₀ (S.u0_ne_zero i) h)

/-! ### Flexes along `P` -/

theorem E_flex (x : ι → ℝ) {q : V → ℂ} (hq : q ∈ flexSpace G (S.p0 x)) {l : ℕ} (hl : l < S.m) :
    S.E x q l = 0 := by
  have h := hq (S.s l) (S.s (l + 1)) (S.s_adj l hl)
  unfold E
  rwa [S.p0_s x hl.le, S.p0_s x hl] at h

theorem X_eq_anc (x : ι → ℝ) {q : V → ℂ} (hq : q ∈ flexSpace G (S.p0 x)) {l : ℕ}
    (hl : l ≤ S.m) : S.X x q l = ⟪S.u x l, q (S.anc l)⟫_ℝ :=
  S.flex_spoke x hq hl (S.anc_mem_N hl)

end DenseSetting

end FaithfulUnitDistance
