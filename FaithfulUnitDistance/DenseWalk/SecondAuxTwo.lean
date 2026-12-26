module

public import FaithfulUnitDistance.DenseWalk.SecondAux

@[expose] public section

/-!
# Auxiliary algebra for Section 6.5 (Lemma 6.10)

The finite computation behind Lemma 6.10 of the paper, separated from the dense setting.

For two forward triples `O = {r₀ < r₁ < r₂}` and `O' = {s₀ < s₁ < s₂}` of positions, and
velocities whose coordinates along `O` (resp. `O'`) are rotations of each other by a third of a
turn, the mixed part of `Φ_ij` is the real number `twoSum`, a sum over the nine pairs `(r_g, s_h)`
of `pairTermR` (the paper's `-(4/√3) X_r T_s ... - (8/3) X_r X_s`).

* `twoSum_eq_zero`: if `O'` lies in one of the three gaps of `O` and no element of `O` is adjacent
  to an element of `O'`, the mixed part vanishes (the paper's case `𝒦 = 0`, `𝓛 = 𝒩 = 0`).
* `twoSum_exists_ne`: if `O, O'` interleave or are adjacent, some velocities give a non-zero
  mixed part.

## Lean route

The paper writes the mixed part as `-(4/3) c Re(v̄ v'(𝓛 - i√3 𝒦) + v v' 𝒩)` (37) and decides when
`𝓛 = i√3 𝒦` and `𝒩 = 0` by hand. Here the same complex form is used (`twoSum_eq_re`,
`twoSumC_rot`), with `𝓛 - i√3 𝒦` and `𝒩` normalised by `u_{r₀}`, `u_{s₀}`: they become
`sumA` and `sumB`, elements of `ℤ[ω]`. Their value depends only on, for each `h`, the number
`k_h` of elements of `O` below `s_h` and on whether `s_h` is adjacent to the element of `O` just
below or just above it (`local_state`). The finitely many cases are checked by evaluation in the
kernel (`check_all`, `decide +kernel`, Eisenstein integers encoded as pairs of integers, no
`native_decide`), and transported to `ℂ` by the evaluation map `ev`. This replaces the paper's
computation with `e(I)`, `e(I')` and with sixth roots of unity; the check needs only the
consistency of adjacency (two different `s_h` are not adjacent to the same element of `O` on the
same side).
-/

namespace FaithfulUnitDistance

namespace DenseSetting

open Finset Complex
open scoped ComplexConjugate

/-! ### Indicators and explicit sums -/

/-- The indicator `[p]` of a decidable proposition, as a real number. -/
def indR (p : Prop) [Decidable p] : ℝ := if p then 1 else 0

theorem indR_pos {p : Prop} [Decidable p] (h : p) : indR p = 1 := by simp [indR, h]

theorem indR_neg {p : Prop} [Decidable p] (h : ¬ p) : indR p = 0 := by simp [indR, h]

theorem indR_congr {p q : Prop} [Decidable p] [Decidable q] (h : p ↔ q) : indR p = indR q := by
  by_cases hp : p
  · rw [indR_pos hp, indR_pos (h.1 hp)]
  · rw [indR_neg hp, indR_neg (fun hq => hp (h.2 hq))]

theorem ite_eq_indR_mul {p : Prop} [Decidable p] (a : ℝ) :
    (if p then a else 0) = indR p * a := by
  by_cases hp : p <;> simp [indR, hp]

theorem indR_lt_add {a b : ℕ} (h : a ≠ b) : indR (b < a) + indR (a < b) = 1 := by
  rcases Nat.lt_or_gt_of_ne h with h' | h'
  · rw [indR_neg (show ¬ b < a by omega), indR_pos h']; ring
  · rw [indR_pos h', indR_neg (show ¬ a < b by omega)]; ring

theorem sum_triple (g : ℕ → ℝ) {a b c : ℕ} (hab : a < b) (hbc : b < c) :
    ∑ k ∈ ({a, b, c} : Finset ℕ), g k = g a + g b + g c := by
  rw [Finset.sum_insert (by simp only [Finset.mem_insert, Finset.mem_singleton]; omega),
    Finset.sum_pair (by omega)]
  ring

theorem prefix3 (f : ℕ → ℝ) {a b c : ℕ} (hab : a < b) (hbc : b < c) :
    (∑ k ∈ ({a, b, c} : Finset ℕ), if k < a then f k else 0) = 0 ∧
      (∑ k ∈ ({a, b, c} : Finset ℕ), if k < b then f k else 0) = f a ∧
      (∑ k ∈ ({a, b, c} : Finset ℕ), if k < c then f k else 0) = f a + f b := by
  refine ⟨?_, ?_, ?_⟩ <;> rw [sum_triple _ hab hbc]
  · rw [ite_eq_right (lt_irrefl a), ite_eq_right (show ¬ b < a by omega),
      ite_eq_right (show ¬ c < a by omega)]
    ring
  · rw [ite_eq_left hab, ite_eq_right (lt_irrefl b), ite_eq_right (show ¬ c < b by omega)]
    ring
  · rw [ite_eq_left (show a < c by omega), ite_eq_left hbc, ite_eq_right (lt_irrefl c)]
    ring

theorem cross3 (f : ℕ → ℝ) {a b c : ℕ} (hab : a < b) (hbc : b < c) (l : ℕ) :
    (∑ k ∈ ({a, b, c} : Finset ℕ), if k < l then f k else 0) =
      indR (a < l) * f a + indR (b < l) * f b + indR (c < l) * f c := by
  rw [sum_triple _ hab hbc, ite_eq_indR_mul, ite_eq_indR_mul, ite_eq_indR_mul]

/-- A function vanishing outside `{a, b, c}` is a combination of indicators. -/
theorem decomp3 (f : ℕ → ℝ) {k a b c : ℕ} (hab : a < b) (hbc : b < c)
    (h0 : k ≠ a → k ≠ b → k ≠ c → f k = 0) :
    f k = indR (k = a) * f a + indR (k = b) * f b + indR (k = c) * f c := by
  by_cases ha : k = a
  · rw [indR_pos ha, indR_neg (show ¬ k = b by omega), indR_neg (show ¬ k = c by omega), ha]
    ring
  · by_cases hb : k = b
    · rw [indR_neg ha, indR_pos hb, indR_neg (show ¬ k = c by omega), hb]
      ring
    · by_cases hc : k = c
      · rw [indR_neg ha, indR_neg hb, indR_pos hc, hc]
        ring
      · rw [h0 ha hb hc, indR_neg ha, indR_neg hb, indR_neg hc]
        ring

/-- A sum over `s` of a function vanishing off `P` is a sum over `P`. -/
theorem sum_eq_sum_ite_of_zero {f : ℕ → ℝ} {s P : Finset ℕ} {p : ℕ → Prop} [DecidablePred p]
    (hsub : ∀ k ∈ P, p k → k ∈ s) (hp : ∀ k ∈ s, p k) (h0 : ∀ k ∈ s, k ∉ P → f k = 0) :
    ∑ k ∈ s, f k = ∑ k ∈ P, if p k then f k else 0 := by
  rw [← Finset.sum_filter]
  symm
  apply Finset.sum_subset
  · intro k hk
    rw [Finset.mem_filter] at hk
    exact hsub k hk.1 hk.2
  · intro k hk hkn
    exact h0 k hk (fun hkP => hkn (Finset.mem_filter.2 ⟨hkP, hp k hk⟩))

/-! ### A third of a turn -/

/-- `Re(ω̄ ζ)` for `ζ = X + iT` and `ω = Rot(σ · 2π/3)`. -/
noncomputable def rotX (σ X T : ℝ) : ℝ := -X / 2 + σ * Real.sqrt 3 / 2 * T

/-- `Im(ω̄ ζ)` for `ζ = X + iT` and `ω = Rot(σ · 2π/3)`. -/
noncomputable def rotT (σ X T : ℝ) : ℝ := -T / 2 - σ * Real.sqrt 3 / 2 * X

/-- The pure part of a forward triple vanishes (Lemma 6.8 (iii) in the normal form used for two
anchors), and the coordinates of a triple sum to zero. -/
theorem triple_pure (σ X1 T1 X2 T2 X3 T3 : ℝ) (hσ : σ ^ 2 = 1) (hX2 : X2 = rotX σ X1 T1)
    (hT2 : T2 = rotT σ X1 T1) (hX3 : X3 = rotX σ X2 T2) (hT3 : T3 = rotT σ X2 T2) :
    (X1 ^ 2 / 3 - T1 ^ 2 - 2 * (σ * Real.sqrt 3 / 3) * X1 * T1) +
        (X2 ^ 2 / 3 - T2 ^ 2 - 2 * (σ * Real.sqrt 3 / 3) * X2 * T2) +
        (X3 ^ 2 / 3 - T3 ^ 2 - 2 * (σ * Real.sqrt 3 / 3) * X3 * T3) -
        4 * (σ * Real.sqrt 3 / 3) * (X1 * T2 + (X1 + X2) * T3) = 0 ∧
      X1 + X2 + X3 = 0 ∧ T1 + T2 + T3 = 0 := by
  have hr := sqrt3_sq
  subst hX3 hT3
  subst hX2 hT2
  unfold rotX rotT
  refine ⟨?_, ?_, ?_⟩
  · linear_combination
      (T1 ^ 2 * Real.sqrt 3 ^ 2 * σ ^ 4 / 48 + T1 ^ 2 * σ ^ 4 / 16 + 3 * T1 ^ 2 * σ ^ 2 / 8 -
        T1 * X1 * Real.sqrt 3 ^ 3 * σ ^ 5 / 24 - T1 * X1 * Real.sqrt 3 * σ ^ 5 / 8 +
        7 * T1 * X1 * Real.sqrt 3 * σ ^ 3 / 12 + 5 * X1 ^ 2 * Real.sqrt 3 ^ 2 * σ ^ 4 / 48 +
        5 * X1 ^ 2 * σ ^ 4 / 16 - 11 * X1 ^ 2 * σ ^ 2 / 24) * hr +
      (3 * T1 ^ 2 * σ ^ 2 / 16 + 21 * T1 ^ 2 / 16 - 3 * T1 * X1 * Real.sqrt 3 * σ ^ 3 / 8 +
        11 * T1 * X1 * Real.sqrt 3 * σ / 8 + 15 * X1 ^ 2 * σ ^ 2 / 16 - 7 * X1 ^ 2 / 16) * hσ
  · linear_combination (-X1 * σ ^ 2 / 4) * hr + (-3 * X1 / 4) * hσ
  · linear_combination (-T1 * σ ^ 2 / 4) * hr + (-3 * T1 / 4) * hσ

/-! ### The mixed part of `Φ_ij` -/

/-- The contribution of a pair `r ∈ O`, `s ∈ O'` to the mixed part of `Φ_ij / c`. -/
noncomputable def pairTermR (σ : ℝ) (r s : ℕ) (X T X' T' : ℝ) : ℝ :=
  -(4 * σ * Real.sqrt 3 / 3) * indR (r < s) * (X * T' - T * X') -
    8 / 3 * (indR (r + 1 = s) + indR (s + 1 = r)) * X * X'

/-- The mixed part of `Φ_ij / c` for two triples `{r₀, r₁, r₂}`, `{s₀, s₁, s₂}`. -/
noncomputable def twoSum (σ : ℝ) (r0 r1 r2 s0 s1 s2 : ℕ)
    (X0 T0 X1 T1 X2 T2 Y0 U0 Y1 U1 Y2 U2 : ℝ) : ℝ :=
  (pairTermR σ r0 s0 X0 T0 Y0 U0 + pairTermR σ r1 s0 X1 T1 Y0 U0 + pairTermR σ r2 s0 X2 T2 Y0 U0) +
    (pairTermR σ r0 s1 X0 T0 Y1 U1 + pairTermR σ r1 s1 X1 T1 Y1 U1 +
      pairTermR σ r2 s1 X2 T2 Y1 U1) +
    (pairTermR σ r0 s2 X0 T0 Y2 U2 + pairTermR σ r1 s2 X1 T1 Y2 U2 +
      pairTermR σ r2 s2 X2 T2 Y2 U2)

/-- `s` is adjacent to an element of `{r₀, r₁, r₂}`. -/
def AdjS (r0 r1 r2 s : ℕ) : Prop :=
  (r0 = s + 1 ∨ s = r0 + 1) ∨ (r1 = s + 1 ∨ s = r1 + 1) ∨ (r2 = s + 1 ∨ s = r2 + 1)

theorem not_adjS {r0 r1 r2 s : ℕ} (h : ¬ AdjS r0 r1 r2 s) :
    (¬ r0 + 1 = s ∧ ¬ s + 1 = r0) ∧ (¬ r1 + 1 = s ∧ ¬ s + 1 = r1) ∧
      (¬ r2 + 1 = s ∧ ¬ s + 1 = r2) := by
  unfold AdjS at h
  omega

/-- **The vanishing case of Lemma 6.10**: separated, non-adjacent triples. -/
theorem twoSum_eq_zero (σ : ℝ) {r0 r1 r2 s0 s1 s2 : ℕ} (h01 : r0 < r1) (h12 : r1 < r2)
    {X0 T0 X1 T1 X2 T2 Y0 U0 Y1 U1 Y2 U2 : ℝ}
    (hX : X0 + X1 + X2 = 0) (hT : T0 + T1 + T2 = 0) (hY : Y0 + Y1 + Y2 = 0)
    (hU : U0 + U1 + U2 = 0)
    (hna : ¬ AdjS r0 r1 r2 s0 ∧ ¬ AdjS r0 r1 r2 s1 ∧ ¬ AdjS r0 r1 r2 s2)
    (hni : ((s0 < r0 ∨ r2 < s0) ∧ (s1 < r0 ∨ r2 < s1) ∧ (s2 < r0 ∨ r2 < s2)) ∨
      ((r0 < s0 ∧ s0 < r1) ∧ (r0 < s1 ∧ s1 < r1) ∧ (r0 < s2 ∧ s2 < r1)) ∨
      ((r1 < s0 ∧ s0 < r2) ∧ (r1 < s1 ∧ s1 < r2) ∧ (r1 < s2 ∧ s2 < r2))) :
    twoSum σ r0 r1 r2 s0 s1 s2 X0 T0 X1 T1 X2 T2 Y0 U0 Y1 U1 Y2 U2 = 0 := by
  have col : ∀ s, ¬ AdjS r0 r1 r2 s → ∀ Y U : ℝ,
      pairTermR σ r0 s X0 T0 Y U + pairTermR σ r1 s X1 T1 Y U + pairTermR σ r2 s X2 T2 Y U =
        -(4 * σ * Real.sqrt 3 / 3) * (indR (r0 < s) * (X0 * U - T0 * Y) +
          indR (r1 < s) * (X1 * U - T1 * Y) + indR (r2 < s) * (X2 * U - T2 * Y)) := by
    intro s hs Y U
    obtain ⟨⟨a0, b0⟩, ⟨a1, b1⟩, ⟨a2, b2⟩⟩ := not_adjS hs
    unfold pairTermR
    rw [indR_neg a0, indR_neg b0, indR_neg a1, indR_neg b1, indR_neg a2, indR_neg b2]
    ring
  unfold twoSum
  rw [col s0 hna.1, col s1 hna.2.1, col s2 hna.2.2]
  rcases hni with ⟨c0, c1, c2⟩ | ⟨c0, c1, c2⟩ | ⟨c0, c1, c2⟩
  · have z : ∀ s Y U, (s < r0 ∨ r2 < s) → indR (r0 < s) * (X0 * U - T0 * Y) +
        indR (r1 < s) * (X1 * U - T1 * Y) + indR (r2 < s) * (X2 * U - T2 * Y) = 0 := by
      intro s Y U hs
      rcases hs with hs | hs
      · rw [indR_neg (show ¬ r0 < s by omega), indR_neg (show ¬ r1 < s by omega),
          indR_neg (show ¬ r2 < s by omega)]
        ring
      · rw [indR_pos (show r0 < s by omega), indR_pos (show r1 < s by omega), indR_pos hs]
        linear_combination U * hX - Y * hT
    rw [z s0 Y0 U0 c0, z s1 Y1 U1 c1, z s2 Y2 U2 c2]
    ring
  · rw [indR_pos c0.1, indR_neg (show ¬ r1 < s0 by omega), indR_neg (show ¬ r2 < s0 by omega),
      indR_pos c1.1, indR_neg (show ¬ r1 < s1 by omega), indR_neg (show ¬ r2 < s1 by omega),
      indR_pos c2.1, indR_neg (show ¬ r1 < s2 by omega), indR_neg (show ¬ r2 < s2 by omega)]
    linear_combination (-(4 * σ * Real.sqrt 3 / 3)) * (X0 * hU - T0 * hY)
  · rw [indR_pos (show r0 < s0 by omega), indR_pos c0.1, indR_neg (show ¬ r2 < s0 by omega),
      indR_pos (show r0 < s1 by omega), indR_pos c1.1, indR_neg (show ¬ r2 < s1 by omega),
      indR_pos (show r0 < s2 by omega), indR_pos c2.1, indR_neg (show ¬ r2 < s2 by omega)]
    linear_combination (-(4 * σ * Real.sqrt 3 / 3)) * ((X0 + X1) * hU - (T0 + T1) * hY)

/-! ### Eisenstein integers `a + bω`, `ω² = -1 - ω`, encoded as pairs -/

/-- Multiplication in `ℤ[ω]`. -/
def emul (x y : ℤ × ℤ) : ℤ × ℤ := (x.1 * y.1 - x.2 * y.2, x.1 * y.2 + x.2 * y.1 - x.2 * y.2)

/-- Powers in `ℤ[ω]`. -/
def epow (x : ℤ × ℤ) : ℕ → ℤ × ℤ
  | 0 => (1, 0)
  | n + 1 => emul (epow x n) x

/-- `ω`. -/
def eR : ℤ × ℤ := (0, 1)

/-- `ω̄ = -1 - ω`. -/
def eRB : ℤ × ℤ := (-1, -1)

/-- The coefficient of `ω^g ω̄^h` in `𝓛 - i√3 𝒦` (with `i√3 = ω - ω̄`, sign `-1 - 2ω = ω̄ - ω`),
for `s_h` with local state `(k, a)`. -/
def coefA (g k a : ℕ) : ℤ × ℤ :=
  (if g < k then (-1, -2) else (0, 0)) + (if a = 1 ∧ g + 1 = k then (1, 0) else (0, 0)) +
    (if a = 2 ∧ g = k then (1, 0) else (0, 0))

/-- The coefficient of `ω̄^g ω̄^h` in `𝒩`. -/
def coefB (g k a : ℕ) : ℤ × ℤ :=
  (if a = 1 ∧ g + 1 = k then (1, 0) else (0, 0)) + (if a = 2 ∧ g = k then (1, 0) else (0, 0))

/-- The contribution of `s_h` to `𝓛 - i√3 𝒦`. -/
def locA (h k a : ℕ) : ℤ × ℤ :=
  emul (epow eRB h) (emul (epow eR 0) (coefA 0 k a) + emul (epow eR 1) (coefA 1 k a) +
    emul (epow eR 2) (coefA 2 k a))

/-- The contribution of `s_h` to `𝒩`. -/
def locB (h k a : ℕ) : ℤ × ℤ :=
  emul (epow eRB h) (emul (epow eRB 0) (coefB 0 k a) + emul (epow eRB 1) (coefB 1 k a) +
    emul (epow eRB 2) (coefB 2 k a))

/-- The local states that can occur, with interleaving or adjacency. -/
abbrev so_validP (k0 k1 k2 a0 a1 a2 : ℕ) : Prop :=
  k0 ≤ k1 ∧ k1 ≤ k2 ∧ (a0 = 1 → 1 ≤ k0) ∧ (a1 = 1 → 1 ≤ k1) ∧ (a2 = 1 → 1 ≤ k2) ∧
    (a0 = 2 → k0 ≤ 2) ∧ (a1 = 2 → k1 ≤ 2) ∧ (a2 = 2 → k2 ≤ 2) ∧
    ¬ (k0 = k1 ∧ a0 = a1 ∧ a0 ≠ 0) ∧ ¬ (k1 = k2 ∧ a1 = a2 ∧ a1 ≠ 0) ∧
    ((¬ ((k0 = 0 ∨ k0 = 3) ∧ (k1 = 0 ∨ k1 = 3) ∧ (k2 = 0 ∨ k2 = 3)) ∧
        ¬ (k0 = 1 ∧ k1 = 1 ∧ k2 = 1) ∧ ¬ (k0 = 2 ∧ k1 = 2 ∧ k2 = 2)) ∨
      a0 ≠ 0 ∨ a1 ≠ 0 ∨ a2 ≠ 0)

/-- `(𝓛 - i√3 𝒦, 𝒩) ≠ 0`. -/
abbrev goodP (k0 k1 k2 a0 a1 a2 : ℕ) : Prop :=
  locA 0 k0 a0 + locA 1 k1 a1 + locA 2 k2 a2 ≠ 0 ∨
    locB 0 k0 a0 + locB 1 k1 a1 + locB 2 k2 a2 ≠ 0

/-- The finite check, by evaluation in the kernel. -/
theorem check_all : ((List.range 4).all fun k0 => (List.range 4).all fun k1 =>
    (List.range 4).all fun k2 => (List.range 3).all fun a0 => (List.range 3).all fun a1 =>
      (List.range 3).all fun a2 =>
        !decide (so_validP k0 k1 k2 a0 a1 a2) || decide (goodP k0 k1 k2 a0 a1 a2)) = true := by
  decide +kernel

theorem finite_check {k0 k1 k2 a0 a1 a2 : ℕ} (hk0 : k0 < 4) (hk1 : k1 < 4) (hk2 : k2 < 4)
    (ha0 : a0 < 3) (ha1 : a1 < 3) (ha2 : a2 < 3) (hv : so_validP k0 k1 k2 a0 a1 a2) :
    goodP k0 k1 k2 a0 a1 a2 := by
  have h := check_all
  simp only [List.all_eq_true, List.mem_range] at h
  have h' := h k0 hk0 k1 hk1 k2 hk2 a0 ha0 a1 ha1 a2 ha2
  rw [decide_eq_true hv, Bool.not_true, Bool.false_or] at h'
  exact of_decide_eq_true h'

/-! ### Evaluation `ℤ[ω] → ℂ` -/

/-- Evaluation of `a + bω` at a complex number `ρ`. -/
noncomputable def ev (ρ : ℂ) (z : ℤ × ℤ) : ℂ := (z.1 : ℂ) + (z.2 : ℂ) * ρ

theorem ev_add (ρ : ℂ) (z w : ℤ × ℤ) : ev ρ (z + w) = ev ρ z + ev ρ w := by
  simp only [ev, Prod.fst_add, Prod.snd_add, Int.cast_add]
  ring

theorem ev_emul {ρ : ℂ} (hρ : ρ ^ 2 = -1 - ρ) (z w : ℤ × ℤ) :
    ev ρ (emul z w) = ev ρ z * ev ρ w := by
  simp only [ev, emul]
  push_cast
  linear_combination (-((z.2 : ℂ) * (w.2 : ℂ))) * hρ

theorem ev_epow {ρ : ℂ} (hρ : ρ ^ 2 = -1 - ρ) (z : ℤ × ℤ) (n : ℕ) :
    ev ρ (epow z n) = ev ρ z ^ n := by
  induction n with
  | zero => simp [epow, ev]
  | succ n ih => rw [epow, ev_emul hρ, ih, pow_succ]

theorem ev_eR (ρ : ℂ) : ev ρ eR = ρ := by simp [ev, eR]

theorem ev_eRB (ρ : ℂ) : ev ρ eRB = -1 - ρ := by
  simp only [ev, eRB]
  push_cast
  ring

theorem ev_ite (ρ : ℂ) (c : Prop) [Decidable c] (z : ℤ × ℤ) :
    ev ρ (if c then z else (0, 0)) = (indR c : ℂ) * ev ρ z := by
  by_cases hc : c <;> simp [hc, indR, ev]

theorem ev_coefA (ρ : ℂ) (g k a : ℕ) :
    ev ρ (coefA g k a) = (indR (g < k) : ℂ) * (-1 - 2 * ρ) + (indR (a = 1 ∧ g + 1 = k) : ℂ) +
      (indR (a = 2 ∧ g = k) : ℂ) := by
  unfold coefA
  rw [ev_add, ev_add, ev_ite, ev_ite, ev_ite]
  simp only [ev]
  push_cast
  ring

theorem ev_coefB (ρ : ℂ) (g k a : ℕ) :
    ev ρ (coefB g k a) = (indR (a = 1 ∧ g + 1 = k) : ℂ) + (indR (a = 2 ∧ g = k) : ℂ) := by
  unfold coefB
  rw [ev_add, ev_ite, ev_ite]
  simp only [ev]
  push_cast
  ring

theorem ev_locA {ρ : ℂ} (hρ : ρ ^ 2 = -1 - ρ) (h k a : ℕ) :
    ev ρ (locA h k a) = (-1 - ρ) ^ h * (ρ ^ 0 * ev ρ (coefA 0 k a) +
      ρ ^ 1 * ev ρ (coefA 1 k a) + ρ ^ 2 * ev ρ (coefA 2 k a)) := by
  unfold locA
  simp only [ev_emul hρ, ev_add, ev_epow hρ, ev_eR, ev_eRB]

theorem ev_locB {ρ : ℂ} (hρ : ρ ^ 2 = -1 - ρ) (h k a : ℕ) :
    ev ρ (locB h k a) = (-1 - ρ) ^ h * ((-1 - ρ) ^ 0 * ev ρ (coefB 0 k a) +
      (-1 - ρ) ^ 1 * ev ρ (coefB 1 k a) + (-1 - ρ) ^ 2 * ev ρ (coefB 2 k a)) := by
  unfold locB
  simp only [ev_emul hρ, ev_add, ev_epow hρ, ev_eRB]

theorem ev_eq_zero {ρ : ℂ} (hρ : ρ.im ≠ 0) {z : ℤ × ℤ} (h : ev ρ z = 0) : z = 0 := by
  have him := congrArg Complex.im h
  have hre := congrArg Complex.re h
  simp only [ev, Complex.add_im, Complex.add_re, Complex.mul_im, Complex.mul_re,
    Complex.intCast_re, Complex.intCast_im, Complex.zero_im, Complex.zero_re, zero_mul,
    add_zero, zero_add, sub_zero] at him hre
  have h2 : (z.2 : ℝ) = 0 := (mul_eq_zero.1 him).resolve_right hρ
  rw [h2, zero_mul, add_zero] at hre
  have h2' : z.2 = 0 := by exact_mod_cast h2
  have h1' : z.1 = 0 := by exact_mod_cast hre
  exact Prod.ext h1' h2'

/-! ### The complex form of the mixed part -/

/-- The coefficient of `ū_r u_s v̄ v'` (the paper's `𝓛 - i√3 𝒦`, term by term). -/
noncomputable def cA (ρ : ℂ) (r s : ℕ) : ℂ :=
  (indR (r < s) : ℂ) * (-1 - 2 * ρ) + (indR (r + 1 = s) : ℂ) + (indR (s + 1 = r) : ℂ)

/-- The coefficient of `ū_r ū_s v v'` (the paper's `𝒩`, term by term). -/
noncomputable def cB (r s : ℕ) : ℂ := (indR (r + 1 = s) : ℂ) + (indR (s + 1 = r) : ℂ)

theorem cA_eq (ρ : ℂ) {r s g k a : ℕ} (h1 : r < s ↔ g < k) (h2 : r + 1 = s ↔ a = 1 ∧ g + 1 = k)
    (h3 : s + 1 = r ↔ a = 2 ∧ g = k) : cA ρ r s = ev ρ (coefA g k a) := by
  rw [ev_coefA, cA, indR_congr h1, indR_congr h2, indR_congr h3]

theorem cB_eq {r s g k a : ℕ} (ρ : ℂ) (h2 : r + 1 = s ↔ a = 1 ∧ g + 1 = k)
    (h3 : s + 1 = r ↔ a = 2 ∧ g = k) : cB r s = ev ρ (coefB g k a) := by
  rw [ev_coefB, cB, indR_congr h2, indR_congr h3]

/-- The complex term of a pair. -/
noncomputable def wT (ρ : ℂ) (r s : ℕ) (ζ ζ' : ℂ) : ℂ :=
  conj ζ * ζ' * cA ρ r s + ζ * ζ' * cB r s

theorem pairTermR_eq (σ : ℝ) {ρ : ℂ} (hre : ρ.re = -1 / 2) (him : ρ.im = σ * Real.sqrt 3 / 2)
    (r s : ℕ) (ζ ζ' : ℂ) :
    pairTermR σ r s ζ.re ζ.im ζ'.re ζ'.im = -(4 / 3) * (wT ρ r s ζ ζ').re := by
  have h1 : (-1 - 2 * ρ).re = 0 := by
    rw [Complex.sub_re, Complex.mul_re, hre, him]
    norm_num
  have h2 : (-1 - 2 * ρ).im = -(σ * Real.sqrt 3) := by
    rw [Complex.sub_im, Complex.mul_im, hre, him]
    norm_num
    ring
  unfold pairTermR wT cA cB
  simp only [Complex.add_re, Complex.mul_re, Complex.mul_im, Complex.conj_re, Complex.conj_im,
    Complex.ofReal_re, Complex.ofReal_im, Complex.add_im, h1, h2]
  ring

/-- The complex form of `twoSum`. -/
noncomputable def twoSumC (ρ : ℂ) (r0 r1 r2 s0 s1 s2 : ℕ) (z0 z1 z2 w0 w1 w2 : ℂ) : ℂ :=
  (wT ρ r0 s0 z0 w0 + wT ρ r1 s0 z1 w0 + wT ρ r2 s0 z2 w0) +
    (wT ρ r0 s1 z0 w1 + wT ρ r1 s1 z1 w1 + wT ρ r2 s1 z2 w1) +
    (wT ρ r0 s2 z0 w2 + wT ρ r1 s2 z1 w2 + wT ρ r2 s2 z2 w2)

theorem twoSum_eq_re (σ : ℝ) {ρ : ℂ} (hre : ρ.re = -1 / 2) (him : ρ.im = σ * Real.sqrt 3 / 2)
    (r0 r1 r2 s0 s1 s2 : ℕ) (z0 z1 z2 w0 w1 w2 : ℂ) :
    twoSum σ r0 r1 r2 s0 s1 s2 z0.re z0.im z1.re z1.im z2.re z2.im w0.re w0.im w1.re w1.im
        w2.re w2.im = -(4 / 3) * (twoSumC ρ r0 r1 r2 s0 s1 s2 z0 z1 z2 w0 w1 w2).re := by
  unfold twoSum twoSumC
  simp only [pairTermR_eq σ hre him, Complex.add_re]
  ring

/-- `𝓛 - i√3 𝒦`, normalised. -/
noncomputable def sumA (ρ : ℂ) (r0 r1 r2 s0 s1 s2 : ℕ) : ℂ :=
  (cA ρ r0 s0 + ρ * cA ρ r1 s0 + ρ ^ 2 * cA ρ r2 s0) +
    (-1 - ρ) * (cA ρ r0 s1 + ρ * cA ρ r1 s1 + ρ ^ 2 * cA ρ r2 s1) +
    (-1 - ρ) ^ 2 * (cA ρ r0 s2 + ρ * cA ρ r1 s2 + ρ ^ 2 * cA ρ r2 s2)

/-- `𝒩`, normalised. -/
noncomputable def sumB (ρ : ℂ) (r0 r1 r2 s0 s1 s2 : ℕ) : ℂ :=
  (cB r0 s0 + (-1 - ρ) * cB r1 s0 + (-1 - ρ) ^ 2 * cB r2 s0) +
    (-1 - ρ) * (cB r0 s1 + (-1 - ρ) * cB r1 s1 + (-1 - ρ) ^ 2 * cB r2 s1) +
    (-1 - ρ) ^ 2 * (cB r0 s2 + (-1 - ρ) * cB r1 s2 + (-1 - ρ) ^ 2 * cB r2 s2)

theorem twoSumC_rot {ρ : ℂ} (hconj : conj ρ = -1 - ρ) (r0 r1 r2 s0 s1 s2 : ℕ) (α β : ℂ) :
    twoSumC ρ r0 r1 r2 s0 s1 s2 α (conj ρ * α) (conj ρ * (conj ρ * α)) β (conj ρ * β)
        (conj ρ * (conj ρ * β)) =
      conj α * β * sumA ρ r0 r1 r2 s0 s1 s2 + α * β * sumB ρ r0 r1 r2 s0 s1 s2 := by
  unfold twoSumC wT sumA sumB
  simp only [map_mul, map_sub, map_neg, map_one, hconj]
  ring

/-- A real form `Re(ᾱ β A + α β B)` with `(A, B) ≠ 0` is not identically zero. -/
theorem exists_re_ne {A B : ℂ} (h : A ≠ 0 ∨ B ≠ 0) :
    ∃ α β : ℂ, (conj α * β * A + α * β * B).re ≠ 0 := by
  by_cases hAB : A + B = 0
  · have hA : A ≠ 0 := by
      rcases h with h | h
      · exact h
      · intro hA
        apply h
        linear_combination hAB - hA
    have hBA : Complex.I * (B - A) ≠ 0 := by
      refine mul_ne_zero Complex.I_ne_zero ?_
      intro h0
      apply hA
      linear_combination hAB / 2 - h0 / 2
    refine ⟨Complex.I, conj (Complex.I * (B - A)), ?_⟩
    have e : conj Complex.I * conj (Complex.I * (B - A)) * A +
        Complex.I * conj (Complex.I * (B - A)) * B =
          Complex.I * (B - A) * conj (Complex.I * (B - A)) := by
      rw [Complex.conj_I]
      ring
    rw [e, Complex.mul_conj, Complex.ofReal_re]
    exact (Complex.normSq_pos.2 hBA).ne'
  · refine ⟨1, conj (A + B), ?_⟩
    have e : conj 1 * conj (A + B) * A + 1 * conj (A + B) * B = (A + B) * conj (A + B) := by
      rw [map_one]
      ring
    rw [e, Complex.mul_conj, Complex.ofReal_re]
    exact (Complex.normSq_pos.2 hAB).ne'

/-! ### Local states -/

/-- The local state of `s ∉ {r₀ < r₁ < r₂}`: `k` elements of `O` lie below `s`; `a = 1` if
`s = r_{k-1} + 1`, `a = 2` if `s + 1 = r_k`, and `a = 0` otherwise. -/
theorem local_state {r0 r1 r2 s : ℕ} (hr1 : r0 + 3 ≤ r1) (hr2 : r1 + 3 ≤ r2) (h0 : s ≠ r0)
    (h1 : s ≠ r1) (h2 : s ≠ r2) :
    ∃ k a : ℕ, k < 4 ∧ a < 3 ∧ (a = 1 → 1 ≤ k) ∧ (a = 2 → k ≤ 2) ∧
      (r0 < s ↔ 0 < k) ∧ (r1 < s ↔ 1 < k) ∧ (r2 < s ↔ 2 < k) ∧
      (r0 + 1 = s ↔ a = 1 ∧ 0 + 1 = k) ∧ (r1 + 1 = s ↔ a = 1 ∧ 1 + 1 = k) ∧
      (r2 + 1 = s ↔ a = 1 ∧ 2 + 1 = k) ∧
      (s + 1 = r0 ↔ a = 2 ∧ 0 = k) ∧ (s + 1 = r1 ↔ a = 2 ∧ 1 = k) ∧
      (s + 1 = r2 ↔ a = 2 ∧ 2 = k) := by
  by_cases hA : r0 + 1 = s
  · exact ⟨1, 1, by omega⟩
  by_cases hB : r1 + 1 = s
  · exact ⟨2, 1, by omega⟩
  by_cases hC : r2 + 1 = s
  · exact ⟨3, 1, by omega⟩
  by_cases hD : s + 1 = r0
  · exact ⟨0, 2, by omega⟩
  by_cases hE : s + 1 = r1
  · exact ⟨1, 2, by omega⟩
  by_cases hF : s + 1 = r2
  · exact ⟨2, 2, by omega⟩
  by_cases hG : s < r0
  · exact ⟨0, 0, by omega⟩
  by_cases hH : s < r1
  · exact ⟨1, 0, by omega⟩
  by_cases hI : s < r2
  · exact ⟨2, 0, by omega⟩
  exact ⟨3, 0, by omega⟩

theorem ls_mono {r0 r1 r2 s s' k k' : ℕ} (hss : s < s') (hk : k < 4) (hk' : k' < 4)
    (i0 : r0 < s ↔ 0 < k) (i1 : r1 < s ↔ 1 < k) (i2 : r2 < s ↔ 2 < k)
    (j0 : r0 < s' ↔ 0 < k') (j1 : r1 < s' ↔ 1 < k') (j2 : r2 < s' ↔ 2 < k') : k ≤ k' := by
  omega

theorem ls_match {r0 r1 r2 s s' k k' a a' : ℕ} (hss : s < s') (hk : k < 4) (ha : a < 3)
    (hL : a = 1 → 1 ≤ k) (hR : a = 2 → k ≤ 2)
    (l0 : r0 + 1 = s ↔ a = 1 ∧ 0 + 1 = k) (l1 : r1 + 1 = s ↔ a = 1 ∧ 1 + 1 = k)
    (l2 : r2 + 1 = s ↔ a = 1 ∧ 2 + 1 = k)
    (m0 : s + 1 = r0 ↔ a = 2 ∧ 0 = k) (m1 : s + 1 = r1 ↔ a = 2 ∧ 1 = k)
    (m2 : s + 1 = r2 ↔ a = 2 ∧ 2 = k)
    (l0' : r0 + 1 = s' ↔ a' = 1 ∧ 0 + 1 = k') (l1' : r1 + 1 = s' ↔ a' = 1 ∧ 1 + 1 = k')
    (l2' : r2 + 1 = s' ↔ a' = 1 ∧ 2 + 1 = k')
    (m0' : s' + 1 = r0 ↔ a' = 2 ∧ 0 = k') (m1' : s' + 1 = r1 ↔ a' = 2 ∧ 1 = k')
    (m2' : s' + 1 = r2 ↔ a' = 2 ∧ 2 = k') : ¬ (k = k' ∧ a = a' ∧ a ≠ 0) := by
  rintro ⟨hkk, haa, ha0⟩
  subst hkk haa
  have : a = 1 ∨ a = 2 := by omega
  rcases this with rfl | rfl
  · have hk1 := hL rfl
    rcases (by omega : k = 1 ∨ k = 2 ∨ k = 3) with rfl | rfl | rfl
    · have e1 := l0.2 ⟨rfl, rfl⟩
      have e2 := l0'.2 ⟨rfl, rfl⟩
      omega
    · have e1 := l1.2 ⟨rfl, rfl⟩
      have e2 := l1'.2 ⟨rfl, rfl⟩
      omega
    · have e1 := l2.2 ⟨rfl, rfl⟩
      have e2 := l2'.2 ⟨rfl, rfl⟩
      omega
  · have hk2 := hR rfl
    rcases (by omega : k = 0 ∨ k = 1 ∨ k = 2) with rfl | rfl | rfl
    · have e1 := m0.2 ⟨rfl, rfl⟩
      have e2 := m0'.2 ⟨rfl, rfl⟩
      omega
    · have e1 := m1.2 ⟨rfl, rfl⟩
      have e2 := m1'.2 ⟨rfl, rfl⟩
      omega
    · have e1 := m2.2 ⟨rfl, rfl⟩
      have e2 := m2'.2 ⟨rfl, rfl⟩
      omega

theorem ls_pos {r0 r1 r2 s k : ℕ} (hk : k < 4) (h0 : s ≠ r0) (h1 : s ≠ r1) (h2 : s ≠ r2)
    (i0 : r0 < s ↔ 0 < k) (i1 : r1 < s ↔ 1 < k) (i2 : r2 < s ↔ 2 < k) :
    ((s < r0 ∨ r2 < s) ↔ (k = 0 ∨ k = 3)) ∧ ((r0 < s ∧ s < r1) ↔ k = 1) ∧
      ((r1 < s ∧ s < r2) ↔ k = 2) := by
  omega

theorem ls_adj {r0 r1 r2 s k a : ℕ}
    (l0 : r0 + 1 = s ↔ a = 1 ∧ 0 + 1 = k) (l1 : r1 + 1 = s ↔ a = 1 ∧ 1 + 1 = k)
    (l2 : r2 + 1 = s ↔ a = 1 ∧ 2 + 1 = k)
    (m0 : s + 1 = r0 ↔ a = 2 ∧ 0 = k) (m1 : s + 1 = r1 ↔ a = 2 ∧ 1 = k)
    (m2 : s + 1 = r2 ↔ a = 2 ∧ 2 = k) (h : AdjS r0 r1 r2 s) : a ≠ 0 := by
  unfold AdjS at h
  omega

/-- **The non-vanishing case of Lemma 6.10**: interleaving or adjacent triples. -/
theorem twoSum_exists_ne (σ : ℝ) (hσ : σ = 1 ∨ σ = -1) {r0 r1 r2 s0 s1 s2 : ℕ}
    (hr1 : r0 + 3 ≤ r1) (hr2 : r1 + 3 ≤ r2) (hs1 : s0 + 3 ≤ s1) (hs2 : s1 + 3 ≤ s2)
    (hd0 : s0 ≠ r0 ∧ s0 ≠ r1 ∧ s0 ≠ r2) (hd1 : s1 ≠ r0 ∧ s1 ≠ r1 ∧ s1 ≠ r2)
    (hd2 : s2 ≠ r0 ∧ s2 ≠ r1 ∧ s2 ≠ r2)
    (hIA : (¬ ((s0 < r0 ∨ r2 < s0) ∧ (s1 < r0 ∨ r2 < s1) ∧ (s2 < r0 ∨ r2 < s2)) ∧
        ¬ ((r0 < s0 ∧ s0 < r1) ∧ (r0 < s1 ∧ s1 < r1) ∧ (r0 < s2 ∧ s2 < r1)) ∧
        ¬ ((r1 < s0 ∧ s0 < r2) ∧ (r1 < s1 ∧ s1 < r2) ∧ (r1 < s2 ∧ s2 < r2))) ∨
      AdjS r0 r1 r2 s0 ∨ AdjS r0 r1 r2 s1 ∨ AdjS r0 r1 r2 s2) :
    ∃ X T X' T' : ℝ, twoSum σ r0 r1 r2 s0 s1 s2 X T (rotX σ X T) (rotT σ X T)
      (rotX σ (rotX σ X T) (rotT σ X T)) (rotT σ (rotX σ X T) (rotT σ X T)) X' T'
      (rotX σ X' T') (rotT σ X' T') (rotX σ (rotX σ X' T') (rotT σ X' T'))
      (rotT σ (rotX σ X' T') (rotT σ X' T')) ≠ 0 := by
  obtain ⟨k0, a0, hk0, ha0, hL0, hR0, i00, i10, i20, l00, l10, l20, m00, m10, m20⟩ :=
    local_state hr1 hr2 hd0.1 hd0.2.1 hd0.2.2
  obtain ⟨k1, a1, hk1, ha1, hL1, hR1, i01, i11, i21, l01, l11, l21, m01, m11, m21⟩ :=
    local_state hr1 hr2 hd1.1 hd1.2.1 hd1.2.2
  obtain ⟨k2, a2, hk2, ha2, hL2, hR2, i02, i12, i22, l02, l12, l22, m02, m12, m22⟩ :=
    local_state hr1 hr2 hd2.1 hd2.2.1 hd2.2.2
  have hv : so_validP k0 k1 k2 a0 a1 a2 := by
    refine ⟨ls_mono (by omega) hk0 hk1 i00 i10 i20 i01 i11 i21,
      ls_mono (by omega) hk1 hk2 i01 i11 i21 i02 i12 i22, hL0, hL1, hL2, hR0, hR1, hR2,
      ls_match (by omega) hk0 ha0 hL0 hR0 l00 l10 l20 m00 m10 m20 l01 l11 l21 m01 m11 m21,
      ls_match (by omega) hk1 ha1 hL1 hR1 l01 l11 l21 m01 m11 m21 l02 l12 l22 m02 m12 m22, ?_⟩
    rcases hIA with ⟨h1, h2, h3⟩ | hadj
    · left
      have p0 := ls_pos hk0 hd0.1 hd0.2.1 hd0.2.2 i00 i10 i20
      have p1 := ls_pos hk1 hd1.1 hd1.2.1 hd1.2.2 i01 i11 i21
      have p2 := ls_pos hk2 hd2.1 hd2.2.1 hd2.2.2 i02 i12 i22
      rw [p0.1, p1.1, p2.1] at h1
      rw [p0.2.1, p1.2.1, p2.2.1] at h2
      rw [p0.2.2, p1.2.2, p2.2.2] at h3
      exact ⟨h1, h2, h3⟩
    · right
      rcases hadj with h | h | h
      · exact Or.inl (ls_adj l00 l10 l20 m00 m10 m20 h)
      · exact Or.inr (Or.inl (ls_adj l01 l11 l21 m01 m11 m21 h))
      · exact Or.inr (Or.inr (ls_adj l02 l12 l22 m02 m12 m22 h))
  have hgood := finite_check hk0 hk1 hk2 ha0 ha1 ha2 hv
  obtain ⟨ρ, hre, him⟩ : ∃ ρ : ℂ, ρ.re = -1 / 2 ∧ ρ.im = σ * Real.sqrt 3 / 2 :=
    ⟨⟨-1 / 2, σ * Real.sqrt 3 / 2⟩, rfl, rfl⟩
  have hσ2 : σ ^ 2 = 1 := by rcases hσ with rfl | rfl <;> norm_num
  have hr := sqrt3_sq
  have hρ2 : ρ ^ 2 = -1 - ρ := by
    apply Complex.ext
    · simp only [sq, Complex.mul_re, Complex.sub_re, Complex.neg_re, Complex.one_re, hre, him]
      linear_combination (-σ ^ 2 / 4) * hr + (-3 / 4 : ℝ) * hσ2
    · simp only [sq, Complex.mul_im, Complex.sub_im, Complex.neg_im, Complex.one_im, hre, him]
      ring
  have hconj : conj ρ = -1 - ρ := by
    apply Complex.ext
    · simp only [Complex.conj_re, Complex.sub_re, Complex.neg_re, Complex.one_re, hre]
      ring
    · simp only [Complex.conj_im, Complex.sub_im, Complex.neg_im, Complex.one_im]
      ring
  have hρim : ρ.im ≠ 0 := by
    rw [him]
    exact div_ne_zero (mul_ne_zero (by rcases hσ with rfl | rfl <;> norm_num) sqrt3_ne_zero)
      two_ne_zero
  have hA : sumA ρ r0 r1 r2 s0 s1 s2 = ev ρ (locA 0 k0 a0 + locA 1 k1 a1 + locA 2 k2 a2) := by
    rw [ev_add, ev_add, ev_locA hρ2, ev_locA hρ2, ev_locA hρ2]
    unfold sumA
    rw [cA_eq ρ i00 l00 m00, cA_eq ρ i10 l10 m10, cA_eq ρ i20 l20 m20,
      cA_eq ρ i01 l01 m01, cA_eq ρ i11 l11 m11, cA_eq ρ i21 l21 m21,
      cA_eq ρ i02 l02 m02, cA_eq ρ i12 l12 m12, cA_eq ρ i22 l22 m22]
    ring
  have hB : sumB ρ r0 r1 r2 s0 s1 s2 = ev ρ (locB 0 k0 a0 + locB 1 k1 a1 + locB 2 k2 a2) := by
    rw [ev_add, ev_add, ev_locB hρ2, ev_locB hρ2, ev_locB hρ2]
    unfold sumB
    rw [cB_eq ρ l00 m00, cB_eq ρ l10 m10, cB_eq ρ l20 m20,
      cB_eq ρ l01 m01, cB_eq ρ l11 m11, cB_eq ρ l21 m21,
      cB_eq ρ l02 m02, cB_eq ρ l12 m12, cB_eq ρ l22 m22]
    ring
  have hAB : sumA ρ r0 r1 r2 s0 s1 s2 ≠ 0 ∨ sumB ρ r0 r1 r2 s0 s1 s2 ≠ 0 := by
    rcases hgood with h | h
    · exact Or.inl (fun h0 => h (ev_eq_zero hρim (hA ▸ h0)))
    · exact Or.inr (fun h0 => h (ev_eq_zero hρim (hB ▸ h0)))
  obtain ⟨α, β, hαβ⟩ := exists_re_ne hAB
  have hrX : ∀ ζ : ℂ, rotX σ ζ.re ζ.im = (conj ρ * ζ).re := by
    intro ζ
    rw [hconj]
    simp only [rotX, Complex.mul_re, Complex.sub_re, Complex.neg_re, Complex.one_re,
      Complex.sub_im, Complex.neg_im, Complex.one_im, hre, him]
    ring
  have hrT : ∀ ζ : ℂ, rotT σ ζ.re ζ.im = (conj ρ * ζ).im := by
    intro ζ
    rw [hconj]
    simp only [rotT, Complex.mul_im, Complex.sub_re, Complex.neg_re, Complex.one_re,
      Complex.sub_im, Complex.neg_im, Complex.one_im, hre, him]
    ring
  refine ⟨α.re, α.im, β.re, β.im, ?_⟩
  rw [hrX α, hrT α, hrX (conj ρ * α), hrT (conj ρ * α), hrX β, hrT β, hrX (conj ρ * β),
    hrT (conj ρ * β), twoSum_eq_re σ hre him, twoSumC_rot hconj]
  exact mul_ne_zero (by norm_num) hαβ

end DenseSetting

end FaithfulUnitDistance
