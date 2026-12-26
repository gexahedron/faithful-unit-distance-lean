module

public import FaithfulUnitDistance.Basic.Chart
public import FaithfulUnitDistance.Graphs.Named
public import FaithfulUnitDistance.Exceptional.Stress
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.FinCases
public import Mathlib.Tactic.Linarith

@[expose] public section

/-!
# The Petersen graph (Proposition 9.1 of the paper)

Let `R = (2 sin 36°)⁻¹`, `r = (2 sin 72°)⁻¹`, `a_j = R e(72° j + 90°)` and `b_j = r e(72° j + 180°)`
for `j ∈ ℤ/5`, where `e(θ) = (cos θ, sin θ)`. With the edges `a_j a_{j+1}`, `b_j b_{j+2}` and `a_j b_j`
these ten points form a faithful unit-distance drawing of the Petersen graph, and the drawing is a
regular placement.

## Lean encoding and deviations from the paper

* Angles are in radians: `72° j + 90° = 2π j / 5 + π / 2`. The vertices of the paper's drawing are
  indexed by `Vtx = Fin 2 × Fin 5`, `(0, j)` being `a_j` and `(1, j)` being `b_j`; `graph` is the
  graph with the paper's edges. The labelling `label` (`a_j ↦ {2j, 2j+1}`, `b_j ↦ {2j+2, 2j+4}`) is
  an isomorphism `labelIso : graph ≃g petersenGraph` with the Kneser graph of `Graphs/Named.lean`,
  and `placement` is the paper's drawing transported along it.
* All coordinates lie in `ℚ(σ)`, `σ = sin 36°`, a root of `16 σ⁴ - 20 σ² + 5`
  (`σ_poly`). `point_eq_pt` rewrites the paper's points in these coordinates. The paper's
  distance computations (`|a_j - a_k| = 2R |sin(36°(k-j))|`, …, `R² + r² = 1`) are replaced by a
  direct check of all `45` pairs in these coordinates, using `σ_poly` and the bounds
  `0.58778 < σ < 0.58779` (`pt_adj_norm`, `pt_nonadj_norm`).
* Regularity follows the paper's proof: a self-stress `ω` is written as `x_j = ω(a_j a_{j+1})`,
  `y_j = ω(a_j b_j)`, `z_j = ω(b_j b_{j+2})`; the equation at `a_j`, rotated by `-72° j - 90°`,
  gives `(x_j + x_{j-1}) cos 54° + R y_j = 0` and `(x_{j-1} - x_j) sin 54° - r y_j = 0`
  (`cos 54° = σ`, `sin 54° = cos 36° = (3 - 4σ²)/2`); eliminating `y_j` gives
  `x_j (sin 54° - ρ cos 54°) = x_{j-1} (sin 54° + ρ cos 54°)` with `ρ = r / R = 2 - 4σ²`;
  both brackets are positive and the second is larger, so going once around the pentagon
  all `x_j` vanish (`cyclic_zero`); then `y_j = 0`, and at `b_j` the two remaining vectors are
  linearly independent (their determinant is `σ`), so `z_j = 0`. The rotations are applied as
  explicit linear combinations of the real and imaginary parts of the stress equations.
* The criterion "only the zero self-stress ⇒ regular" is `isRegular_of_selfStress_equiv`
  (`Exceptional/Stress.lean`).
-/

namespace FaithfulUnitDistance

namespace PetersenDrawing

open Real

/-! ## The number `σ = sin 36°` -/

/-- `σ = sin 36°`. -/
noncomputable def σ : ℝ := Real.sin (π / 5)

theorem sqrt_five_eq : √5 = 5 - 8 * σ ^ 2 := by
  have hc := Real.cos_pi_div_five
  have hsc := Real.sin_sq_add_cos_sq (π / 5)
  have h5 : √5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  rw [hc] at hsc
  unfold σ
  linear_combination 8 * hsc - (1 / 2) * h5

/-- `σ` is a root of `16 X⁴ - 20 X² + 5`. -/
theorem σ_poly : 16 * σ ^ 4 - 20 * σ ^ 2 + 5 = 0 := by
  have h5 : √5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  rw [sqrt_five_eq] at h5
  linear_combination (1 / 4) * h5

theorem σ_poly_mul (k : ℕ) : σ ^ k * (16 * σ ^ 4 - 20 * σ ^ 2 + 5) = 0 := by
  rw [σ_poly, mul_zero]

/-- `cos 36° = (3 - 4σ²)/2`. -/
theorem cos_pi_div_five_eq : Real.cos (π / 5) = (3 - 4 * σ ^ 2) / 2 := by
  rw [Real.cos_pi_div_five, sqrt_five_eq]
  ring

theorem σ_pos : 0 < σ :=
  Real.sin_pos_of_pos_of_lt_pi (by positivity) (by linarith [Real.pi_pos])

theorem σ_bounds : 0.58778 < σ ∧ σ < 0.58779 := by
  have h5 : √5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  have h5n : 0 ≤ √5 := Real.sqrt_nonneg 5
  have hlo : 2.23606 < √5 := by nlinarith
  have hhi : √5 < 2.23607 := by nlinarith
  have hs := sqrt_five_eq
  have hp := σ_pos
  constructor <;> nlinarith

theorem σ_sq_bounds : 0.34548 < σ ^ 2 ∧ σ ^ 2 < 0.34550 := by
  obtain ⟨h1, h2⟩ := σ_bounds
  constructor <;> nlinarith

theorem σ_cube_bounds : 0.20306 < σ ^ 3 ∧ σ ^ 3 < 0.20309 := by
  obtain ⟨h1, h2⟩ := σ_bounds
  obtain ⟨h3, h4⟩ := σ_sq_bounds
  have : σ ^ 3 = σ ^ 2 * σ := by ring
  rw [this]
  constructor <;> nlinarith

/-- `sin 72° = 2 sin 36° cos 36°`. -/
theorem sin_two_pi_div_five : Real.sin (2 * π / 5) = σ * (3 - 4 * σ ^ 2) := by
  rw [show 2 * π / 5 = 2 * (π / 5) by ring, Real.sin_two_mul, cos_pi_div_five_eq]
  unfold σ
  ring

/-- `cos 72° = 1 - 2 sin² 36°`. -/
theorem cos_two_pi_div_five : Real.cos (2 * π / 5) = 1 - 2 * σ ^ 2 := by
  rw [show 2 * π / 5 = 2 * (π / 5) by ring, Real.cos_two_mul, cos_pi_div_five_eq]
  linear_combination (1 / 2) * σ_poly

/-! ## The paper's drawing -/

/-- `e(θ) = (cos θ, sin θ)`. -/
noncomputable def e (θ : ℝ) : ℂ := ⟨Real.cos θ, Real.sin θ⟩

/-- `R = (2 sin 36°)⁻¹`. -/
noncomputable def R : ℝ := (2 * Real.sin (π / 5))⁻¹

/-- `r = (2 sin 72°)⁻¹`. -/
noncomputable def r : ℝ := (2 * Real.sin (2 * π / 5))⁻¹

/-- `a_j = R e(72° j + 90°)`. -/
noncomputable def a (j : Fin 5) : ℂ := (R : ℂ) * e (2 * π / 5 * (j.val : ℝ) + π / 2)

/-- `b_j = r e(72° j + 180°)`. -/
noncomputable def b (j : Fin 5) : ℂ := (r : ℂ) * e (2 * π / 5 * (j.val : ℝ) + π)

/-- The ten vertices of the drawing: `(0, j)` is `a_j` and `(1, j)` is `b_j`. -/
abbrev Vtx := Fin 2 × Fin 5

/-- The paper's ten points. -/
noncomputable def point : Vtx → ℂ
  | (0, j) => a j
  | (1, j) => b j

/-- The paper's edges `a_j a_{j+1}`, `b_j b_{j+2}` and `a_j b_j`. -/
def Adj (x y : Vtx) : Prop :=
  (x.1 = 0 ∧ y.1 = 0 ∧ (y.2 = x.2 + 1 ∨ x.2 = y.2 + 1)) ∨
    (x.1 = 1 ∧ y.1 = 1 ∧ (y.2 = x.2 + 2 ∨ x.2 = y.2 + 2)) ∨ (x.1 ≠ y.1 ∧ x.2 = y.2)

instance : DecidableRel Adj := fun x y => by unfold Adj; infer_instance

theorem adj_symm : ∀ x y : Vtx, Adj x y → Adj y x := by decide

theorem adj_irrefl : ∀ x : Vtx, ¬ Adj x x := by decide

/-- The graph with the paper's edges. -/
def graph : SimpleGraph Vtx where
  Adj := Adj
  symm := ⟨fun x y h => adj_symm x y h⟩
  loopless := ⟨fun x h => adj_irrefl x h⟩

instance : DecidableRel graph.Adj := inferInstanceAs (DecidableRel Adj)

/-! ## The labelling by `2`-subsets of `Fin 5` -/

/-- `a_j ↦ {2j, 2j+1}` and `b_j ↦ {2j+2, 2j+4}`. -/
def labelSet (x : Vtx) : Finset (Fin 5) :=
  if x.1 = 0 then {2 * x.2, 2 * x.2 + 1} else {2 * x.2 + 2, 2 * x.2 + 4}

theorem labelSet_card : ∀ x, (labelSet x).card = 2 := by decide

/-- The labelling of the drawing's vertices by the vertices of `petersenGraph`. -/
def label (x : Vtx) : PetersenVertex := ⟨labelSet x, labelSet_card x⟩

theorem labelSet_injective : ∀ x y : Vtx, labelSet x = labelSet y → x = y := by decide

theorem label_injective : Function.Injective label := fun x y h =>
  labelSet_injective x y (congrArg Subtype.val h)

theorem card_petersenVertex : Fintype.card PetersenVertex = 10 := by decide

theorem label_bijective : Function.Bijective label := by
  rw [Fintype.bijective_iff_injective_and_card]
  exact ⟨label_injective, by rw [card_petersenVertex]; rfl⟩

theorem label_adj (x y : Vtx) : petersenGraph.Adj (label x) (label y) ↔ graph.Adj x y := by
  revert x y
  decide

/-- The labelling as an equivalence. -/
noncomputable def labelEquiv : Vtx ≃ PetersenVertex := Equiv.ofBijective label label_bijective

theorem labelEquiv_apply (x : Vtx) : labelEquiv x = label x := rfl

/-- The edges `a_j a_{j+1}`, `b_j b_{j+2}`, `a_j b_j` form the Petersen graph. -/
noncomputable def labelIso : graph ≃g petersenGraph where
  toEquiv := labelEquiv
  map_rel_iff' := label_adj _ _

/-- The paper's drawing on the vertices of `petersenGraph`. -/
noncomputable def placement (v : PetersenVertex) : ℂ := point (labelEquiv.symm v)

theorem placement_label (x : Vtx) : placement (label x) = point x := by
  rw [placement, ← labelEquiv_apply, Equiv.symm_apply_apply]

/-! ## Explicit coordinates -/

/-- `cos (72° j)`. -/
noncomputable def C : Fin 5 → ℝ
  | 0 => 1
  | 1 => 1 - 2 * σ ^ 2
  | 2 => -((3 - 4 * σ ^ 2) / 2)
  | 3 => -((3 - 4 * σ ^ 2) / 2)
  | 4 => 1 - 2 * σ ^ 2

/-- `sin (72° j)`. -/
noncomputable def S : Fin 5 → ℝ
  | 0 => 0
  | 1 => σ * (3 - 4 * σ ^ 2)
  | 2 => σ
  | 3 => -σ
  | 4 => -(σ * (3 - 4 * σ ^ 2))

theorem cos_sin_table (j : Fin 5) :
    Real.cos (2 * π / 5 * (j.val : ℝ)) = C j ∧ Real.sin (2 * π / 5 * (j.val : ℝ)) = S j := by
  fin_cases j
  · show Real.cos (2 * π / 5 * ((0 : ℕ) : ℝ)) = C 0 ∧ Real.sin (2 * π / 5 * ((0 : ℕ) : ℝ)) = S 0
    simp [C, S]
  · show Real.cos (2 * π / 5 * ((1 : ℕ) : ℝ)) = C 1 ∧ Real.sin (2 * π / 5 * ((1 : ℕ) : ℝ)) = S 1
    rw [Nat.cast_one, mul_one]
    exact ⟨cos_two_pi_div_five, sin_two_pi_div_five⟩
  · show Real.cos (2 * π / 5 * ((2 : ℕ) : ℝ)) = C 2 ∧ Real.sin (2 * π / 5 * ((2 : ℕ) : ℝ)) = S 2
    rw [show 2 * π / 5 * ((2 : ℕ) : ℝ) = π - π / 5 by push_cast; ring, Real.cos_pi_sub,
      Real.sin_pi_sub, cos_pi_div_five_eq]
    exact ⟨rfl, rfl⟩
  · show Real.cos (2 * π / 5 * ((3 : ℕ) : ℝ)) = C 3 ∧ Real.sin (2 * π / 5 * ((3 : ℕ) : ℝ)) = S 3
    rw [show 2 * π / 5 * ((3 : ℕ) : ℝ) = π / 5 + π by push_cast; ring, Real.cos_add_pi,
      Real.sin_add_pi, cos_pi_div_five_eq]
    exact ⟨rfl, rfl⟩
  · show Real.cos (2 * π / 5 * ((4 : ℕ) : ℝ)) = C 4 ∧ Real.sin (2 * π / 5 * ((4 : ℕ) : ℝ)) = S 4
    rw [show 2 * π / 5 * ((4 : ℕ) : ℝ) = -(2 * π / 5) + 2 * π by push_cast; ring,
      Real.cos_add_two_pi, Real.sin_add_two_pi, Real.cos_neg, Real.sin_neg, cos_two_pi_div_five,
      sin_two_pi_div_five]
    exact ⟨rfl, rfl⟩

theorem R_eq : R = 2 * σ - 8 / 5 * σ ^ 3 := by
  have h : 2 * σ * (2 * σ - 8 / 5 * σ ^ 3) = 1 := by linear_combination (-1 / 5) * σ_poly
  exact (eq_inv_of_mul_eq_one_right h).symm

theorem r_eq : r = 2 * σ - 16 / 5 * σ ^ 3 := by
  have h : 2 * (σ * (3 - 4 * σ ^ 2)) * (2 * σ - 16 / 5 * σ ^ 3) = 1 := by
    linear_combination (8 / 5 * σ ^ 2 - 1 / 5) * σ_poly
  rw [r, sin_two_pi_div_five]
  exact (eq_inv_of_mul_eq_one_right h).symm

theorem a_eq (j : Fin 5) : a j = ⟨R * -S j, R * C j⟩ := by
  obtain ⟨hc, hs⟩ := cos_sin_table j
  apply Complex.ext <;>
    simp [a, e, Real.cos_add_pi_div_two, Real.sin_add_pi_div_two, hc, hs]

theorem b_eq (j : Fin 5) : b j = ⟨r * -C j, r * -S j⟩ := by
  obtain ⟨hc, hs⟩ := cos_sin_table j
  apply Complex.ext <;>
    simp [b, e, Real.cos_add_pi, Real.sin_add_pi, hc, hs]

/-- The drawing in coordinates in `ℚ(σ)`. -/
noncomputable def pt : Vtx → ℂ
  | (0, 0) => ⟨0, 2 * σ - 8 / 5 * σ ^ 3⟩
  | (0, 1) => ⟨2 * σ ^ 2 - 3 / 2, σ - 8 / 5 * σ ^ 3⟩
  | (0, 2) => ⟨-1 / 2, 12 / 5 * σ ^ 3 - 2 * σ⟩
  | (0, 3) => ⟨1 / 2, 12 / 5 * σ ^ 3 - 2 * σ⟩
  | (0, 4) => ⟨3 / 2 - 2 * σ ^ 2, σ - 8 / 5 * σ ^ 3⟩
  | (1, 0) => ⟨16 / 5 * σ ^ 3 - 2 * σ, 0⟩
  | (1, 1) => ⟨-4 / 5 * σ ^ 3, -1 / 2⟩
  | (1, 2) => ⟨σ - 4 / 5 * σ ^ 3, 2 * σ ^ 2 - 1⟩
  | (1, 3) => ⟨σ - 4 / 5 * σ ^ 3, 1 - 2 * σ ^ 2⟩
  | (1, 4) => ⟨-4 / 5 * σ ^ 3, 1 / 2⟩

theorem point_eq_pt (x : Vtx) : point x = pt x := by
  have h0 := σ_poly
  have h1 := σ_poly_mul 1
  have h2 := σ_poly_mul 2
  obtain ⟨i, j⟩ := x
  fin_cases i <;> fin_cases j <;>
    simp only [Fin.reduceFinMk, point, pt, a_eq, b_eq, R_eq, r_eq, C, S, Complex.ext_iff] <;>
    constructor <;> linarith

/-! ## Faithfulness -/

theorem pt_adj_norm : ∀ x y : Vtx, graph.Adj x y → ‖pt x - pt y‖ = 1 := by
  have h0 := σ_poly
  have h1 := σ_poly_mul 1
  have h2 := σ_poly_mul 2
  rintro ⟨i, j⟩ ⟨k, l⟩ h
  rw [norm_eq_one_iff_re_im]
  fin_cases i <;> fin_cases j <;> fin_cases k <;> fin_cases l <;>
    first
    | exact absurd h (by decide)
    | (simp only [pt, Complex.sub_re, Complex.sub_im]; linarith)

set_option maxHeartbeats 4000000 in
theorem pt_nonadj_norm : ∀ x y : Vtx, x ≠ y → ¬ graph.Adj x y →
    ‖pt x - pt y‖ ≠ 1 ∧ ‖pt x - pt y‖ ≠ 0 := by
  have h0 := σ_poly
  have h1 := σ_poly_mul 1
  have h2 := σ_poly_mul 2
  obtain ⟨hs1, hs1'⟩ := σ_bounds
  obtain ⟨hs2, hs2'⟩ := σ_sq_bounds
  obtain ⟨hs3, hs3'⟩ := σ_cube_bounds
  rintro ⟨i, j⟩ ⟨k, l⟩ hne h
  rw [Ne, Ne, norm_eq_one_iff_re_im, norm_eq_zero_iff_re_im]
  fin_cases i <;> fin_cases j <;> fin_cases k <;> fin_cases l <;>
    first
    | exact absurd rfl hne
    | exact absurd (by decide) h
    | (simp only [pt, Complex.sub_re, Complex.sub_im]
       constructor <;> intro hc <;> linarith)

theorem pt_injective : Function.Injective pt := by
  intro x y hxy
  by_contra hne
  have h0 : ‖pt x - pt y‖ = 0 := by rw [hxy, sub_self, norm_zero]
  by_cases hadj : graph.Adj x y
  · rw [pt_adj_norm x y hadj] at h0
    exact one_ne_zero h0
  · exact (pt_nonadj_norm x y hne hadj).2 h0

/-! ## Regularity -/

/-- Going once around the pentagon (the proof of Proposition 9.1): if
`α x_j = β x_{j-1}` for all `j ∈ ℤ/5` with `0 < α < β`, then `|x_j| ≥ |x_{j-1}|` with equality only
if `x_{j-1} = 0`, so all `x_j` vanish. -/
theorem cyclic_zero {α β x0 x1 x2 x3 x4 : ℝ} (hα : 0 < α) (hαβ : α < β)
    (h1 : α * x1 = β * x0) (h2 : α * x2 = β * x1) (h3 : α * x3 = β * x2) (h4 : α * x4 = β * x3)
    (h0 : α * x0 = β * x4) : x0 = 0 ∧ x1 = 0 ∧ x2 = 0 ∧ x3 = 0 ∧ x4 = 0 := by
  have hβ : 0 < β := hα.trans hαβ
  have habs : ∀ u v : ℝ, α * v = β * u → α * |v| = β * |u| := by
    intro u v h
    rw [← abs_of_pos hα, ← abs_of_pos hβ, ← abs_mul, ← abs_mul, h]
  have hmono : ∀ u v : ℝ, α * v = β * u → |u| ≤ |v| := by
    intro u v h
    have e := habs u v h
    have hu := abs_nonneg u
    nlinarith
  have e1 := hmono _ _ h1
  have e2 := hmono _ _ h2
  have e3 := hmono _ _ h3
  have e4 := hmono _ _ h4
  have e0 := hmono _ _ h0
  have hz : ∀ u v : ℝ, α * v = β * u → |u| = |v| → u = 0 := by
    intro u v h huv
    have e := habs u v h
    rw [← huv] at e
    have : (β - α) * |u| = 0 := by linarith
    rcases mul_eq_zero.mp this with h' | h'
    · exact absurd h' (by linarith)
    · exact abs_eq_zero.mp h'
  refine ⟨hz _ _ h1 (by linarith), hz _ _ h2 (by linarith), hz _ _ h3 (by linarith),
    hz _ _ h4 (by linarith), hz _ _ h0 (by linarith)⟩

set_option maxHeartbeats 4000000 in
/-- Every self-stress of the paper's drawing vanishes. -/
theorem selfStress_eq_zero (ω : Vtx → Vtx → ℝ) (hsymm : ∀ i j, ω i j = ω j i)
    (hnon : ∀ i j, ¬ graph.Adj i j → ω i j = 0)
    (hst : ∀ i, ∑ j, (ω i j : ℂ) * (pt i - pt j) = 0) :
    ∀ i j, graph.Adj i j → ω i j = 0 := by
  have hm := σ_poly
  obtain ⟨hs1, hs1'⟩ := σ_bounds
  obtain ⟨hs2, hs2'⟩ := σ_sq_bounds
  obtain ⟨hs3, hs3'⟩ := σ_cube_bounds
  have hnon' : ∀ i j, ¬ graph.Adj i j → (ω i j : ℂ) = 0 := fun i j h => by
    rw [hnon i j h, Complex.ofReal_zero]
  -- the stress equation at `a_0`
  have ea0 := hst (0, 0)
  simp (disch := decide) only [Fintype.sum_prod_type, Fin.sum_univ_two, Fin.sum_univ_five, hnon', zero_mul, zero_add, add_zero] at ea0
  rw [hsymm (0, 0) (0, 4)] at ea0
  have ea0r := congrArg Complex.re ea0
  have ea0i := congrArg Complex.im ea0
  simp only [pt, Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.sub_re, Complex.sub_im, Complex.zero_re, Complex.zero_im] at ea0r ea0i
  have hR1_0 : (ω (0, 0) (0, 1) + ω (0, 4) (0, 0)) * σ + (2 * σ - 8 / 5 * σ ^ 3) * ω (0, 0) (1, 0) = 0 := by
    linear_combination (1) * ea0i
  have hR2_0 : (ω (0, 4) (0, 0) - ω (0, 0) (0, 1)) * ((3 - 4 * σ ^ 2) / 2) - (2 * σ - 16 / 5 * σ ^ 3) * ω (0, 0) (1, 0) = 0 := by
    linear_combination (-1) * ea0r
  have hrec_0 : ((3 - 4 * σ ^ 2) / 2 - (2 - 4 * σ ^ 2) * σ) * ω (0, 0) (0, 1) =
      ((3 - 4 * σ ^ 2) / 2 + (2 - 4 * σ ^ 2) * σ) * ω (0, 4) (0, 0) := by
    linear_combination (-2 + 4 * σ ^ 2) * hR1_0 + (-1) * hR2_0 + ((2 / 5) * ω (0, 0) (1, 0) * σ) * hm
  -- the stress equation at `a_1`
  have ea1 := hst (0, 1)
  simp (disch := decide) only [Fintype.sum_prod_type, Fin.sum_univ_two, Fin.sum_univ_five, hnon', zero_mul, zero_add, add_zero] at ea1
  rw [hsymm (0, 1) (0, 0)] at ea1
  have ea1r := congrArg Complex.re ea1
  have ea1i := congrArg Complex.im ea1
  simp only [pt, Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.sub_re, Complex.sub_im, Complex.zero_re, Complex.zero_im] at ea1r ea1i
  have hR1_1 : (ω (0, 1) (0, 2) + ω (0, 0) (0, 1)) * σ + (2 * σ - 8 / 5 * σ ^ 3) * ω (0, 1) (1, 1) = 0 := by
    linear_combination (-3 * σ + 4 * σ ^ 3) * ea1r + (1 - 2 * σ ^ 2) * ea1i + (-(1 / 10) * ω (0, 1) (1, 1) - ω (0, 1) (0, 2) * σ - (7 / 10) * ω (0, 1) (1, 1) * σ - (1 / 2) * ω (0, 0) (0, 1) * σ - (1 / 5) * ω (0, 1) (1, 1) * σ ^ 2) * hm
  have hR2_1 : (ω (0, 0) (0, 1) - ω (0, 1) (0, 2)) * ((3 - 4 * σ ^ 2) / 2) - (2 * σ - 16 / 5 * σ ^ 3) * ω (0, 1) (1, 1) = 0 := by
    linear_combination (-1 + 2 * σ ^ 2) * ea1r + (-3 * σ + 4 * σ ^ 3) * ea1i + (-(3 / 10) * ω (0, 1) (1, 1) - (1 / 2) * ω (0, 1) (0, 2) + ω (0, 1) (0, 2) * σ ^ 2 - (1 / 10) * ω (0, 1) (1, 1) * σ + (2 / 5) * ω (0, 1) (1, 1) * σ ^ 2) * hm
  have hrec_1 : ((3 - 4 * σ ^ 2) / 2 - (2 - 4 * σ ^ 2) * σ) * ω (0, 1) (0, 2) =
      ((3 - 4 * σ ^ 2) / 2 + (2 - 4 * σ ^ 2) * σ) * ω (0, 0) (0, 1) := by
    linear_combination (-2 + 4 * σ ^ 2) * hR1_1 + (-1) * hR2_1 + ((2 / 5) * ω (0, 1) (1, 1) * σ) * hm
  -- the stress equation at `a_2`
  have ea2 := hst (0, 2)
  simp (disch := decide) only [Fintype.sum_prod_type, Fin.sum_univ_two, Fin.sum_univ_five, hnon', zero_mul, zero_add, add_zero] at ea2
  rw [hsymm (0, 2) (0, 1)] at ea2
  have ea2r := congrArg Complex.re ea2
  have ea2i := congrArg Complex.im ea2
  simp only [pt, Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.sub_re, Complex.sub_im, Complex.zero_re, Complex.zero_im] at ea2r ea2i
  have hR1_2 : (ω (0, 2) (0, 3) + ω (0, 1) (0, 2)) * σ + (2 * σ - 8 / 5 * σ ^ 3) * ω (0, 2) (1, 2) = 0 := by
    linear_combination (-σ) * ea2r + (-(3 / 2) + 2 * σ ^ 2) * ea2i + ((3 / 10) * ω (0, 2) (1, 2) - (3 / 10) * ω (0, 2) (1, 2) * σ - (1 / 2) * ω (0, 1) (0, 2) * σ) * hm
  have hR2_2 : (ω (0, 1) (0, 2) - ω (0, 2) (0, 3)) * ((3 - 4 * σ ^ 2) / 2) - (2 * σ - 16 / 5 * σ ^ 3) * ω (0, 2) (1, 2) = 0 := by
    linear_combination ((3 / 2) - 2 * σ ^ 2) * ea2r + (-σ) * ea2i + ((3 / 20) * ω (0, 2) (1, 2) + (1 / 10) * ω (0, 2) (1, 2) * σ) * hm
  have hrec_2 : ((3 - 4 * σ ^ 2) / 2 - (2 - 4 * σ ^ 2) * σ) * ω (0, 2) (0, 3) =
      ((3 - 4 * σ ^ 2) / 2 + (2 - 4 * σ ^ 2) * σ) * ω (0, 1) (0, 2) := by
    linear_combination (-2 + 4 * σ ^ 2) * hR1_2 + (-1) * hR2_2 + ((2 / 5) * ω (0, 2) (1, 2) * σ) * hm
  -- the stress equation at `a_3`
  have ea3 := hst (0, 3)
  simp (disch := decide) only [Fintype.sum_prod_type, Fin.sum_univ_two, Fin.sum_univ_five, hnon', zero_mul, zero_add, add_zero] at ea3
  rw [hsymm (0, 3) (0, 2)] at ea3
  have ea3r := congrArg Complex.re ea3
  have ea3i := congrArg Complex.im ea3
  simp only [pt, Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.sub_re, Complex.sub_im, Complex.zero_re, Complex.zero_im] at ea3r ea3i
  have hR1_3 : (ω (0, 3) (0, 4) + ω (0, 2) (0, 3)) * σ + (2 * σ - 8 / 5 * σ ^ 3) * ω (0, 3) (1, 3) = 0 := by
    linear_combination (σ) * ea3r + (-(3 / 2) + 2 * σ ^ 2) * ea3i + (-(3 / 10) * ω (0, 3) (1, 3) - (3 / 10) * ω (0, 3) (1, 3) * σ - (1 / 2) * ω (0, 3) (0, 4) * σ) * hm
  have hR2_3 : (ω (0, 2) (0, 3) - ω (0, 3) (0, 4)) * ((3 - 4 * σ ^ 2) / 2) - (2 * σ - 16 / 5 * σ ^ 3) * ω (0, 3) (1, 3) = 0 := by
    linear_combination ((3 / 2) - 2 * σ ^ 2) * ea3r + (σ) * ea3i + (-(3 / 20) * ω (0, 3) (1, 3) + (1 / 10) * ω (0, 3) (1, 3) * σ) * hm
  have hrec_3 : ((3 - 4 * σ ^ 2) / 2 - (2 - 4 * σ ^ 2) * σ) * ω (0, 3) (0, 4) =
      ((3 - 4 * σ ^ 2) / 2 + (2 - 4 * σ ^ 2) * σ) * ω (0, 2) (0, 3) := by
    linear_combination (-2 + 4 * σ ^ 2) * hR1_3 + (-1) * hR2_3 + ((2 / 5) * ω (0, 3) (1, 3) * σ) * hm
  -- the stress equation at `a_4`
  have ea4 := hst (0, 4)
  simp (disch := decide) only [Fintype.sum_prod_type, Fin.sum_univ_two, Fin.sum_univ_five, hnon', zero_mul, zero_add, add_zero] at ea4
  rw [hsymm (0, 4) (0, 3)] at ea4
  have ea4r := congrArg Complex.re ea4
  have ea4i := congrArg Complex.im ea4
  simp only [pt, Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.sub_re, Complex.sub_im, Complex.zero_re, Complex.zero_im] at ea4r ea4i
  have hR1_4 : (ω (0, 4) (0, 0) + ω (0, 3) (0, 4)) * σ + (2 * σ - 8 / 5 * σ ^ 3) * ω (0, 4) (1, 4) = 0 := by
    linear_combination (-4 * σ ^ 3 + 3 * σ) * ea4r + (1 - 2 * σ ^ 2) * ea4i + ((1 / 10) * ω (0, 4) (1, 4) - ω (0, 3) (0, 4) * σ - (7 / 10) * ω (0, 4) (1, 4) * σ - (1 / 2) * ω (0, 4) (0, 0) * σ + (1 / 5) * ω (0, 4) (1, 4) * σ ^ 2) * hm
  have hR2_4 : (ω (0, 3) (0, 4) - ω (0, 4) (0, 0)) * ((3 - 4 * σ ^ 2) / 2) - (2 * σ - 16 / 5 * σ ^ 3) * ω (0, 4) (1, 4) = 0 := by
    linear_combination (-1 + 2 * σ ^ 2) * ea4r + (-4 * σ ^ 3 + 3 * σ) * ea4i + ((1 / 2) * ω (0, 3) (0, 4) + (3 / 10) * ω (0, 4) (1, 4) - ω (0, 3) (0, 4) * σ ^ 2 - (2 / 5) * ω (0, 4) (1, 4) * σ ^ 2 - (1 / 10) * ω (0, 4) (1, 4) * σ) * hm
  have hrec_4 : ((3 - 4 * σ ^ 2) / 2 - (2 - 4 * σ ^ 2) * σ) * ω (0, 4) (0, 0) =
      ((3 - 4 * σ ^ 2) / 2 + (2 - 4 * σ ^ 2) * σ) * ω (0, 3) (0, 4) := by
    linear_combination (-2 + 4 * σ ^ 2) * hR1_4 + (-1) * hR2_4 + ((2 / 5) * ω (0, 4) (1, 4) * σ) * hm
  -- both brackets are positive, and the second is larger
  have hα : 0 < (3 - 4 * σ ^ 2) / 2 - (2 - 4 * σ ^ 2) * σ := by linarith
  have hαβ : (3 - 4 * σ ^ 2) / 2 - (2 - 4 * σ ^ 2) * σ <
      (3 - 4 * σ ^ 2) / 2 + (2 - 4 * σ ^ 2) * σ := by linarith
  obtain ⟨hX0, hX1, hX2, hX3, hX4⟩ := cyclic_zero hα hαβ hrec_1 hrec_2 hrec_3 hrec_4 hrec_0
  -- then `y_j = 0`
  have hRpos : 0 < 2 * σ - 8 / 5 * σ ^ 3 := by linarith
  have hY0 : ω (0, 0) (1, 0) = 0 := by
    have h : (2 * σ - 8 / 5 * σ ^ 3) * ω (0, 0) (1, 0) = 0 := by
      linear_combination hR1_0 - σ * hX0 - σ * hX4
    exact (mul_eq_zero.mp h).resolve_left hRpos.ne'
  have hY1 : ω (0, 1) (1, 1) = 0 := by
    have h : (2 * σ - 8 / 5 * σ ^ 3) * ω (0, 1) (1, 1) = 0 := by
      linear_combination hR1_1 - σ * hX1 - σ * hX0
    exact (mul_eq_zero.mp h).resolve_left hRpos.ne'
  have hY2 : ω (0, 2) (1, 2) = 0 := by
    have h : (2 * σ - 8 / 5 * σ ^ 3) * ω (0, 2) (1, 2) = 0 := by
      linear_combination hR1_2 - σ * hX2 - σ * hX1
    exact (mul_eq_zero.mp h).resolve_left hRpos.ne'
  have hY3 : ω (0, 3) (1, 3) = 0 := by
    have h : (2 * σ - 8 / 5 * σ ^ 3) * ω (0, 3) (1, 3) = 0 := by
      linear_combination hR1_3 - σ * hX3 - σ * hX2
    exact (mul_eq_zero.mp h).resolve_left hRpos.ne'
  have hY4 : ω (0, 4) (1, 4) = 0 := by
    have h : (2 * σ - 8 / 5 * σ ^ 3) * ω (0, 4) (1, 4) = 0 := by
      linear_combination hR1_4 - σ * hX4 - σ * hX3
    exact (mul_eq_zero.mp h).resolve_left hRpos.ne'
  -- the stress equation at `b_0`
  have eb0 := hst (1, 0)
  simp (disch := decide) only [Fintype.sum_prod_type, Fin.sum_univ_two, Fin.sum_univ_five, hnon', zero_mul, zero_add, add_zero] at eb0
  rw [hsymm (1, 0) (0, 0), hsymm (1, 0) (1, 3)] at eb0
  have eb0r := congrArg Complex.re eb0
  have eb0i := congrArg Complex.im eb0
  simp only [pt, Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.sub_re, Complex.sub_im, Complex.zero_re, Complex.zero_im] at eb0r eb0i
  have hZ0 : ω (1, 0) (1, 2) = 0 := by
    have h : ω (1, 0) (1, 2) * σ = 0 := by
      linear_combination (-1 + 2 * σ ^ 2) * eb0r + (-4 * σ ^ 3 + 3 * σ) * eb0i + ((3 / 2) - 2 * σ ^ 2 - (4 / 5) * σ ^ 3) * hY0 + (-(3 / 10) * ω (0, 0) (1, 0) - ω (1, 0) (1, 2) * σ - (2 / 5) * ω (0, 0) (1, 0) * σ + (2 / 5) * ω (0, 0) (1, 0) * σ ^ 2) * hm
    exact (mul_eq_zero.mp h).resolve_right σ_pos.ne'
  -- the stress equation at `b_1`
  have eb1 := hst (1, 1)
  simp (disch := decide) only [Fintype.sum_prod_type, Fin.sum_univ_two, Fin.sum_univ_five, hnon', zero_mul, zero_add, add_zero] at eb1
  rw [hsymm (1, 1) (0, 1), hsymm (1, 1) (1, 4)] at eb1
  have eb1r := congrArg Complex.re eb1
  have eb1i := congrArg Complex.im eb1
  simp only [pt, Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.sub_re, Complex.sub_im, Complex.zero_re, Complex.zero_im] at eb1r eb1i
  have hZ1 : ω (1, 1) (1, 3) = 0 := by
    have h : ω (1, 1) (1, 3) * σ = 0 := by
      linear_combination (-1) * eb1r + ((3 / 2) - 2 * σ ^ 2 - (4 / 5) * σ ^ 3) * hY1
    exact (mul_eq_zero.mp h).resolve_right σ_pos.ne'
  -- the stress equation at `b_2`
  have eb2 := hst (1, 2)
  simp (disch := decide) only [Fintype.sum_prod_type, Fin.sum_univ_two, Fin.sum_univ_five, hnon', zero_mul, zero_add, add_zero] at eb2
  rw [hsymm (1, 2) (0, 2), hsymm (1, 2) (1, 0)] at eb2
  have eb2r := congrArg Complex.re eb2
  have eb2i := congrArg Complex.im eb2
  simp only [pt, Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.sub_re, Complex.sub_im, Complex.zero_re, Complex.zero_im] at eb2r eb2i
  have hZ2 : ω (1, 2) (1, 4) = 0 := by
    have h : ω (1, 2) (1, 4) * σ = 0 := by
      linear_combination (-1 + 2 * σ ^ 2) * eb2r + (-3 * σ + 4 * σ ^ 3) * eb2i + ((3 / 2) - 2 * σ ^ 2 - (4 / 5) * σ ^ 3) * hY2 + (-(1 / 5) * ω (0, 2) (1, 2) - (2 / 5) * ω (0, 2) (1, 2) * σ - (1 / 2) * ω (1, 2) (1, 4) * σ + (3 / 5) * ω (0, 2) (1, 2) * σ ^ 2) * hm
    exact (mul_eq_zero.mp h).resolve_right σ_pos.ne'
  -- the stress equation at `b_3`
  have eb3 := hst (1, 3)
  simp (disch := decide) only [Fintype.sum_prod_type, Fin.sum_univ_two, Fin.sum_univ_five, hnon', zero_mul, zero_add, add_zero] at eb3
  rw [hsymm (1, 3) (0, 3), hsymm (1, 3) (1, 1)] at eb3
  have eb3r := congrArg Complex.re eb3
  have eb3i := congrArg Complex.im eb3
  simp only [pt, Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.sub_re, Complex.sub_im, Complex.zero_re, Complex.zero_im] at eb3r eb3i
  have hZ3 : ω (1, 3) (1, 0) = 0 := by
    have h : ω (1, 3) (1, 0) * σ = 0 := by
      linear_combination ((3 / 2) - 2 * σ ^ 2) * eb3r + (-σ) * eb3i + ((3 / 2) - 2 * σ ^ 2 - (4 / 5) * σ ^ 3) * hY3 + (-(3 / 20) * ω (0, 3) (1, 3) - (1 / 2) * ω (1, 3) (1, 0) * σ - (1 / 10) * ω (0, 3) (1, 3) * σ) * hm
    exact (mul_eq_zero.mp h).resolve_right σ_pos.ne'
  -- the stress equation at `b_4`
  have eb4 := hst (1, 4)
  simp (disch := decide) only [Fintype.sum_prod_type, Fin.sum_univ_two, Fin.sum_univ_five, hnon', zero_mul, zero_add, add_zero] at eb4
  rw [hsymm (1, 4) (0, 4), hsymm (1, 4) (1, 2)] at eb4
  have eb4r := congrArg Complex.re eb4
  have eb4i := congrArg Complex.im eb4
  simp only [pt, Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.sub_re, Complex.sub_im, Complex.zero_re, Complex.zero_im] at eb4r eb4i
  have hZ4 : ω (1, 4) (1, 1) = 0 := by
    have h : ω (1, 4) (1, 1) * σ = 0 := by
      linear_combination ((3 / 2) - 2 * σ ^ 2) * eb4r + (σ) * eb4i + ((3 / 2) - 2 * σ ^ 2 - (4 / 5) * σ ^ 3) * hY4 + ((3 / 20) * ω (0, 4) (1, 4) - (1 / 10) * ω (0, 4) (1, 4) * σ) * hm
    exact (mul_eq_zero.mp h).resolve_right σ_pos.ne'
  -- every edge weight vanishes
  intro i j hij
  obtain ⟨i1, i2⟩ := i
  obtain ⟨j1, j2⟩ := j
  fin_cases i1 <;> fin_cases i2 <;> fin_cases j1 <;> fin_cases j2 <;>
    first
    | exact absurd hij (by decide)
    | assumption
    | rwa [hsymm]

/-! ## Proposition 9.1 -/

theorem point_mem_unitSet : point ∈ unitSet graph := fun x y h => by
  rw [point_eq_pt, point_eq_pt]
  exact pt_adj_norm x y h

theorem point_isFaithfulC : IsFaithfulC graph point := by
  have hp : point = pt := funext point_eq_pt
  rw [hp]
  refine ⟨pt_injective, fun x y => ⟨fun h => ?_, pt_adj_norm x y⟩⟩
  by_contra hadj
  by_cases hxy : x = y
  · rw [hxy, sub_self, norm_zero] at h
    exact zero_ne_one h
  · exact (pt_nonadj_norm x y hxy hadj).1 h

theorem point_isRegular : IsRegular graph point := by
  apply isRegular_of_selfStress_equiv (Equiv.refl Vtx)
  intro ω hsymm hnon hstress i j hij
  refine selfStress_eq_zero ω hsymm hnon (fun i => ?_) i j hij
  have := hstress i
  simp only [Equiv.refl_apply, point_eq_pt] at this
  exact this

/-- **Proposition 9.1**, for the ten points `a_j`, `b_j` with the edges `a_j a_{j+1}`, `b_j b_{j+2}`,
`a_j b_j` (which form the Petersen graph, `labelIso`). -/
theorem point_faithful_regular :
    point ∈ unitSet graph ∧ IsFaithfulC graph point ∧ IsRegular graph point :=
  ⟨point_mem_unitSet, point_isFaithfulC, point_isRegular⟩

theorem placement_mem_unitSet : placement ∈ unitSet petersenGraph := by
  intro u v huv
  obtain ⟨x, rfl⟩ := labelEquiv.surjective u
  obtain ⟨y, rfl⟩ := labelEquiv.surjective v
  rw [labelEquiv_apply, labelEquiv_apply, placement_label, placement_label]
  exact point_mem_unitSet x y ((label_adj x y).mp huv)

theorem placement_isFaithfulC : IsFaithfulC petersenGraph placement := by
  obtain ⟨hinj, hiff⟩ := point_isFaithfulC
  refine ⟨fun u v huv => ?_, fun u v => ?_⟩
  · obtain ⟨x, rfl⟩ := labelEquiv.surjective u
    obtain ⟨y, rfl⟩ := labelEquiv.surjective v
    rw [labelEquiv_apply, labelEquiv_apply, placement_label, placement_label] at huv
    rw [hinj huv]
  · obtain ⟨x, rfl⟩ := labelEquiv.surjective u
    obtain ⟨y, rfl⟩ := labelEquiv.surjective v
    rw [labelEquiv_apply, labelEquiv_apply, placement_label, placement_label, label_adj]
    exact hiff x y

theorem placement_isRegular : IsRegular petersenGraph placement := by
  apply isRegular_of_selfStress_equiv labelEquiv
  intro ω hsymm hnon hstress i j hij
  refine selfStress_eq_zero ω hsymm (fun i j h => hnon i j fun h' => h ((label_adj i j).mp h'))
    (fun i => ?_) i j ((label_adj i j).mp hij)
  have := hstress i
  simp only [labelEquiv_apply, placement_label, point_eq_pt] at this
  exact this

/-- **Proposition 9.1** (`exc:petersen`): the paper's drawing, transported to the vertices of
`petersenGraph`, is a faithful unit-distance drawing and a regular placement. -/
theorem petersen_drawing :
    placement ∈ unitSet petersenGraph ∧ IsFaithfulC petersenGraph placement ∧
      IsRegular petersenGraph placement :=
  ⟨placement_mem_unitSet, placement_isFaithfulC, placement_isRegular⟩

end PetersenDrawing

/-- **Proposition 9.1** (existence form). -/
theorem petersen_faithful_regular :
    ∃ p : PetersenVertex → ℂ, p ∈ unitSet petersenGraph ∧ IsFaithfulC petersenGraph p ∧
      IsRegular petersenGraph p :=
  ⟨_, PetersenDrawing.petersen_drawing⟩

end FaithfulUnitDistance
