module

public import FaithfulUnitDistance.Collapsed.Outsider
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv

@[expose] public section

/-!
# Tools for locality (Section 3.7 of the paper)

* Generic sets: pull-backs along surjective linear maps (`Generic.comp_clm`, `Generic.inl`),
  slices in one coordinate (`Generic.slice_update`), and `Generic.absurd`.
* `cdet z w`: the determinant of two vectors of `ℂ = ℝ²`; `z, w` are parallel iff it vanishes.
* `combSpace G A u T'`: the loads that are combinations of the rows of `T'`, written with
  coefficients on incidences as in (8). By `vanishesOn_Kspace_iff` these are the loads vanishing
  on `K(T')`. Its behaviour under insertion of one element of `T` (`mem_combSpace_insert`,
  `mem_combSpace_insert_iso`, `mem_combSpace_insert_path`).
* `core_removal`: the linear algebra common to Lemmas 3.15 and 3.16, in dual form.
* Generic properties of the directions used in Section 3.7.

**Deviation from the paper.** The proofs of Lemmas 3.15 and 3.16 work on the space
`D ⊆ ℝ² × ℝ²` of the velocity differences and use that the matrices `w wᵀ`, for `w` in a set of
full measure, span the symmetric matrices. We work on the dual side, with the space `Z` of pairs
`(z₁, z₂)` whose load `μ (z₁, z₂)` lies in the row space of the smaller set. The two facts used
by the paper (`dim D ≥ 3`, and the linear independence of `v₁, v₂` when `dim D = 3`) become
`dep_of_inf_sup` and the hypothesis `hZ1` of `core_removal`. Instead of almost every phase of the
removed component we use three phases with pairwise non-parallel directions; such phases exist in
every dense set (`exists_three_phases`), in particular in the set of phases at which the generic
properties hold (`Generic.slice_update`, which replaces the use of Fubini's theorem).
-/

namespace FaithfulUnitDistance

open SimpleGraph Finset Complex
open scoped InnerProductSpace ComplexConjugate

/-! ## Generic sets -/

section GenericTools

variable {ι ι' : Type*} [Fintype ι] [Fintype ι']

theorem Generic.comp_clm {P : (ι → ℝ) → Prop} (h : Generic P) (π : (ι' → ℝ) →L[ℝ] (ι → ℝ))
    (hπ : Function.Surjective π) : Generic (fun y => P (π y)) := by
  obtain ⟨f, hf, ⟨x₀, hx₀⟩, hP⟩ := h
  obtain ⟨y₀, rfl⟩ := hπ x₀
  exact ⟨fun y => f (π y), hf.comp (π.analyticOnNhd _) (Set.mapsTo_univ _ _), ⟨y₀, hx₀⟩,
    fun y hy => hP _ hy⟩

theorem Generic.absurd {P : (ι → ℝ) → Prop} (h : Generic P) (h' : Generic (fun x => ¬ P x)) :
    False := by
  obtain ⟨x, hx, hx'⟩ := (h.and h').nonempty
  exact hx' hx

/-- The projection of `ι ⊕ κ → ℝ` onto `ι → ℝ`. -/
noncomputable def projInl (ι κ : Type*) : ((ι ⊕ κ) → ℝ) →L[ℝ] (ι → ℝ) :=
  ContinuousLinearMap.pi fun i => ContinuousLinearMap.proj (Sum.inl i)

/-- A generic property of the phases is generic on `phases × ℝ^κ`. -/
theorem Generic.inl {κ : Type*} [Fintype κ] {P : (ι → ℝ) → Prop} (h : Generic P) :
    Generic (fun x : (ι ⊕ κ) → ℝ => P (fun i => x (Sum.inl i))) :=
  h.comp_clm (projInl ι κ) (fun x => ⟨Sum.elim x 0, rfl⟩)

/-- **Slices in one coordinate.** If `P` is generic, then for generic `x` the set of values `ψ`
of the coordinate `c₀` for which `P` holds at `x` with `c₀` replaced by `ψ` is dense. -/
theorem Generic.slice_update [DecidableEq ι] (c₀ : ι) {P : (ι → ℝ) → Prop} (h : Generic P) :
    Generic (fun x => Dense {ψ : ℝ | P (Function.update x c₀ ψ)}) := by
  classical
  let e : ({j // j ≠ c₀} ⊕ PUnit.{1}) ≃ ι :=
    (Equiv.optionEquivSumPUnit {j // j ≠ c₀}).symm.trans (Equiv.optionSubtypeNe c₀)
  let π₁ : (({j // j ≠ c₀} ⊕ PUnit.{1}) → ℝ) →L[ℝ] (ι → ℝ) :=
    ContinuousLinearMap.pi fun j => ContinuousLinearMap.proj (e.symm j)
  have h₁ : Generic (fun z : ({j // j ≠ c₀} ⊕ PUnit.{1}) → ℝ => P (π₁ z)) :=
    h.comp_clm π₁ (fun x => ⟨fun k => x (e k), by funext j; simp [π₁]⟩)
  have h₂ := h₁.slice
  let π₂ : (ι → ℝ) →L[ℝ] ({j // j ≠ c₀} → ℝ) :=
    ContinuousLinearMap.pi fun j => ContinuousLinearMap.proj j.1
  have h₃ := h₂.comp_clm π₂ (fun y => ⟨fun j => if hj : j = c₀ then 0 else y ⟨j, hj⟩, by
    funext j; simp [π₂, j.2]⟩)
  refine h₃.mono fun x hx => ?_
  have hx' : Generic (fun s : PUnit.{1} → ℝ => P (π₁ (Sum.elim (π₂ x) s))) := hx
  have hd := hx'.dense
  have key : ∀ ψ : ℝ, π₁ (Sum.elim (π₂ x) (fun _ => ψ)) = Function.update x c₀ ψ := by
    intro ψ; funext j
    by_cases hj : j = c₀
    · rw [hj]
      simp [π₁, π₂, e, Equiv.optionSubtypeNe_symm_self]
    · simp [π₁, π₂, e, Equiv.optionSubtypeNe_symm_of_ne hj, hj]
  rw [dense_iff_inter_open]
  intro U hU hne
  obtain ⟨ψ₀, hψ₀⟩ := hne
  have hU' : IsOpen {s : PUnit.{1} → ℝ | s PUnit.unit ∈ U} := hU.preimage (continuous_apply _)
  obtain ⟨s, hsU, hs⟩ := (dense_iff_inter_open.1 hd) _ hU' ⟨fun _ => ψ₀, hψ₀⟩
  refine ⟨s PUnit.unit, hsU, ?_⟩
  have hs' : (fun _ : PUnit.{1} => s PUnit.unit) = s := funext fun u => by cases u; rfl
  show P (Function.update x c₀ (s PUnit.unit))
  rw [← key, hs']
  exact hs

end GenericTools

/-! ## Determinants in `ℂ = ℝ²` -/

/-- The determinant of `z, w ∈ ℂ = ℝ²`. -/
def cdet (z w : ℂ) : ℝ := z.re * w.im - z.im * w.re

theorem cdet_self (z : ℂ) : cdet z z = 0 := by unfold cdet; ring

theorem cdet_mul_mul (ρ a b : ℂ) : cdet (ρ * a) (ρ * b) = Complex.normSq ρ * cdet a b := by
  simp only [cdet, Complex.mul_re, Complex.mul_im, Complex.normSq_apply]; ring

theorem cdet_exp_mul_exp_mul (θ : ℝ) (a b : ℂ) :
    cdet (Complex.exp (↑θ * Complex.I) * a) (Complex.exp (↑θ * Complex.I) * b) = cdet a b := by
  rw [cdet_mul_mul, Complex.normSq_eq_norm_sq, Complex.norm_exp_ofReal_mul_I]; ring

theorem cdet_exp_mul (ψ₁ ψ₂ : ℝ) (u : ℂ) :
    cdet (Complex.exp (↑ψ₁ * Complex.I) * u) (Complex.exp (↑ψ₂ * Complex.I) * u) =
      Complex.normSq u * Real.sin (ψ₂ - ψ₁) := by
  simp only [cdet, Complex.mul_re, Complex.mul_im, Complex.exp_ofReal_mul_I_re,
    Complex.exp_ofReal_mul_I_im, Complex.normSq_apply, Real.sin_sub]
  ring

theorem re_sq_add_im_sq_ne_zero {u : ℂ} (hu : u ≠ 0) : u.re ^ 2 + u.im ^ 2 ≠ 0 := by
  intro h0
  apply hu
  have h1 : u.re = 0 := by nlinarith [sq_nonneg u.re, sq_nonneg u.im]
  have h2 : u.im = 0 := by nlinarith [sq_nonneg u.re, sq_nonneg u.im]
  exact Complex.ext h1 h2

/-- A vector parallel to a non-zero `u` is a real multiple of `u`. -/
theorem eq_smul_of_cdet_eq_zero {u z : ℂ} (hu : u ≠ 0) (h : cdet u z = 0) :
    ∃ α : ℝ, z = α • u := by
  have hn := re_sq_add_im_sq_ne_zero hu
  refine ⟨(u.re * z.re + u.im * z.im) / (u.re ^ 2 + u.im ^ 2), ?_⟩
  unfold cdet at h
  apply Complex.ext
  · simp only [Complex.smul_re, smul_eq_mul]
    rw [div_mul_eq_mul_div, eq_div_iff hn]
    linear_combination (-u.im) * h
  · simp only [Complex.smul_im, smul_eq_mul]
    rw [div_mul_eq_mul_div, eq_div_iff hn]
    linear_combination u.re * h

/-- Two non-parallel vectors form a basis of `ℂ` over `ℝ`. -/
theorem exists_combo {z w : ℂ} (h : cdet z w ≠ 0) (m : ℂ) : ∃ p q : ℝ, m = p • z + q • w := by
  refine ⟨cdet m w / cdet z w, cdet z m / cdet z w, ?_⟩
  apply Complex.ext
  · simp only [Complex.add_re, Complex.smul_re, smul_eq_mul]
    rw [div_mul_eq_mul_div, div_mul_eq_mul_div, ← add_div, eq_div_iff h]
    simp only [cdet]; ring
  · simp only [Complex.add_im, Complex.smul_im, smul_eq_mul]
    rw [div_mul_eq_mul_div, div_mul_eq_mul_div, ← add_div, eq_div_iff h]
    simp only [cdet]; ring

/-- Two vectors parallel to a non-zero vector are parallel. -/
theorem cdet_eq_zero_of_parallel {a b n : ℂ} (hn : n ≠ 0) (ha : cdet a n = 0)
    (hb : cdet b n = 0) : cdet a b = 0 := by
  unfold cdet at *
  have h1 : (a.re * b.im - a.im * b.re) * n.re = 0 := by
    linear_combination b.re * ha - a.re * hb
  have h2 : (a.re * b.im - a.im * b.re) * n.im = 0 := by
    linear_combination b.im * ha - a.im * hb
  by_contra hne
  exact hn (Complex.ext ((mul_eq_zero.1 h1).resolve_left hne)
    ((mul_eq_zero.1 h2).resolve_left hne))

/-- Unit vectors that are neither equal nor opposite are not parallel. -/
theorem cdet_ne_zero_of_norm {u u' : ℂ} (hu : ‖u‖ = 1) (hu' : ‖u'‖ = 1) (h1 : u' ≠ u)
    (h2 : u' ≠ -u) : cdet u u' ≠ 0 := by
  intro h
  have hu0 : u ≠ 0 := fun h0 => by simp [h0] at hu
  obtain ⟨α, rfl⟩ := eq_smul_of_cdet_eq_zero hu0 h
  rw [norm_smul, hu, mul_one, Real.norm_eq_abs] at hu'
  rcases abs_eq (zero_le_one) |>.1 hu' with h | h
  · exact h1 (by rw [h, one_smul])
  · exact h2 (by rw [h, neg_one_smul])

/-- Three phases in a dense set whose directions are pairwise non-parallel. -/
theorem exists_three_phases {S : Set ℝ} (hS : Dense S) :
    ∃ ψ₁ ∈ S, ∃ ψ₂ ∈ S, ∃ ψ₃ ∈ S,
      Real.sin (ψ₂ - ψ₁) ≠ 0 ∧ Real.sin (ψ₃ - ψ₁) ≠ 0 ∧ Real.sin (ψ₃ - ψ₂) ≠ 0 := by
  obtain ⟨ψ₁, h₁, h₁a, h₁b⟩ := hS.exists_between (show (0 : ℝ) < 1 / 4 by norm_num)
  obtain ⟨ψ₂, h₂, h₂a, h₂b⟩ := hS.exists_between (show (3 / 4 : ℝ) < 1 by norm_num)
  obtain ⟨ψ₃, h₃, h₃a, h₃b⟩ := hS.exists_between (show (3 / 2 : ℝ) < 7 / 4 by norm_num)
  have hπ := Real.two_le_pi
  refine ⟨ψ₁, h₁, ψ₂, h₂, ψ₃, h₃, ?_, ?_, ?_⟩ <;>
    exact (Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)).ne'

/-- Directions `exp(iψ) u` for phases as in `exists_three_phases` are pairwise non-parallel. -/
theorem cdet_exp_ne_zero {u : ℂ} (hu : u ≠ 0) {ψ ψ' : ℝ} (h : Real.sin (ψ' - ψ) ≠ 0) :
    cdet (Complex.exp (↑ψ * Complex.I) * u) (Complex.exp (↑ψ' * Complex.I) * u) ≠ 0 := by
  rw [cdet_exp_mul]
  exact mul_ne_zero (Complex.normSq_pos.2 hu).ne' h

/-! ## The core linear algebra of Lemmas 3.15 and 3.16 -/

/-- **`dim Z ≤ 1`.** Let `Z ⊆ ℂ × ℂ` meet the plane `ℝu × ℝu` only in `0`, and let some
`(n, 0)` not lie in `Z + (ℝu × ℝu)`. Then any two elements of `Z` are linearly dependent. In the
paper this is `dim D_w = dim D - 2`, `D_w ≠ 0`, hence `dim D ≥ 3`. -/
theorem dep_of_inf_sup (Z : Submodule ℝ (ℂ × ℂ)) {u : ℂ} (hu : u ≠ 0)
    (hinf : ∀ α β : ℝ, ((α • u, β • u) : ℂ × ℂ) ∈ Z → α = 0 ∧ β = 0)
    (hsup : ∃ n : ℂ, ∀ α β : ℝ, ((n, 0) : ℂ × ℂ) - (α • u, β • u) ∉ Z)
    {ζ ζ' : ℂ × ℂ} (hζ : ζ ∈ Z) (hζ' : ζ' ∈ Z) : ζ = 0 ∨ ∃ s : ℝ, ζ' = s • ζ := by
  -- the kernel of `z ↦ (cdet u z.1, cdet u z.2)` is the plane `ℝu × ℝu`
  have hker : ∀ z : ℂ × ℂ, cdet u z.1 = 0 → cdet u z.2 = 0 → z ∈ Z → z = 0 := by
    intro z h1 h2 hz
    obtain ⟨α, hα⟩ := eq_smul_of_cdet_eq_zero hu h1
    obtain ⟨β, hβ⟩ := eq_smul_of_cdet_eq_zero hu h2
    have hz' : z = (α • u, β • u) := Prod.ext hα hβ
    rw [hz'] at hz ⊢
    obtain ⟨rfl, rfl⟩ := hinf α β hz
    simp
  have hl1 : ∀ (a b : ℝ) (z z' : ℂ), cdet u (a • z' - b • z) = a * cdet u z' - b * cdet u z := by
    intro a b z z'
    simp only [cdet, Complex.sub_re, Complex.sub_im, Complex.smul_re, Complex.smul_im,
      smul_eq_mul]
    ring
  have hl2 : ∀ (a b : ℝ) (z z₁ z₂ : ℂ),
      cdet u (z - (a • z₁ + b • z₂)) = cdet u z - a * cdet u z₁ - b * cdet u z₂ := by
    intro a b z z₁ z₂
    simp only [cdet, Complex.sub_re, Complex.sub_im, Complex.add_re, Complex.add_im,
      Complex.smul_re, Complex.smul_im, smul_eq_mul]
    ring
  by_cases hζ0 : ζ = 0
  · exact Or.inl hζ0
  right
  by_contra hζs
  push Not at hζs
  have hP : cdet u ζ.1 ≠ 0 ∨ cdet u ζ.2 ≠ 0 := by
    by_contra hP
    push Not at hP
    exact hζ0 (hker ζ hP.1 hP.2 hζ)
  have hrel : ∀ a b : ℝ, a ≠ 0 → cdet u (a • ζ'.1 - b • ζ.1) = 0 →
      cdet u (a • ζ'.2 - b • ζ.2) = 0 → False := by
    intro a b ha h1 h2
    have h0 := hker (a • ζ' - b • ζ) h1 h2 (Z.sub_mem (Z.smul_mem a hζ') (Z.smul_mem b hζ))
    apply hζs (b / a)
    rw [sub_eq_zero] at h0
    rw [div_eq_inv_mul, mul_smul, ← h0, smul_smul, inv_mul_cancel₀ ha, one_smul]
  have hD : cdet u ζ.1 * cdet u ζ'.2 - cdet u ζ.2 * cdet u ζ'.1 ≠ 0 := by
    intro hD
    rcases hP with hP1 | hP2
    · exact hrel (cdet u ζ.1) (cdet u ζ'.1) hP1 (by rw [hl1]; ring)
        (by rw [hl1]; linear_combination hD)
    · exact hrel (cdet u ζ.2) (cdet u ζ'.2) hP2 (by rw [hl1]; linear_combination -hD)
        (by rw [hl1]; ring)
  obtain ⟨n, hn⟩ := hsup
  obtain ⟨a, b, ha, hb⟩ : ∃ a b : ℝ,
      a * (cdet u ζ.1 * cdet u ζ'.2 - cdet u ζ.2 * cdet u ζ'.1) = cdet u n * cdet u ζ'.2 ∧
      b * (cdet u ζ.1 * cdet u ζ'.2 - cdet u ζ.2 * cdet u ζ'.1) = -(cdet u n * cdet u ζ.2) :=
    ⟨_, _, div_mul_cancel₀ _ hD, div_mul_cancel₀ _ hD⟩
  have hw1 : cdet u (n - (a • ζ.1 + b • ζ'.1)) = 0 := by
    rw [hl2]
    have : (cdet u n - a * cdet u ζ.1 - b * cdet u ζ'.1) *
        (cdet u ζ.1 * cdet u ζ'.2 - cdet u ζ.2 * cdet u ζ'.1) = 0 := by
      linear_combination (-cdet u ζ.1) * ha - cdet u ζ'.1 * hb
    exact (mul_eq_zero.1 this).resolve_right hD
  have hw2 : cdet u (0 - (a • ζ.2 + b • ζ'.2)) = 0 := by
    rw [hl2]
    have h0 : cdet u 0 = 0 := by simp [cdet]
    have : (cdet u 0 - a * cdet u ζ.2 - b * cdet u ζ'.2) *
        (cdet u ζ.1 * cdet u ζ'.2 - cdet u ζ.2 * cdet u ζ'.1) = 0 := by
      rw [h0]
      linear_combination (-cdet u ζ.2) * ha - cdet u ζ'.2 * hb
    exact (mul_eq_zero.1 this).resolve_right hD
  obtain ⟨α, hα⟩ := eq_smul_of_cdet_eq_zero hu hw1
  obtain ⟨β, hβ⟩ := eq_smul_of_cdet_eq_zero hu hw2
  apply hn α β
  have : ((n, 0) : ℂ × ℂ) - (α • u, β • u) = a • ζ + b • ζ' := by
    rw [← hα, ← hβ]
    ext <;> simp
  rw [this]
  exact Z.add_mem (Z.smul_mem a hζ) (Z.smul_mem b hζ')

/-- **The core of Lemmas 3.15 and 3.16.** Let `Z = μ⁻¹(R)`. Suppose that the non-zero elements
`(z₁, z₂)` of `Z` have non-parallel coordinates, that any two elements of `Z` are dependent, and
that for three pairwise non-parallel vectors `u_k` the load `L` lies in
`R + μ(ℝu_k × ℝu_k)`. Then `L ∈ R`. -/
theorem core_removal {M : Type*} [AddCommGroup M] [Module ℝ M] (R : Submodule ℝ M)
    (μ : ℂ × ℂ →ₗ[ℝ] M) (L : M)
    (hZ1 : ∀ ζ : ℂ × ℂ, μ ζ ∈ R → ζ ≠ 0 → cdet ζ.1 ζ.2 ≠ 0)
    (hZ2 : ∀ ζ ζ' : ℂ × ℂ, μ ζ ∈ R → μ ζ' ∈ R → ζ = 0 ∨ ∃ s : ℝ, ζ' = s • ζ)
    {u₁ u₂ u₃ : ℂ} (h₁₂ : cdet u₁ u₂ ≠ 0) (h₁₃ : cdet u₁ u₃ ≠ 0) (h₂₃ : cdet u₂ u₃ ≠ 0)
    (hL₁ : ∃ α β : ℝ, L - μ (α • u₁, β • u₁) ∈ R)
    (hL₂ : ∃ α β : ℝ, L - μ (α • u₂, β • u₂) ∈ R)
    (hL₃ : ∃ α β : ℝ, L - μ (α • u₃, β • u₃) ∈ R) : L ∈ R := by
  obtain ⟨α₁, β₁, h₁⟩ := hL₁
  obtain ⟨α₂, β₂, h₂⟩ := hL₂
  obtain ⟨α₃, β₃, h₃⟩ := hL₃
  have hdiff : ∀ {α' β' : ℝ} {w : ℂ}, L - μ (α' • w, β' • w) ∈ R →
      μ (α₁ • u₁ - α' • w, β₁ • u₁ - β' • w) ∈ R := by
    intro α' β' w h'
    have := R.sub_mem h' h₁
    convert this using 1
    rw [show ((α₁ • u₁ - α' • w, β₁ • u₁ - β' • w) : ℂ × ℂ) =
      (α₁ • u₁, β₁ • u₁) - (α' • w, β' • w) from rfl, map_sub]
    abel
  have hz₂ := hdiff h₂
  have hz₃ := hdiff h₃
  have key : ∀ {α' β' : ℝ} {w : ℂ}, cdet u₁ w ≠ 0 →
      ((α₁ • u₁ - α' • w, β₁ • u₁ - β' • w) : ℂ × ℂ) = 0 → α₁ = 0 ∧ β₁ = 0 := by
    intro α' β' w hw h
    rw [Prod.mk_eq_zero, sub_eq_zero, sub_eq_zero] at h
    obtain ⟨h1, h2⟩ := h
    have e1 := congrArg Complex.re h1
    have e2 := congrArg Complex.im h1
    have e3 := congrArg Complex.re h2
    have e4 := congrArg Complex.im h2
    simp only [Complex.smul_re, Complex.smul_im, smul_eq_mul] at e1 e2 e3 e4
    unfold cdet at hw
    constructor
    · have : α₁ * (u₁.re * w.im - u₁.im * w.re) = 0 := by
        linear_combination w.im * e1 - w.re * e2
      exact (mul_eq_zero.1 this).resolve_right hw
    · have : β₁ * (u₁.re * w.im - u₁.im * w.re) = 0 := by
        linear_combination w.im * e3 - w.re * e4
      exact (mul_eq_zero.1 this).resolve_right hw
  have hfin : α₁ = 0 ∧ β₁ = 0 := by
    by_cases h0 : ((α₁ • u₁ - α₂ • u₂, β₁ • u₁ - β₂ • u₂) : ℂ × ℂ) = 0
    · exact key h₁₂ h0
    rcases hZ2 _ _ hz₂ hz₃ with h0' | ⟨s, hs⟩
    · exact absurd h0' h0
    have hd : cdet (α₁ • u₁ - α₂ • u₂) (β₁ • u₁ - β₂ • u₂) ≠ 0 := hZ1 _ hz₂ h0
    rw [Prod.smul_mk, Prod.mk.injEq] at hs
    obtain ⟨hs1, hs2⟩ := hs
    have eA : cdet (α₁ • u₁ - α₂ • u₂) u₂ = α₁ * cdet u₁ u₂ := by
      simp only [cdet, Complex.sub_re, Complex.sub_im, Complex.smul_re, Complex.smul_im,
        smul_eq_mul]; ring
    have eC : cdet (β₁ • u₁ - β₂ • u₂) u₂ = β₁ * cdet u₁ u₂ := by
      simp only [cdet, Complex.sub_re, Complex.sub_im, Complex.smul_re, Complex.smul_im,
        smul_eq_mul]; ring
    have eB : s * cdet (β₁ • u₁ - β₂ • u₂) u₃ = β₁ * cdet u₁ u₃ := by
      have : cdet (s • (β₁ • u₁ - β₂ • u₂)) u₃ = cdet (β₁ • u₁ - β₃ • u₃) u₃ := by rw [hs2]
      simp only [cdet, Complex.sub_re, Complex.sub_im, Complex.smul_re, Complex.smul_im,
        smul_eq_mul] at this ⊢
      linear_combination this
    have eD : s * cdet (α₁ • u₁ - α₂ • u₂) u₃ = α₁ * cdet u₁ u₃ := by
      have : cdet (s • (α₁ • u₁ - α₂ • u₂)) u₃ = cdet (α₁ • u₁ - α₃ • u₃) u₃ := by rw [hs1]
      simp only [cdet, Complex.sub_re, Complex.sub_im, Complex.smul_re, Complex.smul_im,
        smul_eq_mul] at this ⊢
      linear_combination this
    have eI : cdet (α₁ • u₁ - α₂ • u₂) u₂ * cdet (β₁ • u₁ - β₂ • u₂) u₃ -
        cdet (β₁ • u₁ - β₂ • u₂) u₂ * cdet (α₁ • u₁ - α₂ • u₂) u₃ =
        cdet (α₁ • u₁ - α₂ • u₂) (β₁ • u₁ - β₂ • u₂) * cdet u₂ u₃ := by
      simp only [cdet]; ring
    have hE : s * (cdet (α₁ • u₁ - α₂ • u₂) (β₁ • u₁ - β₂ • u₂) * cdet u₂ u₃) = 0 := by
      rw [← eI]
      linear_combination (cdet (α₁ • u₁ - α₂ • u₂) u₂) * eB -
        (cdet (β₁ • u₁ - β₂ • u₂) u₂) * eD + (β₁ * cdet u₁ u₃) * eA -
        (α₁ * cdet u₁ u₃) * eC
    have hs0 : s = 0 := by
      rcases mul_eq_zero.1 hE with h | h
      · exact h
      · exact absurd h (mul_ne_zero hd h₂₃)
    apply key h₁₃
    rw [hs1, hs2, hs0, zero_smul, zero_smul, Prod.mk_zero_zero]
  obtain ⟨rfl, rfl⟩ := hfin
  have h0 : ((0 : ℝ) • u₁, (0 : ℝ) • u₁) = (0 : ℂ × ℂ) := by ext <;> simp
  rw [h0, map_zero, sub_zero] at h₁
  exact h₁

/-! ## Loads that are combinations of rows -/

section Comb

variable {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
  (A : Finset V)

/-- `c` is a family of coefficients on the incidences of `T'` (first condition of (8)) whose
combination of rows is the load `L` on the anchors. -/
def IsWitness (u : V → ℂ) (T' : Finset V) (c : V → V → ℝ) (L : V → ℂ) : Prop :=
  (∀ t ∈ T', ∑ a ∈ N G A t, c t a = 0) ∧
    ∀ a ∈ A, ∑ t ∈ T'.filter (fun t => a ∈ N G A t), c t a • u t = L a

/-- The loads that are combinations of the rows of `T'`; by `vanishesOn_iff_mem_combSpace` these
are the loads that vanish on `K(T')`. -/
def combSpace (u : V → ℂ) (T' : Finset V) : Submodule ℝ (V → ℂ) where
  carrier := {L | ∃ c, IsWitness G A u T' c L}
  add_mem' := by
    rintro L L' ⟨c, hc1, hc2⟩ ⟨c', hc1', hc2'⟩
    refine ⟨c + c', fun t ht => ?_, fun a ha => ?_⟩
    · simp [Finset.sum_add_distrib, hc1 t ht, hc1' t ht]
    · show ∑ t ∈ T'.filter (fun t => a ∈ N G A t), (c + c') t a • u t = (L + L') a
      rw [Pi.add_apply, ← hc2 a ha, ← hc2' a ha, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun t _ => by rw [Pi.add_apply, Pi.add_apply, add_smul]
  zero_mem' := ⟨0, fun _ _ => by simp, fun _ _ => by simp⟩
  smul_mem' := by
    rintro r L ⟨c, hc1, hc2⟩
    refine ⟨r • c, fun t ht => ?_, fun a ha => ?_⟩
    · simp [← Finset.mul_sum, hc1 t ht]
    · show ∑ t ∈ T'.filter (fun t => a ∈ N G A t), (r • c) t a • u t = (r • L) a
      rw [Pi.smul_apply, ← hc2 a ha, Finset.smul_sum]
      exact Finset.sum_congr rfl fun t _ => by
        rw [Pi.smul_apply, Pi.smul_apply, smul_eq_mul, mul_smul]

variable {G A}

theorem mem_Kspace_iff {u U : V → ℂ} {T' : Finset V} :
    U ∈ Kspace G A u T' ↔ (∀ v, v ∉ A → U v = 0) ∧
      ∀ t ∈ T', ∀ a ∈ N G A t, ∀ b ∈ N G A t, ⟪u t, U a - U b⟫_ℝ = 0 := Iff.rfl

theorem vanishesOn_iff_mem_combSpace {u : V → ℂ} {T' : Finset V} (hT' : ∀ t ∈ T', t ∉ A)
    (L : V → ℂ) : VanishesOn A L (Kspace G A u T') ↔ L ∈ combSpace G A u T' :=
  vanishesOn_Kspace_iff u T' hT' L

theorem combSpace_congr {u u' : V → ℂ} {T' : Finset V} (h : ∀ t ∈ T', u t = u' t) :
    combSpace G A u T' = combSpace G A u' T' := by
  ext L
  constructor
  · rintro ⟨c, hc1, hc2⟩
    refine ⟨c, hc1, fun a ha => ?_⟩
    rw [← hc2 a ha]
    exact Finset.sum_congr rfl fun t ht => by rw [h t (Finset.mem_filter.1 ht).1]
  · rintro ⟨c, hc1, hc2⟩
    refine ⟨c, hc1, fun a ha => ?_⟩
    rw [← hc2 a ha]
    exact Finset.sum_congr rfl fun t ht => by rw [h t (Finset.mem_filter.1 ht).1]

/-- The load of the rows of one element with direction `z`, anchors `S`, coefficients `c₀`. -/
noncomputable def rowLoad (z : ℂ) (S : Finset V) (c₀ : V → ℝ) : V → ℂ :=
  fun a => if a ∈ S then c₀ a • z else 0

theorem IsWitness.add_row {u : V → ℂ} {T'' : Finset V} {t : V} (ht : t ∉ T'')
    {c : V → V → ℝ} {L : V → ℂ} (hc : IsWitness G A u T'' c L) (c₀ : V → ℝ)
    (hc₀ : ∑ a ∈ N G A t, c₀ a = 0) :
    IsWitness G A u (insert t T'') (Function.update c t c₀)
      (L + rowLoad (u t) (N G A t) c₀) := by
  refine ⟨fun t' ht' => ?_, fun a ha => ?_⟩
  · rcases Finset.mem_insert.1 ht' with h | ht'
    · subst h
      simpa [Function.update_self] using hc₀
    · have hne : t' ≠ t := fun h => ht (h ▸ ht')
      simpa [Function.update_of_ne hne] using hc.1 t' ht'
  · have hsum : ∑ t' ∈ T''.filter (fun t' => a ∈ N G A t'),
        Function.update c t c₀ t' a • u t' = L a := by
      rw [← hc.2 a ha]
      refine Finset.sum_congr rfl fun t' ht' => ?_
      have hne : t' ≠ t := fun h => ht (h ▸ (Finset.mem_filter.1 ht').1)
      rw [Function.update_of_ne hne]
    rw [Finset.filter_insert]
    by_cases hat : a ∈ N G A t
    · rw [if_pos hat, Finset.sum_insert (fun h => ht (Finset.mem_filter.1 h).1), hsum,
        Function.update_self]
      simp only [Pi.add_apply, rowLoad, if_pos hat]
      rw [add_comm]
    · rw [if_neg hat, hsum]
      simp [rowLoad, hat]

theorem IsWitness.of_insert {u : V → ℂ} {T'' : Finset V} {t : V} (ht : t ∉ T'')
    {c : V → V → ℝ} {L : V → ℂ} (hc : IsWitness G A u (insert t T'') c L) :
    IsWitness G A u T'' c (L - rowLoad (u t) (N G A t) (c t)) ∧
      ∑ a ∈ N G A t, c t a = 0 := by
  refine ⟨⟨fun t' ht' => hc.1 t' (Finset.mem_insert_of_mem ht'), fun a ha => ?_⟩,
    hc.1 t (Finset.mem_insert_self t T'')⟩
  have h := hc.2 a ha
  rw [Finset.filter_insert] at h
  by_cases hat : a ∈ N G A t
  · rw [if_pos hat, Finset.sum_insert (fun h' => ht (Finset.mem_filter.1 h').1)] at h
    simp only [Pi.sub_apply, rowLoad, if_pos hat]
    rw [← h]; abel
  · rw [if_neg hat] at h
    simp only [Pi.sub_apply, rowLoad, if_neg hat, sub_zero]
    exact h

theorem mem_combSpace_insert {u : V → ℂ} {T'' : Finset V} {t : V} (ht : t ∉ T'')
    {L : V → ℂ} :
    L ∈ combSpace G A u (insert t T'') ↔
      ∃ c₀ : V → ℝ, ∑ a ∈ N G A t, c₀ a = 0 ∧
        L - rowLoad (u t) (N G A t) c₀ ∈ combSpace G A u T'' := by
  constructor
  · rintro ⟨c, hc⟩
    obtain ⟨h1, h2⟩ := hc.of_insert ht
    exact ⟨c t, h2, c, h1⟩
  · rintro ⟨c₀, hc₀, c, hc⟩
    have := hc.add_row ht c₀ hc₀
    rw [sub_add_cancel] at this
    exact ⟨_, this⟩

theorem combSpace_le_insert {u : V → ℂ} {T'' : Finset V} {t : V} (ht : t ∉ T'') :
    combSpace G A u T'' ≤ combSpace G A u (insert t T'') := by
  intro L hL
  rw [mem_combSpace_insert ht]
  refine ⟨0, by simp, ?_⟩
  have : rowLoad (u t) (N G A t) (0 : V → ℝ) = 0 := by
    funext a; simp [rowLoad]
  rw [this, sub_zero]
  exact hL

theorem rowLoad_add_neg (z : ℂ) (S : Finset V) (c₀ : V → ℝ) :
    rowLoad z S c₀ + rowLoad z S (-c₀) = 0 := by
  funext a
  simp only [rowLoad, Pi.add_apply, Pi.neg_apply, Pi.zero_apply]
  split_ifs <;> simp [neg_smul]

/-- Independence of the rows: a combination of the rows of `t` that lies in the row space of
`T''` has zero coefficients. -/
theorem RowsIndep.coeff_insert {u : V → ℂ} {T'' : Finset V} {t : V} (ht : t ∉ T'')
    (h : RowsIndep G A u (insert t T'')) {c₀ : V → ℝ} (hc₀ : ∑ a ∈ N G A t, c₀ a = 0)
    (hmem : rowLoad (u t) (N G A t) c₀ ∈ combSpace G A u T'') : ∀ a ∈ N G A t, c₀ a = 0 := by
  obtain ⟨c, hc⟩ := hmem
  have hw := hc.add_row ht (-c₀) (by simp [Finset.sum_neg_distrib, hc₀])
  rw [rowLoad_add_neg] at hw
  intro a ha
  have := h _ hw t (Finset.mem_insert_self _ _) a ha
  simpa [Function.update_self] using this

/-- The row load of a terminal: `c₀(i) (z[i] - z[j])`. -/
theorem rowLoad_pair {z : ℂ} {i j : V} (hij : i ≠ j) {c₀ : V → ℝ} (h : c₀ j = -c₀ i) :
    rowLoad z {i, j} c₀ = single i (c₀ i • z) - single j (c₀ i • z) := by
  funext v
  simp only [rowLoad, single, Pi.sub_apply, Pi.single_apply, Finset.mem_insert,
    Finset.mem_singleton]
  by_cases hvi : v = i
  · subst hvi; simp [hij]
  · by_cases hvj : v = j
    · subst hvj; simp [hvi, h, neg_smul]
    · simp [hvi, hvj]

/-- The row load of an isolate. -/
theorem rowLoad_triple {z : ℂ} {a b c : V} (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    {c₀ : V → ℝ} (h : c₀ c = -(c₀ a + c₀ b)) :
    rowLoad z {a, b, c} c₀ =
      single a (c₀ a • z) + single b (c₀ b • z) - single c (c₀ a • z + c₀ b • z) := by
  funext v
  simp only [rowLoad, single, Pi.add_apply, Pi.sub_apply, Pi.single_apply, Finset.mem_insert,
    Finset.mem_singleton]
  by_cases hva : v = a
  · subst hva; simp [hab, hac]
  · by_cases hvb : v = b
    · subst hvb; simp [hva, hbc]
    · by_cases hvc : v = c
      · subst hvc; simp [hva, hvb, h, add_smul, neg_smul]
      · simp [hva, hvb, hvc]

/-- The map `(z₁, z₂) ↦ z₁[a] + z₂[b] - (z₁ + z₂)[c]` of Lemma 3.15. -/
noncomputable def muIso (a b c : V) : ℂ × ℂ →ₗ[ℝ] (V → ℂ) where
  toFun z := single a z.1 + single b z.2 - single c (z.1 + z.2)
  map_add' z w := by
    funext v
    simp only [single, Pi.add_apply, Pi.sub_apply, Pi.single_apply, Prod.fst_add, Prod.snd_add]
    split_ifs <;> ring
  map_smul' r z := by
    funext v
    simp only [single, Pi.add_apply, Pi.sub_apply, Pi.smul_apply, Pi.single_apply,
      Prod.smul_fst, Prod.smul_snd, RingHom.id_apply, Complex.real_smul]
    split_ifs <;> ring

theorem muIso_apply (a b c : V) (z : ℂ × ℂ) :
    muIso a b c z = single a z.1 + single b z.2 - single c (z.1 + z.2) := rfl

/-- The map `(z₁, z₂) ↦ z₁[i] - z₁[j] + (ρ z₂)[k] - (ρ z₂)[l]` of Lemma 3.16. -/
noncomputable def muPath (i j k l : V) (ρ : ℂ) : ℂ × ℂ →ₗ[ℝ] (V → ℂ) where
  toFun z := single i z.1 - single j z.1 + single k (ρ * z.2) - single l (ρ * z.2)
  map_add' z w := by
    funext v
    simp only [single, Pi.add_apply, Pi.sub_apply, Pi.single_apply, Prod.fst_add, Prod.snd_add]
    split_ifs <;> ring
  map_smul' r z := by
    funext v
    simp only [single, Pi.add_apply, Pi.sub_apply, Pi.smul_apply, Pi.single_apply,
      Prod.smul_fst, Prod.smul_snd, RingHom.id_apply, Complex.real_smul]
    split_ifs <;> ring

theorem muPath_apply (i j k l : V) (ρ : ℂ) (z : ℂ × ℂ) :
    muPath i j k l ρ z = single i z.1 - single j z.1 + single k (ρ * z.2) - single l (ρ * z.2) :=
  rfl

/-- The row space of `T'' ∪ {t}` for an isolate `t` with `N_t = {a, b, c}`. -/
theorem mem_combSpace_insert_iso {u : V → ℂ} {T'' : Finset V} {t a b c : V} (ht : t ∉ T'')
    (hN : N G A t = {a, b, c}) (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) {L : V → ℂ} :
    L ∈ combSpace G A u (insert t T'') ↔
      ∃ α β : ℝ, L - muIso a b c (α • u t, β • u t) ∈ combSpace G A u T'' := by
  rw [mem_combSpace_insert ht]
  constructor
  · rintro ⟨c₀, hc₀, hmem⟩
    have hcc : c₀ c = -(c₀ a + c₀ b) := by
      rw [hN, Finset.sum_insert (by simp [hab, hac]), Finset.sum_pair hbc] at hc₀
      linarith
    refine ⟨c₀ a, c₀ b, ?_⟩
    rw [hN, rowLoad_triple hab hac hbc hcc] at hmem
    exact hmem
  · rintro ⟨α, β, hmem⟩
    set c₀ : V → ℝ := fun v => if v = a then α else if v = b then β else -(α + β) with hc₀
    have e1 : c₀ a = α := by simp [c₀]
    have e2 : c₀ b = β := by simp [c₀, hab.symm]
    have e3 : c₀ c = -(α + β) := by simp [c₀, hac.symm, hbc.symm]
    refine ⟨c₀, ?_, ?_⟩
    · rw [hN, Finset.sum_insert (by simp [hab, hac]), Finset.sum_pair hbc, e1, e2, e3]
      ring
    · rw [hN, rowLoad_triple hab hac hbc (by rw [e1, e2, e3]), e1, e2]
      exact hmem

/-- The row space of `T'' ∪ {e, f}` for mates `e, f` with `N_e = {i, j}`, `N_f = {k, l}` and
`u_f = ρ u_e`. -/
theorem mem_combSpace_insert_path {u : V → ℂ} {T'' : Finset V} {e f i j k l : V} {ρ : ℂ}
    (he : e ∉ insert f T'') (hf : f ∉ T'') (hNe : N G A e = {i, j}) (hNf : N G A f = {k, l})
    (hij : i ≠ j) (hkl : k ≠ l) (hρ : u f = ρ * u e) {L : V → ℂ} :
    L ∈ combSpace G A u (insert e (insert f T'')) ↔
      ∃ α β : ℝ, L - muPath i j k l ρ (α • u e, β • u e) ∈ combSpace G A u T'' := by
  have hrow : ∀ (c₀ : V → ℝ) (z : ℂ) {p q : V} (hpq : p ≠ q), ∑ a ∈ ({p, q} : Finset V), c₀ a = 0 →
      rowLoad z {p, q} c₀ = single p (c₀ p • z) - single q (c₀ p • z) := by
    intro c₀ z p q hpq hs
    rw [Finset.sum_pair hpq] at hs
    exact rowLoad_pair hpq (by linarith)
  rw [mem_combSpace_insert he]
  constructor
  · rintro ⟨c₀, hc₀, hmem⟩
    rw [mem_combSpace_insert hf] at hmem
    obtain ⟨c₁, hc₁, hmem⟩ := hmem
    refine ⟨c₀ i, c₁ k, ?_⟩
    rw [hNe] at hc₀
    rw [hNf] at hc₁
    rw [hNe, hNf, hrow c₀ _ hij hc₀, hrow c₁ _ hkl hc₁, hρ] at hmem
    convert hmem using 1
    rw [muPath_apply]
    simp only [mul_smul_comm]
    abel
  · rintro ⟨α, β, hmem⟩
    refine ⟨fun v => if v = i then α else -α, ?_, ?_⟩
    · rw [hNe, Finset.sum_pair hij]; simp [hij.symm]
    rw [mem_combSpace_insert hf]
    refine ⟨fun v => if v = k then β else -β, ?_, ?_⟩
    · rw [hNf, Finset.sum_pair hkl]; simp [hkl.symm]
    rw [hNe, hNf, hrow _ _ hij (by rw [Finset.sum_pair hij]; simp [hij.symm]),
      hrow _ _ hkl (by rw [Finset.sum_pair hkl]; simp [hkl.symm]), hρ]
    convert hmem using 1
    rw [muPath_apply]
    simp only [eq_self_iff_true, if_true, mul_smul_comm]
    abel

/-! ### Pairing with single loads -/

theorem pairing_sub (L L' U : V → ℂ) : pairing A (L - L') U = pairing A L U - pairing A L' U := by
  simp only [pairing, Pi.sub_apply, inner_sub_left, Finset.sum_sub_distrib]

theorem pairing_single {x : V} (hx : x ∈ A) (n : ℂ) (U : V → ℂ) :
    pairing A (single x n) U = ⟪n, U x⟫_ℝ := by
  unfold pairing single
  rw [Finset.sum_eq_single x]
  · simp
  · intro b _ hb; simp [hb]
  · intro h; exact absurd hx h

/-- A load that is a combination of rows vanishes on `K(T')` (the easy direction of
`vanishesOn_Kspace_iff`). -/
theorem vanishesOn_of_mem_combSpace {u : V → ℂ} {T' : Finset V} {L : V → ℂ}
    (hL : L ∈ combSpace G A u T') : VanishesOn A L (Kspace G A u T') := by
  obtain ⟨c, hc1, hc2⟩ := hL
  intro U hU
  unfold pairing
  have : ∀ a ∈ A, ⟪L a, U a⟫_ℝ =
      ∑ t ∈ T'.filter (fun t => a ∈ N G A t), c t a * ⟪u t, U a⟫_ℝ := by
    intro a ha
    rw [← hc2 a ha, sum_inner]
    exact Finset.sum_congr rfl fun t _ => real_inner_smul_left _ _ _
  rw [Finset.sum_congr rfl this]
  -- exchange the sums
  rw [Finset.sum_comm' (t' := T') (s' := fun t => (N G A t))]
  · refine Finset.sum_eq_zero fun t ht => ?_
    -- `∑_{a ∈ N_t} c t a (u_t · U_a) = ∑_a c t a (u_t · (U_a - U_b))` for any `b ∈ N_t`
    by_cases hN : (N G A t).Nonempty
    · obtain ⟨b, hb⟩ := hN
      have h0 : ∑ a ∈ N G A t, c t a * ⟪u t, U a⟫_ℝ =
          ∑ a ∈ N G A t, c t a * ⟪u t, U a - U b⟫_ℝ +
            (∑ a ∈ N G A t, c t a) * ⟪u t, U b⟫_ℝ := by
        rw [Finset.sum_mul, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun a _ => ?_
        rw [inner_sub_right]; ring
      rw [h0, hc1 t ht, zero_mul, add_zero]
      exact Finset.sum_eq_zero fun a ha => by rw [(mem_Kspace_iff.1 hU).2 t ht a ha b hb, mul_zero]
    · rw [Finset.not_nonempty_iff_eq_empty] at hN
      simp [hN]
  · intro a t
    simp only [Finset.mem_filter]
    constructor
    · rintro ⟨_, ht, hat⟩; exact ⟨hat, ht⟩
    · rintro ⟨hat, ht⟩
      exact ⟨(Finset.mem_filter.1 hat).2, ht, hat⟩

/-- **From separation to the dual side.** If `U_x ≠ U_y` for some `U ∈ K(T')`, then some load
`n[x] - n[y]` is not a combination of rows. -/
theorem exists_not_mem_combSpace {u : V → ℂ} {T' : Finset V} {x y : V} (hx : x ∈ A) (hy : y ∈ A)
    (h : ∃ U ∈ Kspace G A u T', U x ≠ U y) :
    ∃ n : ℂ, single x n - single y n ∉ combSpace G A u T' := by
  by_contra hc
  push Not at hc
  obtain ⟨U, hU, hne⟩ := h
  have h0 := vanishesOn_of_mem_combSpace (hc (U x - U y)) U hU
  rw [pairing_sub, pairing_single hx, pairing_single hy, ← inner_sub_right,
    real_inner_self_eq_norm_sq] at h0
  apply hne
  have : ‖U x - U y‖ = 0 := (pow_eq_zero_iff two_ne_zero).1 h0
  exact sub_eq_zero.1 (norm_eq_zero.1 this)

/-- If all loads `m[x] - m[y]` are combinations of rows, no `U ∈ K(T')` separates `x, y`. -/
theorem not_sep_of_two {u : V → ℂ} {T' : Finset V} {x y : V} (hx : x ∈ A) (hy : y ∈ A)
    (h : ∃ U ∈ Kspace G A u T', U x ≠ U y) {z w : ℂ} (hzw : cdet z w ≠ 0)
    (hz : single x z - single y z ∈ combSpace G A u T')
    (hw : single x w - single y w ∈ combSpace G A u T') : False := by
  obtain ⟨n, hn⟩ := exists_not_mem_combSpace hx hy h
  obtain ⟨p, q, rfl⟩ := exists_combo hzw n
  apply hn
  have : single x (p • z + q • w) - single y (p • z + q • w) =
      p • (single x z - single y z) + q • (single x w - single y w) := by
    funext v
    simp only [single, Pi.sub_apply, Pi.add_apply, Pi.smul_apply, Pi.single_apply]
    split_ifs <;> module
  rw [this]
  exact Submodule.add_mem _ (Submodule.smul_mem _ _ hz) (Submodule.smul_mem _ _ hw)

end Comb

/-! ## Generic properties of the directions -/

section Directions

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
  {A : Finset V}

/-- The direction of a site depends analytically on the parameters. -/
theorem analyticOnNhd_dir (W : HexWalk G A) {κ : Type*} [Fintype κ] (s : V) :
    AnalyticOnNhd ℝ (fun x : ((forestGraph G A).ConnectedComponent ⊕ κ) → ℝ =>
      W.dir (fun C => x (Sum.inl C)) s) Set.univ := by
  have hp : AnalyticOnNhd ℝ (fun x : ((forestGraph G A).ConnectedComponent ⊕ κ) → ℝ =>
      x (Sum.inl (comp G A s))) Set.univ :=
    (ContinuousLinearMap.proj (R := ℝ)
      (φ := fun _ : ((forestGraph G A).ConnectedComponent ⊕ κ) => ℝ)
      (Sum.inl (comp G A s))).analyticOnNhd _
  have hr : AnalyticOnNhd ℝ (fun x : ((forestGraph G A).ConnectedComponent ⊕ κ) → ℝ =>
      ((x (Sum.inl (comp G A s)) : ℝ) : ℂ)) Set.univ :=
    (Complex.ofRealCLM.analyticOnNhd _).comp hp (Set.mapsTo_univ _ _)
  have he : AnalyticOnNhd ℝ (fun x : ((forestGraph G A).ConnectedComponent ⊕ κ) → ℝ =>
      Complex.exp (((x (Sum.inl (comp G A s)) : ℝ) : ℂ) * Complex.I)) Set.univ :=
    ((analyticOnNhd_cexp (u := Set.univ)).restrictScalars (𝕜 := ℝ)).comp
      (hr.mul analyticOnNhd_const) (Set.mapsTo_univ _ _)
  exact he.mul analyticOnNhd_const

theorem analyticOnNhd_cdet {ι : Type*} [Fintype ι] {f g : (ι → ℝ) → ℂ}
    (hf : AnalyticOnNhd ℝ f Set.univ) (hg : AnalyticOnNhd ℝ g Set.univ) :
    AnalyticOnNhd ℝ (fun x => cdet (f x) (g x)) Set.univ := by
  have re : ∀ {h : (ι → ℝ) → ℂ}, AnalyticOnNhd ℝ h Set.univ →
      AnalyticOnNhd ℝ (fun x => (h x).re) Set.univ :=
    fun hh => (Complex.reCLM.analyticOnNhd _).comp hh (Set.mapsTo_univ _ _)
  have im : ∀ {h : (ι → ℝ) → ℂ}, AnalyticOnNhd ℝ h Set.univ →
      AnalyticOnNhd ℝ (fun x => (h x).im) Set.univ :=
    fun hh => (Complex.imCLM.analyticOnNhd _).comp hh (Set.mapsTo_univ _ _)
  exact ((re hf).mul (im hg)).sub ((im hf).mul (re hg))

/-- For sites in different components, the directions `exp(iφ_C) z` and `exp(iφ_{C'}) z'` are
non-parallel for generic phases. -/
theorem generic_cdet_ne {κ : Type*} [Fintype κ] {C C' : (forestGraph G A).ConnectedComponent}
    (hCC' : C ≠ C') {z z' : ℂ} (hz : z ≠ 0) (hz' : z' ≠ 0) :
    Generic (fun x : ((forestGraph G A).ConnectedComponent ⊕ κ) → ℝ =>
      cdet (Complex.exp (↑(x (Sum.inl C)) * Complex.I) * z)
        (Complex.exp (↑(x (Sum.inl C')) * Complex.I) * z') ≠ 0) := by
  classical
  refine Generic.of_analytic (analyticOnNhd_cdet ?_ ?_) ?_
  · have hp : AnalyticOnNhd ℝ (fun x : ((forestGraph G A).ConnectedComponent ⊕ κ) → ℝ =>
        ((x (Sum.inl C) : ℝ) : ℂ)) Set.univ :=
      (Complex.ofRealCLM.analyticOnNhd _).comp
        ((ContinuousLinearMap.proj (R := ℝ)
          (φ := fun _ : ((forestGraph G A).ConnectedComponent ⊕ κ) => ℝ)
          (Sum.inl C)).analyticOnNhd _) (Set.mapsTo_univ _ _)
    exact (((analyticOnNhd_cexp (u := Set.univ)).restrictScalars (𝕜 := ℝ)).comp
      (hp.mul analyticOnNhd_const) (Set.mapsTo_univ _ _)).mul analyticOnNhd_const
  · have hp : AnalyticOnNhd ℝ (fun x : ((forestGraph G A).ConnectedComponent ⊕ κ) → ℝ =>
        ((x (Sum.inl C') : ℝ) : ℂ)) Set.univ :=
      (Complex.ofRealCLM.analyticOnNhd _).comp
        ((ContinuousLinearMap.proj (R := ℝ)
          (φ := fun _ : ((forestGraph G A).ConnectedComponent ⊕ κ) => ℝ)
          (Sum.inl C')).analyticOnNhd _) (Set.mapsTo_univ _ _)
    exact (((analyticOnNhd_cexp (u := Set.univ)).restrictScalars (𝕜 := ℝ)).comp
      (hp.mul analyticOnNhd_const) (Set.mapsTo_univ _ _)).mul analyticOnNhd_const
  · by_contra hall
    push Not at hall
    let xθ : ℝ → ((forestGraph G A).ConnectedComponent ⊕ κ) → ℝ :=
      fun θ j => if j = Sum.inl C' then θ else 0
    have hval : ∀ θ : ℝ, cdet z (Complex.exp (↑θ * Complex.I) * z') = 0 := by
      intro θ
      have := hall (xθ θ)
      have h1 : xθ θ (Sum.inl C) = 0 := by
        simp [xθ, Sum.inl.injEq, hCC']
      have h2 : xθ θ (Sum.inl C') = θ := by simp [xθ]
      rw [h1, h2] at this
      simpa using this
    have h0 := hval 0
    have h1 := hval (Real.pi / 2)
    simp only [cdet, Complex.mul_re, Complex.mul_im, Complex.exp_ofReal_mul_I_re,
      Complex.exp_ofReal_mul_I_im, Real.cos_zero, Real.sin_zero, Real.cos_pi_div_two,
      Real.sin_pi_div_two] at h0 h1
    have hn := re_sq_add_im_sq_ne_zero hz
    apply hz'
    apply Complex.ext
    · have : (z.re ^ 2 + z.im ^ 2) * z'.re = 0 := by
        linear_combination (-z.im) * h0 + z.re * h1
      simpa using (mul_eq_zero.1 this).resolve_left hn
    · have : (z.re ^ 2 + z.im ^ 2) * z'.im = 0 := by
        linear_combination z.re * h0 + z.im * h1
      simpa using (mul_eq_zero.1 this).resolve_left hn

/-- An isolate is alone in its component. -/
theorem eq_of_comp_eq_of_isolate {s s' : V} (hs : (forestGraph G A).degree s = 0)
    (h : comp G A s = comp G A s') : s = s' := by
  have hr : (forestGraph G A).Reachable s s' := SimpleGraph.ConnectedComponent.eq.1 h
  obtain ⟨p⟩ := hr
  cases p with
  | nil => rfl
  | @cons _ v _ hadj _ =>
    exfalso
    have : v ∈ (forestGraph G A).neighborFinset s := by
      rw [SimpleGraph.mem_neighborFinset]; exact hadj
    rw [← SimpleGraph.card_neighborFinset_eq_degree, Finset.card_eq_zero] at hs
    rw [hs] at this
    exact Finset.notMem_empty _ this

/-- Two distinct elements of `T` in one component are mates. -/
theorem loc_areMates_of_comp_eq {s s' : V} (hs : InT G A s) (hs' : InT G A s') (hne : s ≠ s')
    (h : comp G A s = comp G A s') : AreMates G A s s' := by
  have d1 : (forestGraph G A).degree s ≠ 0 := fun h0 => hne (eq_of_comp_eq_of_isolate h0 h)
  have d2 : (forestGraph G A).degree s' ≠ 0 := fun h0 =>
    hne (eq_of_comp_eq_of_isolate h0 h.symm).symm
  exact ⟨⟨hs.1, by have := hs.2; omega⟩, ⟨hs'.1, by have := hs'.2; omega⟩, hne, h⟩

/-- For walks satisfying (4) and generic phases, the directions of distinct elements of `T'`
are pairwise non-parallel. -/
theorem generic_pairwise_cdet (W : HexWalk G A) (hW : W.Nonparallel) {κ : Type*} [Fintype κ]
    {T'' : Finset V} (hT'' : T'' ⊆ Tset G A) :
    Generic (fun x : ((forestGraph G A).ConnectedComponent ⊕ κ) → ℝ =>
      ∀ s ∈ T'', ∀ s' ∈ T'', s ≠ s' →
        cdet (W.dir (fun C => x (Sum.inl C)) s) (W.dir (fun C => x (Sum.inl C)) s') ≠ 0) := by
  classical
  refine Generic.finset_forall T'' fun s hs => Generic.finset_forall T'' fun s' hs' => ?_
  have hsT : InT G A s := (Finset.mem_filter.1 (hT'' hs)).2
  have hsT' : InT G A s' := (Finset.mem_filter.1 (hT'' hs')).2
  by_cases hss : s = s'
  · exact Generic.of_forall fun x h => absurd hss h
  by_cases hC : comp G A s = comp G A s'
  · have hm := loc_areMates_of_comp_eq hsT hsT' hss hC
    refine Generic.of_forall fun x _ => ?_
    unfold HexWalk.dir
    rw [← hC, cdet_exp_mul_exp_mul]
    exact cdet_ne_zero_of_norm (W.norm_u s hsT.1) (W.norm_u s' hsT'.1) (hW s s' hm).1
      (hW s s' hm).2
  · have hz : W.u s ≠ 0 := fun h0 => by
      have := W.norm_u s hsT.1; rw [h0, norm_zero] at this; exact zero_ne_one this
    have hz' : W.u s' ≠ 0 := fun h0 => by
      have := W.norm_u s' hsT'.1; rw [h0, norm_zero] at this; exact zero_ne_one this
    exact (generic_cdet_ne (κ := κ) hC hz hz').mono fun x hx _ => hx

end Directions

end FaithfulUnitDistance
