module

public import FaithfulUnitDistance.Collapsed.CoreBasic
public import FaithfulUnitDistance.Collapsed.CoreCircuit
public import Mathlib.Analysis.SpecialFunctions.Complex.Arg

@[expose] public section

/-!
# Angles of the directions

The direction of a site is `exp(i (φ_C + arg u_s))`; the cross product of two unit vectors is the
sine of the angle between them. As a consequence, the directions of the elements of `T` are
pairwise non-parallel for generic phases: mates are never parallel by (3.3), and elements of
different components have independent phases.
-/

namespace FaithfulUnitDistance

open SimpleGraph Finset Complex
open scoped ComplexConjugate

theorem cross_exp (a b : ℝ) :
    cross (Complex.exp (↑a * I)) (Complex.exp (↑b * I)) = Real.sin (b - a) := by
  rw [cross, ← Complex.exp_conj, map_mul, Complex.conj_ofReal, Complex.conj_I, ← Complex.exp_add]
  have : (↑a * -I + ↑b * I : ℂ) = ↑(b - a) * I := by push_cast; ring
  rw [this, Complex.exp_ofReal_mul_I_im]

theorem exp_arg_of_norm_one {z : ℂ} (h : ‖z‖ = 1) : Complex.exp (↑(arg z) * I) = z := by
  have := Complex.norm_mul_exp_arg_mul_I z
  rwa [h, Complex.ofReal_one, one_mul] at this

theorem div_eq_exp_arg_sub {z w : ℂ} (hz : ‖z‖ = 1) (hw : ‖w‖ = 1) :
    w / z = Complex.exp (↑(arg w - arg z) * I) := by
  rw [Complex.ofReal_sub, sub_mul, Complex.exp_sub, exp_arg_of_norm_one hz,
    exp_arg_of_norm_one hw]

theorem sin_arg_sub {z w : ℂ} (hz : ‖z‖ = 1) (hw : ‖w‖ = 1) :
    Real.sin (arg w - arg z) = (w / z).im := by
  rw [div_eq_exp_arg_sub hz hw, Complex.exp_ofReal_mul_I_im]

theorem sin_two_arg_sub {z w : ℂ} (hz : ‖z‖ = 1) (hw : ‖w‖ = 1) :
    Real.sin (2 * (arg w - arg z)) = ((w / z) ^ 2).im := by
  rw [div_eq_exp_arg_sub hz hw, sq, ← Complex.exp_add]
  have : (↑(arg w - arg z) * I + ↑(arg w - arg z) * I : ℂ) = ↑(2 * (arg w - arg z)) * I := by
    push_cast; ring
  rw [this, Complex.exp_ofReal_mul_I_im]

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
  {A : Finset V}

namespace HexWalk

variable (W : HexWalk G A)

theorem dir_eq_exp (φ : Phase G A) {s : V} (hs : s ∉ A) :
    W.dir φ s = Complex.exp (↑(φ (comp G A s) + arg (W.u s)) * I) := by
  rw [HexWalk.dir, Complex.ofReal_add, add_mul, Complex.exp_add,
    exp_arg_of_norm_one (W.norm_u s hs)]

/-- The angle `δ` between the base directions of two mates satisfies `sin δ ≠ 0`,
`sin 2δ ≠ 0`. -/
theorem sin_arg_mates (hW : W.Nonparallel) {t t' : V} (h : AreMates G A t t') :
    Real.sin (arg (W.u t') - arg (W.u t)) ≠ 0 ∧
      Real.sin (2 * (arg (W.u t') - arg (W.u t))) ≠ 0 := by
  obtain ⟨h6, h1, h2, hn⟩ := W.mate_ratio hW h
  have hz := W.norm_u t h.1.1
  have hw := W.norm_u t' h.2.1.1
  rw [sin_arg_sub hz hw, sin_two_arg_sub hz hw]
  obtain ⟨h1', h2'⟩ := sq_ne_of_pow_six h6 h1 h2
  exact ⟨im_ne_zero_of_norm_one hn h1 h2,
    im_ne_zero_of_norm_one (by rw [norm_pow, hn, one_pow]) h1' h2'⟩

/-- For generic phases the directions of distinct elements of `T` are not parallel. -/
theorem generic_cross_ne (hW : W.Nonparallel) :
    Generic (fun φ : Phase G A => ∀ t ∈ Tset G A, ∀ t' ∈ Tset G A, t ≠ t' →
      cross (W.dir φ t) (W.dir φ t') ≠ 0) := by
  classical
  have h := Generic.finset_forall ((Tset G A) ×ˢ (Tset G A))
    (R := fun p (φ : Phase G A) => p.1 ≠ p.2 → cross (W.dir φ p.1) (W.dir φ p.2) ≠ 0)
    (fun p hp => by
      obtain ⟨ht, ht'⟩ := Finset.mem_product.1 hp
      have hT := (Finset.mem_filter.1 ht).2
      have hT' := (Finset.mem_filter.1 ht').2
      by_cases hc : comp G A p.1 = comp G A p.2
      · exact Generic.of_forall (fun φ hne =>
          W.cross_dir_mates hW φ (areMates_of_comp_eq hT hT' hne hc))
      · have hf := analyticOnNhd_angSin (comp G A) (fun s => arg (W.u s)) p.1 p.2
        refine (Generic.of_analytic hf (exists_angSin_ne _ _ hc)).mono (fun φ hφ _ => ?_)
        rw [W.dir_eq_exp φ hT.1, W.dir_eq_exp φ hT'.1, cross_exp]
        exact hφ)
  exact h.mono (fun φ hφ t ht t' ht' hne => hφ (t, t') (Finset.mem_product.2 ⟨ht, ht'⟩) hne)

end HexWalk

end FaithfulUnitDistance
