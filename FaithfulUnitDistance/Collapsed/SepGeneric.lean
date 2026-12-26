module

public import FaithfulUnitDistance.Collapsed.SepBasic

@[expose] public section

/-!
# Generic phases for Theorems 3.10 and 3.11

The directions `W.dir φ` of distinct labels are pairwise non-parallel for generic phases
(`generic_dir_nonPar`), and finitely many functions `p j cos ψ + q j sin ψ` with `(p j, q j) ≠ 0`
are non-zero for generic `ψ` (`generic_cos_sin_family`).

**Deviation from the paper.** The paper chooses "almost every `n ∈ ℝ²`" in the proof of
Theorem 3.10(b). Here `n = exp(iψ)` for an extra phase `ψ` of the label `*` (a label of the
second kind in `LabelSystem`), and "almost every" becomes "generic" in the sense of
`FaithfulUnitDistance.Generic`, combined with the generic phases by `Generic.slice` and
`Generic.and`.
-/

namespace FaithfulUnitDistance.Sep

open SimpleGraph Finset Complex
open scoped ComplexConjugate

/-! ### Generic phases -/

section GenericTrig

variable {ι : Type*} [Fintype ι]

theorem analyticOnNhd_cos_sin (ℓ : (ι → ℝ) →L[ℝ] ℝ) (p q : ℝ) :
    AnalyticOnNhd ℝ (fun x => p * Real.cos (ℓ x) + q * Real.sin (ℓ x)) Set.univ := by
  intro x _
  have h1 : AnalyticAt ℝ (fun x => Real.cos (ℓ x)) x :=
    Real.analyticAt_cos.comp (ℓ.analyticAt x)
  have h2 : AnalyticAt ℝ (fun x => Real.sin (ℓ x)) x :=
    Real.analyticAt_sin.comp (ℓ.analyticAt x)
  exact (analyticAt_const.mul h1).add (analyticAt_const.mul h2)

/-- `p cos ℓ + q sin ℓ ≠ 0` generically, for a surjective linear form `ℓ` and `(p, q) ≠ 0`. -/
theorem generic_cos_sin (ℓ : (ι → ℝ) →L[ℝ] ℝ) (hℓ : ∀ θ, ∃ x, ℓ x = θ) {p q : ℝ}
    (hpq : p ≠ 0 ∨ q ≠ 0) :
    Generic (fun x => p * Real.cos (ℓ x) + q * Real.sin (ℓ x) ≠ 0) := by
  refine Generic.of_analytic (analyticOnNhd_cos_sin ℓ p q) ?_
  by_cases hp : p ≠ 0
  · obtain ⟨x, hx⟩ := hℓ 0
    exact ⟨x, by simp [hx, hp]⟩
  · have hq : q ≠ 0 := hpq.resolve_left hp
    obtain ⟨x, hx⟩ := hℓ (Real.pi / 2)
    push_neg at hp
    exact ⟨x, by simp [hx, hp, hq]⟩

theorem exp_mul_I_im_mul (z : ℂ) (θ : ℝ) :
    (z * Complex.exp (↑θ * Complex.I)).im = z.im * Real.cos θ + z.re * Real.sin θ := by
  rw [mul_im, exp_ofReal_mul_I_re, exp_ofReal_mul_I_im]; ring

theorem exp_mul_I_re_mul (z : ℂ) (θ : ℝ) :
    (z * Complex.exp (↑θ * Complex.I)).re = z.re * Real.cos θ - z.im * Real.sin θ := by
  rw [mul_re, exp_ofReal_mul_I_re, exp_ofReal_mul_I_im]

theorem conj_exp_mul_I (θ : ℝ) :
    conj (Complex.exp (↑θ * Complex.I)) = Complex.exp (↑(-θ) * Complex.I) := by
  rw [← Complex.exp_conj, map_mul, conj_ofReal, conj_I]; push_cast; ring_nf

theorem norm_exp_mul_I (θ : ℝ) : ‖Complex.exp (↑θ * Complex.I)‖ = 1 :=
  Complex.norm_exp_ofReal_mul_I θ

end GenericTrig

section GenericDir

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
  {A : Finset V}

/-- An isolate is alone in its component. -/
theorem _root_.FaithfulUnitDistance.IsIsolate.sep_comp_eq {s s' : V} (hs : IsIsolate G A s) (h : comp G A s = comp G A s') :
    s = s' := by
  have hr : (forestGraph G A).Reachable s s' := ConnectedComponent.exact h
  obtain ⟨p⟩ := hr
  cases p with
  | nil => rfl
  | cons hadj _ =>
    exfalso
    have hdeg := hs.2
    rw [← card_neighborFinset_eq_degree, card_eq_zero] at hdeg
    have : _ ∈ (forestGraph G A).neighborFinset s := (mem_neighborFinset _ _ _).2 hadj
    rw [hdeg] at this
    exact notMem_empty _ this

/-- The directions of two sites of one component differ by the base directions only. -/
theorem _root_.FaithfulUnitDistance.HexWalk.sep_conj_dir_mul_dir (W : HexWalk G A) (φ : Phase G A) (s s' : V) :
    conj (W.dir φ s) * W.dir φ s' =
      conj (W.u s) * W.u s' *
        Complex.exp (↑(φ (comp G A s') - φ (comp G A s)) * Complex.I) := by
  simp only [HexWalk.dir, map_mul, conj_exp_mul_I]
  rw [show (↑(φ (comp G A s') - φ (comp G A s)) : ℂ) * I =
      ↑(-φ (comp G A s)) * I + ↑(φ (comp G A s')) * I by push_cast; ring, Complex.exp_add]
  ring

theorem _root_.FaithfulUnitDistance.HexWalk.sep_norm_dir (W : HexWalk G A) (φ : Phase G A) {s : V} (hs : s ∉ A) :
    ‖W.dir φ s‖ = 1 := by
  rw [HexWalk.dir, norm_mul, norm_exp_mul_I, W.norm_u s hs, one_mul]

/-- For generic phases the directions of distinct elements of `T` are not parallel. -/
theorem generic_dir_nonPar (hG : IsCubicGirthFive G) (W : HexWalk G A) (hW : W.Nonparallel) :
    Generic (fun φ : Phase G A => ∀ s ∈ Tset G A, ∀ s' ∈ Tset G A, s ≠ s' →
      NonPar (W.dir φ s) (W.dir φ s')) := by
  classical
  have key : ∀ p ∈ ((Tset G A) ×ˢ (Tset G A)).filter (fun p => p.1 ≠ p.2),
      Generic (fun φ : Phase G A => NonPar (W.dir φ p.1) (W.dir φ p.2)) := by
    rintro ⟨s, s'⟩ hp
    simp only [mem_filter, mem_product, mem_Tset] at hp
    obtain ⟨⟨hs, hs'⟩, hne⟩ := hp
    have hz : ‖conj (W.u s) * W.u s'‖ = 1 := by
      rw [norm_mul, norm_conj, W.norm_u s hs.1, W.norm_u s' hs'.1, one_mul]
    by_cases hc : comp G A s = comp G A s'
    · -- mates
      refine Generic.of_forall fun φ => ?_
      have hm : AreMates G A s s' := by
        refine ⟨?_, ?_, hne, hc⟩
        · rcases hs.sep_isTerminal_or_isIsolate with h | h
          · exact h
          · exact absurd (h.sep_comp_eq hc) hne
        · rcases hs'.sep_isTerminal_or_isIsolate with h | h
          · exact h
          · exact absurd (h.sep_comp_eq hc.symm) (Ne.symm hne)
      have hnp := nonPar_of_norm (W.norm_u s hs.1) (W.norm_u s' hs'.1) (hW s s' hm).1
        (hW s s' hm).2
      unfold NonPar at hnp ⊢
      rw [HexWalk.sep_conj_dir_mul_dir, hc, sub_self, ofReal_zero, zero_mul, Complex.exp_zero,
        mul_one]
      exact hnp
    · -- independent phases
      set z := conj (W.u s) * W.u s' with hzdef
      let ℓ : Phase G A →L[ℝ] ℝ :=
        ContinuousLinearMap.proj (R := ℝ) (φ := fun _ => ℝ) (comp G A s') -
          ContinuousLinearMap.proj (R := ℝ) (φ := fun _ => ℝ) (comp G A s)
      have hℓ : ∀ θ, ∃ φ, ℓ φ = θ := by
        intro θ
        refine ⟨Pi.single (comp G A s') θ, ?_⟩
        simp [ℓ, Pi.single_apply, Ne.symm hc]
      have hz0 : z.im ≠ 0 ∨ z.re ≠ 0 := by
        by_contra h
        push_neg at h
        have : z = 0 := Complex.ext h.2 h.1
        rw [this, norm_zero] at hz
        exact zero_ne_one hz
      refine (generic_cos_sin ℓ hℓ hz0).mono fun φ hφ => ?_
      unfold NonPar
      rw [HexWalk.sep_conj_dir_mul_dir, exp_mul_I_im_mul]
      exact hφ
  refine (Generic.finset_forall _ key).mono fun φ hφ s hs s' hs' hne => ?_
  exact hφ (s, s') (by simp [hs, hs', hne])

/-- For generic `ψ`, a finite family of conditions `p_j cos ψ_k + q_j sin ψ_k ≠ 0`. -/
theorem generic_cos_sin_family {κ : Type} [Fintype κ] (k : κ) {J : Type*} (s : Finset J)
    (p q : J → ℝ) (hpq : ∀ j ∈ s, p j ≠ 0 ∨ q j ≠ 0) :
    Generic (fun ψ : κ → ℝ => ∀ j ∈ s, p j * Real.cos (ψ k) + q j * Real.sin (ψ k) ≠ 0) := by
  refine Generic.finset_forall s fun j hj => ?_
  have hℓ : ∀ θ, ∃ ψ : κ → ℝ, (ContinuousLinearMap.proj k : (κ → ℝ) →L[ℝ] ℝ) ψ = θ :=
    fun θ => ⟨fun _ => θ, rfl⟩
  exact generic_cos_sin (ContinuousLinearMap.proj k) hℓ (hpq j hj)

end GenericDir

end FaithfulUnitDistance.Sep
