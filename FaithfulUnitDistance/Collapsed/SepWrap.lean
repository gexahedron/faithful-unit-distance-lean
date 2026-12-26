module

public import FaithfulUnitDistance.Collapsed.SepCore5

@[expose] public section

/-!
# Theorem 3.10(b)

`separation_b` is the second assertion of Theorem 3.10, with the hypotheses and the conclusion
of the contract `separation`. The generic set of phases is the one on which the rows are
independent (`rowsIndep_generic`), the directions are pairwise non-parallel, and, for generic
`ψ`, `n = exp(iψ)` satisfies the forest form of Lemma 3.6 and is parallel to no `u_t`. The
dependence of `T' ∪ {*}` comes from `vanishesOn_Kspace_iff` applied to the loads
`n[x] - n[y]` for `n = 1` and `n = i` (`family_of_two`).
-/

namespace FaithfulUnitDistance.Sep

open SimpleGraph Finset Complex
open scoped ComplexConjugate InnerProductSpace

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
  {A : Finset V}

section SepWrap

/-- The pairing of the load `m[x] - m[y]` with `U`. -/
theorem pairing_single_sub {x y : V} (hx : x ∈ A) (hy : y ∈ A) (m : ℂ) (U : V → ℂ) :
    pairing A (single x m - single y m) U = ⟪m, U x⟫_ℝ - ⟪m, U y⟫_ℝ := by
  unfold pairing
  simp only [Pi.sub_apply, inner_sub_left, sum_sub_distrib]
  congr 1
  · rw [sum_eq_single_of_mem x hx (fun b _ hb => by simp [single, Pi.single_eq_of_ne hb])]
    simp [single]
  · rw [sum_eq_single_of_mem y hy (fun b _ hb => by simp [single, Pi.single_eq_of_ne hb])]
    simp [single]

/-- `U_x = U_y` on `K` makes the loads `m[x] - m[y]` vanish. -/
theorem vanishesOn_of_eq {u : V → ℂ} {T' : Finset V} {x y : V} (hx : x ∈ A) (hy : y ∈ A)
    (h : ∀ U ∈ Kspace G A u T', U x = U y) (m : ℂ) :
    VanishesOn A (single x m - single y m) (Kspace G A u T') := by
  intro U hU
  rw [pairing_single_sub hx hy, h U hU, sub_self]

/-- Conversely, if all loads `m[x] - m[y]` vanish, then `U_x = U_y` on `K`. -/
theorem eq_of_vanishesOn {u : V → ℂ} {T' : Finset V} {x y : V} (hx : x ∈ A) (hy : y ∈ A)
    (h : ∀ m : ℂ, VanishesOn A (single x m - single y m) (Kspace G A u T')) :
    ∀ U ∈ Kspace G A u T', U x = U y := by
  intro U hU
  have h1 := h 1 U hU
  have h2 := h I U hU
  rw [pairing_single_sub hx hy, ← inner_sub_right] at h1 h2
  rw [← sub_eq_zero]
  apply Complex.ext
  · have := h1
    simp only [Complex.inner, one_mul, map_one] at this
    simpa using this
  · have := h2
    simp only [Complex.inner] at this
    simpa using this

/-- The coefficients of `m[x] - m[y]` from those of `1[x] - 1[y]` and `i[x] - i[y]`. -/
theorem family_of_two {u : V → ℂ} {T' : Finset V} {x y : V} {c1 cI : V → V → ℝ}
    (hc1s : ∀ t ∈ T', ∑ a ∈ N G A t, c1 t a = 0)
    (hc1b : ∀ a ∈ A, ∑ t ∈ T'.filter (fun t => a ∈ N G A t), c1 t a • u t =
      (single x 1 - single y 1) a)
    (hcIs : ∀ t ∈ T', ∑ a ∈ N G A t, cI t a = 0)
    (hcIb : ∀ a ∈ A, ∑ t ∈ T'.filter (fun t => a ∈ N G A t), cI t a • u t =
      (single x I - single y I) a) (m : ℂ) :
    (∀ t ∈ T', ∑ a ∈ N G A t, (m.re * c1 t a + m.im * cI t a) = 0) ∧
      ∀ a ∈ A, ∑ t ∈ T'.filter (fun t => a ∈ N G A t), (m.re * c1 t a + m.im * cI t a) • u t =
        single x m a - single y m a := by
  constructor
  · intro t ht
    rw [sum_add_distrib, ← mul_sum, ← mul_sum, hc1s t ht, hcIs t ht]; ring
  · intro a ha
    have e1 := hc1b a ha
    have e2 := hcIb a ha
    simp only [add_smul, mul_smul]
    rw [sum_add_distrib, ← smul_sum, ← smul_sum, e1, e2]
    simp only [Pi.sub_apply, single, Pi.single_apply]
    split_ifs <;> apply Complex.ext <;> simp

/-- **Theorem 3.10 (b)** in the form used by `separation`. -/
theorem separation_b (hG : IsCubicGirthFive G) (hA : IsMinimumSet G A) (W : HexWalk G A)
    (hW : W.Nonparallel) {T' : Finset V} (hT' : T' ⊆ Tset G A) {x y : V} (hx : x ∈ A)
    (hy : y ∈ A) (hxy : x ≠ y)
    (h : ¬ ∃ Q, IsPacket G A Q ∧ ContainsPacket G T' Q ∧ x ∈ Q ∧ y ∈ Q) :
    Generic (fun φ : Phase G A => ∃ U ∈ Kspace G A (W.dir φ) T', U x ≠ U y) := by
  have hsl := (generic_circuitFree hG hA W hW (sepLabels G A T' x y) (fun l t hl => by
    cases l with
    | none => simp [sepLabels] at hl
    | some i =>
      simp [sepLabels] at hl
      rw [← hl]
      exact mem_Tset.1 (hT' (elemOf_mem T' i)))).slice
  refine ((generic_dir_nonPar hG W hW).and hsl).mono fun φ ⟨hpar, hψ⟩ => ?_
  by_contra hcon
  push_neg at hcon
  have hT'A : ∀ t ∈ T', t ∉ A := fun t ht => (mem_Tset.1 (hT' ht)).1
  have hvan := vanishesOn_of_eq hx hy hcon
  obtain ⟨c1, hc1s, hc1b⟩ := (vanishesOn_Kspace_iff (W.dir φ) T' hT'A _).1 (hvan 1)
  obtain ⟨cI, hcIs, hcIb⟩ := (vanishesOn_Kspace_iff (W.dir φ) T' hT'A _).1 (hvan I)
  have hfam := family_of_two hc1s hc1b hcIs hcIb
  have hunit : ∀ t ∈ T', W.dir φ t ≠ 0 := fun t ht h0 => by
    have := W.sep_norm_dir φ (hT'A t ht)
    rw [h0, norm_zero] at this
    exact zero_ne_one this
  classical
  set P := (T' ×ˢ A).filter (fun p => c1 p.1 p.2 ≠ 0 ∨ cI p.1 p.2 ≠ 0) with hPdef
  have G1 := generic_cos_sin_family (κ := Unit) () P (fun j => c1 j.1 j.2) (fun j => cI j.1 j.2)
    (fun j hj => (mem_filter.1 hj).2)
  have G2 := generic_cos_sin_family (κ := Unit) () T' (fun t => (W.dir φ t).im)
    (fun t => -(W.dir φ t).re) (fun t ht => by
      by_contra h'
      push_neg at h'
      apply hunit t ht
      apply Complex.ext
      · simpa using h'.2
      · simpa using h'.1)
  obtain ⟨ψ, hcf, h1, h2⟩ := (hψ.and (G1.and G2)).nonempty
  set n : ℂ := Complex.exp (↑(ψ ()) * Complex.I) with hndef
  have hnre : n.re = Real.cos (ψ ()) := Complex.exp_ofReal_mul_I_re _
  have hnim : n.im = Real.sin (ψ ()) := Complex.exp_ofReal_mul_I_im _
  set c : V → V → ℝ := fun t a => n.re * c1 t a + n.im * cI t a with hcdef
  have D : SepData G A T' (W.dir φ) x y n c := {
    hG := hG
    hA := hA
    hT := hT'
    hx := hx
    hy := hy
    hxy := hxy
    par := fun s hs s' hs' hne => hpar s (hT' hs) s' (hT' hs') hne
    unit := hunit
    npn := fun s hs => by
      unfold NonPar
      rw [hndef, conj_exp_mul_I, mul_comm, exp_mul_I_im_mul, Real.cos_neg, Real.sin_neg]
      have := h2 s hs
      intro h0
      apply this
      linear_combination h0
    hn := Complex.exp_ne_zero _
    sum0 := (hfam n).1
    bal := (hfam n).2
    forest := fun S E star hSA hS hE hstar htri hii =>
      sep_forest hG hxy W φ ψ hcf (hfam n).1 (hfam n).2 S E star hSA hS hE hstar htri hii }
  refine D.core h c1 cI (fun t a => rfl) hfam (fun t ht a ha hpq => ?_)
  have := h1 (t, a) (mem_filter.2 ⟨mem_product.2 ⟨ht, mem_A_of_mem_N ha⟩, hpq⟩)
  simp only [hcdef, hnre, hnim]
  intro h0
  apply this
  linear_combination h0

end SepWrap

end FaithfulUnitDistance.Sep
