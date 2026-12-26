module

public import FaithfulUnitDistance.Basic.Generic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
public import Mathlib.Analysis.Analytic.Constructions
public import Mathlib.Analysis.Analytic.Linear
public import Mathlib.Algebra.Group.Fin.Basic

@[expose] public section

/-!
# The product identity (3.7) is not an identity in the phases

An abstract form of the second half of the proof of Lemma 3.6. Labels `l` have a parameter
coordinate `π l` and a constant angle `θ l`; the direction of `l` at the parameters `x` is
`exp(i (x (π l) + θ l))`, and `angSin l m x` is the sine of the angle from `l` to `m`. Two distinct
labels with the same coordinate are *mates* (at most one mate per label) and their angles differ by
`δ` with `sin δ ≠ 0` and `sin 2δ ≠ 0` (for hexagon walks `δ ≡ ±60°`, `±120°`).

`circF e g x = ∏ sin²(left pairs) - ∏ sin²(right pairs)` is the difference of the two sides
of (3.7); it is analytic, and for admissible `e, g` (the combinatorial consequences of (i), (ii)
of Lemma 3.6) it is not identically zero.

Deviation from the paper. The paper's step (1) restricts to a connected component `Ξ` of the zero
set of one factor and argues that one factor of the other side vanishes identically on `Ξ`. We
instead restrict to the explicit affine subspace on which the two directions of a left pair are
parallel (`pinEmb`), and use that a finite product of analytic functions that are not
identically zero is not identically zero (`Generic.finset_forall`, `Generic.nonempty`). On this
subspace a factor of the other side vanishes identically only if, after the identification of
the two coordinates, both of its labels have the same coordinate; this gives the same case
distinction as in the paper. Steps (2) and the final contradiction are the paper's.
-/

namespace FaithfulUnitDistance

open Finset

section Abstract

variable {ι L : Type*}

/-- The sine of the angle from label `l` to label `m` at the parameters `x`. -/
noncomputable def angSin (π : L → ι) (θ : L → ℝ) (l m : L) (x : ι → ℝ) : ℝ :=
  Real.sin (x (π m) + θ m - (x (π l) + θ l))

/-- The difference of the two sides of (3.7). -/
noncomputable def circF (π : L → ι) (θ : L → ℝ) {k : ℕ} (e g : Fin (k + 3) → L)
    (x : ι → ℝ) : ℝ :=
  ∏ i, angSin π θ (e (i - 1)) (g i) x ^ 2 - ∏ i, angSin π θ (e i) (g i) x ^ 2

/-- The labels active at the `i`-th anchor of the circuit. -/
def triple [DecidableEq L] {k : ℕ} (e g : Fin (k + 3) → L) (i : Fin (k + 3)) : Finset L := {e (i - 1), e i, g i}

/-- The combinatorial consequences of (i), (ii) in Lemma 3.6. -/
structure Admissible [DecidableEq L] {k : ℕ} (e g : Fin (k + 3) → L) : Prop where
  inj : Function.Injective e
  ne : ∀ i, g i ≠ e (i - 1) ∧ g i ≠ e i
  eg : ∀ i j, e i ≠ g j
  tri : ∀ i j, i ≠ j → ∀ l l', l ≠ l' → l ∈ triple e g i → l' ∈ triple e g i →
    l ∈ triple e g j → l' ∈ triple e g j → False

/-! ## Analyticity -/

theorem analyticOnNhd_coord [Fintype ι] (i : ι) : AnalyticOnNhd ℝ (fun x : ι → ℝ => x i) Set.univ :=
  fun x _ => (ContinuousLinearMap.proj i : (ι → ℝ) →L[ℝ] ℝ).analyticAt x

theorem AnalyticOnNhd.real_sin [Fintype ι] {f : (ι → ℝ) → ℝ} (hf : AnalyticOnNhd ℝ f Set.univ) :
    AnalyticOnNhd ℝ (fun x => Real.sin (f x)) Set.univ :=
  fun x hx => Real.analyticAt_sin.comp (hf x hx)

theorem AnalyticOnNhd.real_cos [Fintype ι] {f : (ι → ℝ) → ℝ} (hf : AnalyticOnNhd ℝ f Set.univ) :
    AnalyticOnNhd ℝ (fun x => Real.cos (f x)) Set.univ :=
  fun x hx => Real.analyticAt_cos.comp (hf x hx)

theorem analyticOnNhd_angSin_comp [Fintype ι] (π : L → ι) (θ : L → ℝ) (l m : L) {E : (ι → ℝ) → ι → ℝ}
    (hE : ∀ γ, AnalyticOnNhd ℝ (fun y => E y γ) Set.univ) :
    AnalyticOnNhd ℝ (fun y => angSin π θ l m (E y)) Set.univ := by
  unfold angSin
  exact AnalyticOnNhd.real_sin
    (((hE (π m)).add analyticOnNhd_const).sub ((hE (π l)).add analyticOnNhd_const))

theorem analyticOnNhd_angSin [Fintype ι] (π : L → ι) (θ : L → ℝ) (l m : L) :
    AnalyticOnNhd ℝ (angSin π θ l m) Set.univ :=
  analyticOnNhd_angSin_comp π θ l m (E := fun y => y) analyticOnNhd_coord

theorem analyticOnNhd_circF [Fintype ι] (π : L → ι) (θ : L → ℝ) {k : ℕ} (e g : Fin (k + 3) → L) :
    AnalyticOnNhd ℝ (circF π θ e g) Set.univ := by
  unfold circF
  apply AnalyticOnNhd.sub
  · exact Finset.analyticOnNhd_fun_prod _ (fun i _ => (analyticOnNhd_angSin π θ _ _).pow 2)
  · exact Finset.analyticOnNhd_fun_prod _ (fun i _ => (analyticOnNhd_angSin π θ _ _).pow 2)

/-- The affine subspace on which coordinate `β` is coordinate `α` plus `c`. -/
noncomputable def pinEmb [DecidableEq ι] (α β : ι) (c : ℝ) (y : ι → ℝ) : ι → ℝ :=
  fun γ => if γ = β then y α + c else y γ

theorem analyticOnNhd_pinEmb [Fintype ι] [DecidableEq ι] (α β : ι) (c : ℝ) (γ : ι) :
    AnalyticOnNhd ℝ (fun y => pinEmb α β c y γ) Set.univ := by
  by_cases h : γ = β
  · simp only [pinEmb, if_pos h]; exact (analyticOnNhd_coord α).add analyticOnNhd_const
  · simp only [pinEmb, if_neg h]; exact analyticOnNhd_coord γ

theorem exists_angSin_ne [DecidableEq ι] (π : L → ι) (θ : L → ℝ) {l m : L} (h : π l ≠ π m) :
    ∃ x, angSin π θ l m x ≠ 0 := by
  refine ⟨Function.update 0 (π m) (Real.pi / 2 + θ l - θ m), ?_⟩
  simp only [angSin, Function.update_self, Function.update_of_ne h, Pi.zero_apply]
  have e : Real.pi / 2 + θ l - θ m + θ m - (0 + θ l) = Real.pi / 2 := by ring
  rw [e, Real.sin_pi_div_two]
  exact one_ne_zero

/-! ## Elementary facts -/

theorem sin_sub_zero_trans {a b c : ℝ} (h1 : Real.sin (a - b) = 0) (h2 : Real.sin (b - c) = 0) :
    Real.sin (a - c) = 0 := by
  obtain ⟨n, hn⟩ := Real.sin_eq_zero_iff.1 h1
  obtain ⟨m, hm⟩ := Real.sin_eq_zero_iff.1 h2
  exact Real.sin_eq_zero_iff.2 ⟨n + m, by push_cast; linarith⟩

theorem sin_sub_zero_symm {a b : ℝ} (h : Real.sin (a - b) = 0) : Real.sin (b - a) = 0 := by
  rw [← neg_sub, Real.sin_neg, h, neg_zero]

theorem fin_sub_one_ne {k : ℕ} (i : Fin (k + 3)) : i - 1 ≠ i := by
  intro h
  have h' := congrArg Fin.val h
  rw [Fin.coe_sub_one] at h'
  split_ifs at h' with h0
  · subst h0; simp at h'
  · have : (i : ℕ) ≠ 0 := fun h => h0 (Fin.ext h)
    omega

theorem fin_add_one_ne {k : ℕ} (i : Fin (k + 3)) : i + 1 ≠ i := by
  intro h
  have := fin_sub_one_ne (i + 1)
  rw [add_sub_cancel_right] at this
  exact this h.symm

/-! ## Step (1) of the proof of Lemma 3.6 -/

/-- If a product of squared sines vanishes wherever the directions of `la`, `mu` (with different
coordinates) are parallel, then one of its pairs is `{la, mu}`, or consists of mates of `la` and
`mu` whose shifts agree modulo `π`. -/
theorem step_pair [Fintype ι] [DecidableEq ι] (π : L → ι) (θ : L → ℝ)
    (hδ : ∀ l l', l ≠ l' → π l = π l' → Real.sin (θ l' - θ l) ≠ 0)
    {n : ℕ} (a b : Fin n → L) (hab : ∀ j, a j ≠ b j) {la mu : L} (hπ : π la ≠ π mu)
    (hvan : ∀ x, angSin π θ la mu x = 0 → ∏ j, angSin π θ (a j) (b j) x ^ 2 = 0) :
    ∃ j, (a j = la ∧ b j = mu) ∨ (a j = mu ∧ b j = la) ∨
      ∃ la' mu', la' ≠ la ∧ π la' = π la ∧ mu' ≠ mu ∧ π mu' = π mu ∧
        ((a j = la' ∧ b j = mu') ∨ (a j = mu' ∧ b j = la')) ∧
        Real.sin ((θ mu' - θ mu) - (θ la' - θ la)) = 0 := by
  classical
  let c : ℝ := θ la - θ mu
  let E : (ι → ℝ) → ι → ℝ := pinEmb (π la) (π mu) c
  have hEβ : ∀ y, E y (π mu) = y (π la) + c := fun y => by simp [E, pinEmb]
  have hEα : ∀ y, E y (π la) = y (π la) := fun y => by simp [E, pinEmb, hπ]
  have hEγ : ∀ y γ, γ ≠ π mu → E y γ = y γ := fun y γ h => by simp [E, pinEmb, h]
  have h0 : ∀ y, angSin π θ la mu (E y) = 0 := by
    intro y
    simp only [angSin, hEβ, hEα, c]
    have : y (π la) + (θ la - θ mu) + θ mu - (y (π la) + θ la) = 0 := by ring
    rw [this, Real.sin_zero]
  have hprod : ∀ y, ∏ j, angSin π θ (a j) (b j) (E y) ^ 2 = 0 := fun y => hvan _ (h0 y)
  have hj : ∃ j, ∀ y, angSin π θ (a j) (b j) (E y) = 0 := by
    by_contra hcon
    push_neg at hcon
    have hgen : Generic (fun y : ι → ℝ =>
        ∀ j ∈ (univ : Finset (Fin n)), angSin π θ (a j) (b j) (E y) ≠ 0) :=
      Generic.finset_forall _ (fun j _ => Generic.of_analytic
        (analyticOnNhd_angSin_comp π θ _ _ (analyticOnNhd_pinEmb (π la) (π mu) c)) (hcon j))
    obtain ⟨y, hy⟩ := hgen.nonempty
    obtain ⟨j, _, hj⟩ := Finset.prod_eq_zero_iff.1 (hprod y)
    exact hy j (mem_univ _) (pow_eq_zero_iff two_ne_zero |>.1 hj)
  obtain ⟨j, hj⟩ := hj
  refine ⟨j, ?_⟩
  -- the value of the factor on the subspace
  have hval : ∀ y, angSin π θ (a j) (b j) (E y) =
      Real.sin (E y (π (b j)) + θ (b j) - (E y (π (a j)) + θ (a j))) := fun y => rfl
  have hhalf : Real.sin (Real.pi / 2) ≠ 0 := by rw [Real.sin_pi_div_two]; exact one_ne_zero
  by_cases hsame : π (a j) = π (b j)
  · exfalso
    have := hj 0
    rw [hval, hsame] at this
    have e : E 0 (π (b j)) + θ (b j) - (E 0 (π (b j)) + θ (a j)) = θ (b j) - θ (a j) := by ring
    rw [e] at this
    exact hδ (a j) (b j) (hab j) hsame this
  by_cases hbβ : π (b j) = π mu
  · by_cases haα : π (a j) = π la
    · -- `a j` has the coordinate of `la`, `b j` that of `mu`
      have hv : ∀ y, angSin π θ (a j) (b j) (E y) = Real.sin ((θ (b j) - θ mu) - (θ (a j) - θ la)) := by
        intro y
        rw [hval, hbβ, haα, hEβ, hEα]
        congr 1; simp only [c]; ring
      have hz := (hv 0).symm.trans (hj 0)
      by_cases h1 : a j = la
      · by_cases h2 : b j = mu
        · exact Or.inl ⟨h1, h2⟩
        · exfalso
          rw [h1, sub_self, sub_zero] at hz
          exact hδ mu (b j) (Ne.symm h2) hbβ.symm hz
      · by_cases h2 : b j = mu
        · exfalso
          rw [h2, sub_self, zero_sub, Real.sin_neg, neg_eq_zero] at hz
          exact hδ la (a j) (Ne.symm h1) haα.symm hz
        · exact Or.inr (Or.inr ⟨a j, b j, h1, haα, h2, hbβ, Or.inl ⟨rfl, rfl⟩, hz⟩)
    · -- `b j` pinned, `a j` free
      exfalso
      have haβ : π (a j) ≠ π mu := fun h => hsame (h.trans hbβ.symm)
      let y : ι → ℝ := Function.update 0 (π (a j)) (c + θ (b j) - θ (a j) - Real.pi / 2)
      have hy1 : y (π la) = 0 := by simp [y, Function.update_of_ne (Ne.symm haα)]
      have hy2 : y (π (a j)) = c + θ (b j) - θ (a j) - Real.pi / 2 := by simp [y]
      have := hj y
      rw [hval, hbβ, hEβ, hEγ y _ haβ, hy1, hy2] at this
      have e : 0 + c + θ (b j) - (c + θ (b j) - θ (a j) - Real.pi / 2 + θ (a j)) =
          Real.pi / 2 := by ring
      rw [e] at this
      exact hhalf this
  · by_cases haβ : π (a j) = π mu
    · by_cases hbα : π (b j) = π la
      · -- `a j` has the coordinate of `mu`, `b j` that of `la`
        have hv : ∀ y, angSin π θ (a j) (b j) (E y) =
            Real.sin ((θ (b j) - θ la) - (θ (a j) - θ mu)) := by
          intro y
          rw [hval, hbα, haβ, hEβ, hEα]
          congr 1; simp only [c]; ring
        have hz := (hv 0).symm.trans (hj 0)
        by_cases h1 : a j = mu
        · by_cases h2 : b j = la
          · exact Or.inr (Or.inl ⟨h1, h2⟩)
          · exfalso
            rw [h1, sub_self, sub_zero] at hz
            exact hδ la (b j) (Ne.symm h2) hbα.symm hz
        · by_cases h2 : b j = la
          · exfalso
            rw [h2, sub_self, zero_sub, Real.sin_neg, neg_eq_zero] at hz
            exact hδ mu (a j) (Ne.symm h1) haβ.symm hz
          · refine Or.inr (Or.inr ⟨b j, a j, h2, hbα, h1, haβ, Or.inr ⟨rfl, rfl⟩, ?_⟩)
            exact sin_sub_zero_symm hz
      · -- `a j` pinned, `b j` free
        exfalso
        let y : ι → ℝ := Function.update 0 (π (b j)) (Real.pi / 2 + c + θ (a j) - θ (b j))
        have hy1 : y (π la) = 0 := by simp [y, Function.update_of_ne (Ne.symm hbα)]
        have hy2 : y (π (b j)) = Real.pi / 2 + c + θ (a j) - θ (b j) := by simp [y]
        have := hj y
        rw [hval, haβ, hEβ, hEγ y _ hbβ, hy1, hy2] at this
        have e : Real.pi / 2 + c + θ (a j) - θ (b j) + θ (b j) - (0 + c + θ (a j)) =
            Real.pi / 2 := by ring
        rw [e] at this
        exact hhalf this
    · -- both free and different
      exfalso
      let y : ι → ℝ := Function.update 0 (π (b j)) (Real.pi / 2 + θ (a j) - θ (b j))
      have hy1 : y (π (a j)) = 0 := by simp [y, Function.update_of_ne hsame]
      have hy2 : y (π (b j)) = Real.pi / 2 + θ (a j) - θ (b j) := by simp [y]
      have := hj y
      rw [hval, hEγ y _ hbβ, hEγ y _ haβ, hy1, hy2] at this
      have e : Real.pi / 2 + θ (a j) - θ (b j) + θ (b j) - (0 + θ (a j)) = Real.pi / 2 := by
        ring
      rw [e] at this
      exact hhalf this

/-! ## The non-identity -/

/-- **Lemma 3.6**, second half: for admissible labels, (3.7) is not an identity. -/
theorem exists_circF_ne [Fintype ι] [DecidableEq ι] [DecidableEq L] (π : L → ι) (θ : L → ℝ)
    (hmate : ∀ l a b, a ≠ l → π a = π l → b ≠ l → π b = π l → a = b)
    (hδ : ∀ l l', l ≠ l' → π l = π l' →
      Real.sin (θ l' - θ l) ≠ 0 ∧ Real.sin (2 * (θ l' - θ l)) ≠ 0)
    {k : ℕ} {e g : Fin (k + 3) → L} (hadm : Admissible e g) :
    ∃ x, circF π θ e g x ≠ 0 := by
  classical
  by_contra hcon
  push_neg at hcon
  have hid : ∀ x, ∏ i, angSin π θ (e (i - 1)) (g i) x ^ 2 = ∏ i, angSin π θ (e i) (g i) x ^ 2 :=
    fun x => sub_eq_zero.1 (hcon x)
  have hδ1 : ∀ l l', l ≠ l' → π l = π l' → Real.sin (θ l' - θ l) ≠ 0 :=
    fun l l' h1 h2 => (hδ l l' h1 h2).1
  have mem1 : ∀ i, e (i - 1) ∈ triple e g i := fun i => by simp [triple]
  have mem2 : ∀ i, e i ∈ triple e g i := fun i => by simp [triple]
  have mem3 : ∀ i, g i ∈ triple e g i := fun i => by simp [triple]
  -- step (1) for left pairs
  have hL : ∀ i, π (e (i - 1)) ≠ π (g i) → ∃ j la' mu', la' ≠ e (i - 1) ∧
      π la' = π (e (i - 1)) ∧ mu' ≠ g i ∧ π mu' = π (g i) ∧
      ((e j = la' ∧ g j = mu') ∨ (e j = mu' ∧ g j = la')) ∧
      Real.sin ((θ mu' - θ (g i)) - (θ la' - θ (e (i - 1)))) = 0 := by
    intro i hi
    obtain ⟨j, hj⟩ := step_pair π θ hδ1 e g (fun j => (hadm.ne j).2.symm) hi (fun x hx => by
      rw [← hid x]; exact Finset.prod_eq_zero (mem_univ i) (by simp [hx]))
    rcases hj with ⟨h1, h2⟩ | ⟨h1, _⟩ | h
    · exfalso
      have hji : j = i - 1 := hadm.inj h1
      rw [hji] at h2
      refine hadm.tri (i - 1) i (fin_sub_one_ne i) (e (i - 1)) (g i) (hadm.eg _ _)
        (mem2 _) ?_ (mem1 i) (mem3 i)
      rw [← h2]; exact mem3 _
    · exact absurd h1 (hadm.eg j i)
    · obtain ⟨la', mu', h⟩ := h
      exact ⟨j, la', mu', h⟩
  -- step (1) for right pairs
  have hR : ∀ i, π (e i) ≠ π (g i) → ∃ j la' mu', la' ≠ e i ∧
      π la' = π (e i) ∧ mu' ≠ g i ∧ π mu' = π (g i) ∧
      ((e (j - 1) = la' ∧ g j = mu') ∨ (e (j - 1) = mu' ∧ g j = la')) ∧
      Real.sin ((θ mu' - θ (g i)) - (θ la' - θ (e i))) = 0 := by
    intro i hi
    obtain ⟨j, hj⟩ := step_pair π θ hδ1 (fun j => e (j - 1)) g (fun j => (hadm.ne j).1.symm) hi
      (fun x hx => by
        beta_reduce
        rw [hid x]; exact Finset.prod_eq_zero (mem_univ i) (by simp [hx]))
    rcases hj with ⟨h1, h2⟩ | ⟨h1, _⟩ | h
    · exfalso
      have hji : j - 1 = i := hadm.inj h1
      have hj' : j = i + 1 := by rw [← hji, sub_add_cancel]
      rw [hj'] at h2
      refine hadm.tri i (i + 1) (fin_add_one_ne i).symm (e i) (g i) (hadm.eg _ _)
        (mem2 i) (mem3 i) ?_ ?_
      · have := mem1 (i + 1); rwa [add_sub_cancel_right] at this
      · rw [← h2]; exact mem3 _
    · exact absurd h1 (hadm.eg _ i)
    · obtain ⟨la', mu', h⟩ := h
      exact ⟨j, la', mu', h⟩
  -- mates
  let mateOf : L → L := fun l => if h : ∃ l', l' ≠ l ∧ π l' = π l then h.choose else l
  have hmateOf : ∀ l l', l' ≠ l → π l' = π l → mateOf l = l' := by
    intro l l' h1 h2
    have hex : ∃ l', l' ≠ l ∧ π l' = π l := ⟨l', h1, h2⟩
    simp only [mateOf, dif_pos hex]
    exact hmate l _ _ hex.choose_spec.1 hex.choose_spec.2 h1 h2
  let D : L → ℝ := fun l => θ (mateOf l) - θ l
  -- step (2): no pair consists of mates
  have h2a : ∀ i, π (e i) ≠ π (g i) := by
    intro i hi
    have hm : g i ≠ e i := (hadm.ne i).2
    by_cases hl : π (e (i - 1)) = π (g i)
    · have hne : e (i - 1) ≠ e i := fun h => fin_sub_one_ne i (hadm.inj h)
      exact (hadm.ne i).1 (hmate (e i) (g i) (e (i - 1)) hm hi.symm hne (hl.trans hi.symm))
    · obtain ⟨j, la', mu', _, hla', hmu'1, hmu'2, hor, _⟩ := hL i hl
      have hmu : mu' = e i := hmate (g i) mu' (e i) hmu'1 hmu'2 (Ne.symm hm) hi
      rcases hor with ⟨_, h⟩ | ⟨h1, h2⟩
      · exact hadm.eg i j (h.trans hmu).symm
      · have hj : j = i := hadm.inj (h1.trans hmu)
        rw [hj] at h2
        rw [← h2] at hla'
        exact hl hla'.symm
  have h2b : ∀ i, π (e (i - 1)) ≠ π (g i) := by
    intro i hl
    have hm : g i ≠ e (i - 1) := (hadm.ne i).1
    obtain ⟨j, la', mu', _, hla', hmu'1, hmu'2, hor, _⟩ := hR i (h2a i)
    have hmu : mu' = e (i - 1) := hmate (g i) mu' (e (i - 1)) hmu'1 hmu'2 (Ne.symm hm) hl
    rcases hor with ⟨_, h⟩ | ⟨h1, h2⟩
    · exact hadm.eg _ j (h.trans hmu).symm
    · have hj : j - 1 = i - 1 := hadm.inj (h1.trans hmu)
      have hj' : j = i := sub_left_injective hj
      rw [hj'] at h2
      rw [← h2] at hla'
      exact h2a i hla'.symm
  -- the shifts along the circuit
  have hDL : ∀ i, Real.sin (D (g i) - D (e (i - 1))) = 0 := by
    intro i
    obtain ⟨j, la', mu', hla'1, hla'2, hmu'1, hmu'2, _, hz⟩ := hL i (h2b i)
    simp only [D, hmateOf _ _ hla'1 hla'2, hmateOf _ _ hmu'1 hmu'2]
    exact hz
  have hDR : ∀ i, Real.sin (D (g i) - D (e i)) = 0 := by
    intro i
    obtain ⟨j, la', mu', hla'1, hla'2, hmu'1, hmu'2, _, hz⟩ := hR i (h2a i)
    simp only [D, hmateOf _ _ hla'1 hla'2, hmateOf _ _ hmu'1 hmu'2]
    exact hz
  have hstep : ∀ i, Real.sin (D (e i) - D (e (i - 1))) = 0 :=
    fun i => sin_sub_zero_trans (sin_sub_zero_symm (hDR i)) (hDL i)
  have hall : ∀ m (hm : m < k + 3), Real.sin (D (e ⟨m, hm⟩) - D (e 0)) = 0 := by
    intro m
    induction m with
    | zero => intro hm; simp
    | succ m ih =>
      intro hm
      have hsub : (⟨m + 1, hm⟩ : Fin (k + 3)) - 1 = ⟨m, by omega⟩ := by
        ext
        rw [Fin.coe_sub_one, if_neg (by simp [Fin.ext_iff])]
        simp
      have := hstep ⟨m + 1, hm⟩
      rw [hsub] at this
      exact sin_sub_zero_trans this (ih (by omega))
  have hall' : ∀ i, Real.sin (D (e i) - D (e 0)) = 0 := fun i => hall i.1 i.2
  -- the mate of `e 0` occurs in the circuit
  obtain ⟨j, la', mu', hla'1, hla'2, _, _, hor, _⟩ := hL 1 (h2b 1)
  rw [sub_self] at hla'1 hla'2
  have hDla : Real.sin (D la' - D (e 0)) = 0 := by
    rcases hor with ⟨h1, _⟩ | ⟨_, h2⟩
    · rw [← h1]; exact hall' j
    · rw [← h2]; exact sin_sub_zero_trans (hDR j) (hall' j)
  have hm1 : mateOf (e 0) = la' := hmateOf _ _ hla'1 hla'2
  have hm2 : mateOf la' = e 0 := hmateOf _ _ (Ne.symm hla'1) hla'2.symm
  simp only [D, hm1, hm2] at hDla
  have e2 : θ (e 0) - θ la' - (θ la' - θ (e 0)) = -(2 * (θ la' - θ (e 0))) := by ring
  rw [e2, Real.sin_neg, neg_eq_zero] at hDla
  exact (hδ (e 0) la' (Ne.symm hla'1) hla'2.symm).2 hDla

end Abstract

end FaithfulUnitDistance
