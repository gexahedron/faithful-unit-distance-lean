module

public import FaithfulUnitDistance.TwoLevel.Flex

@[expose] public section

/-!
# The spaces `H_C`: equations (19), (20), (21) and Lemma 5.4

* The corners of a packet are enumerated as `cor C : Fin 4 → V`; `sC C a b` is the site `t_ab` and
  `rr C a b` its third anchor `r_ab`.
* (19) ⟺ (20) (`inH_iff_tri`): `X ∈ H_C` iff the three *triangle equations* (20) for the triples
  `{0,1,2}, {0,1,3}, {0,2,3}` hold (the triples containing `i₀ = cor C 0`).
* (21): the normalised triangle rows `triRow x C k`, loads whose coefficients are analytic in the
  shapes; `mem_Kcirc_iff_rows`: for shapes with `sin θ_i ≠ 0`, `K°` is cut out of `K(T°)` by the
  normalised triangle rows.
* **Lemma 5.4** (`span_H`).

## Deviations from the paper

* The triangle rows are taken in the normalised form (21) throughout; the form (20) appears only as
  `triF` in the proof of `mem_Kcirc_iff_rows`.
* In Lemma 5.4 the hypothesis quantifies over all families `κ` of distinct reals on the corners
  instead of over shapes; the passage to shapes (`θ_i = π/2 - arctan κ_i`) is done where the lemma is
  used (Proposition 5.5 (b)).
-/

set_option linter.unusedSectionVars false

namespace FaithfulUnitDistance

namespace TwoLevel

open SimpleGraph Finset Complex
open scoped InnerProductSpace ComplexConjugate

/-! ### Four points -/

section Four

/-- The triangles `{0, triJ k, triL k}` containing `0`. -/
def triJ : Fin 3 → Fin 4 := ![1, 1, 2]

/-- See `triJ`. -/
def triL : Fin 3 → Fin 4 := ![2, 3, 3]

theorem triJ_ne_zero (k : Fin 3) : triJ k ≠ 0 := by fin_cases k <;> decide

theorem triL_ne_zero (k : Fin 3) : triL k ≠ 0 := by fin_cases k <;> decide

theorem triJ_ne_triL (k : Fin 3) : triJ k ≠ triL k := by fin_cases k <;> decide

/-- **Equation (20)** for the triangle `{0, triJ k, triL k}`. -/
def triF (κ : Fin 4 → ℝ) (Y : Fin 4 → Fin 4 → ℝ) (k : Fin 3) : ℝ :=
  (κ 0 - κ (triJ k)) * Y 0 (triJ k) + (κ (triJ k) - κ (triL k)) * Y (triJ k) (triL k) +
    (κ (triL k) - κ 0) * Y (triL k) 0

/-- **Equation (21)**, the normalised triangle row. -/
noncomputable def triN (θ : Fin 4 → ℝ) (Y : Fin 4 → Fin 4 → ℝ) (k : Fin 3) : ℝ :=
  Real.sin (θ (triJ k) - θ 0) * Real.sin (θ (triL k)) * Y 0 (triJ k) +
    Real.sin (θ (triL k) - θ (triJ k)) * Real.sin (θ 0) * Y (triJ k) (triL k) +
    Real.sin (θ 0 - θ (triL k)) * Real.sin (θ (triJ k)) * Y (triL k) 0

/-- **(19) ⟺ (20)** on four points. -/
theorem H_iff_tri (κ : Fin 4 → ℝ) (Y : Fin 4 → Fin 4 → ℝ) (hY : ∀ a b, Y a b = Y b a) :
    (∃ η : Fin 4 → ℝ, ∀ a b, a ≠ b → (κ a - κ b) * Y a b = η a - η b) ↔
      ∀ k, triF κ Y k = 0 := by
  constructor
  · rintro ⟨η, hη⟩ k
    fin_cases k
    · have h1 := hη 0 1 (by decide)
      have h2 := hη 1 2 (by decide)
      have h3 := hη 2 0 (by decide)
      simp only [triF, triJ, triL]
      simp only [Fin.zero_eta, Fin.isValue, Matrix.cons_val_zero]
      linear_combination h1 + h2 + h3
    · have h1 := hη 0 1 (by decide)
      have h2 := hη 1 3 (by decide)
      have h3 := hη 3 0 (by decide)
      simp only [triF, triJ, triL]
      simp only [Fin.mk_one, Fin.isValue, Matrix.cons_val_one, Matrix.cons_val_zero]
      linear_combination h1 + h2 + h3
    · have h1 := hη 0 2 (by decide)
      have h2 := hη 2 3 (by decide)
      have h3 := hη 3 0 (by decide)
      simp only [triF, triJ, triL]
      simp only [Fin.reduceFinMk, Fin.isValue, Matrix.cons_val_two, Matrix.cons_val_one,
        Matrix.cons_val_zero, Matrix.tail_cons, Matrix.head_cons]
      linear_combination h1 + h2 + h3
  · intro h
    have h0 := h 0
    have h1 := h 1
    have h2 := h 2
    simp only [triF, triJ, triL, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons] at h0 h1 h2
    refine ⟨![0, (κ 1 - κ 0) * Y 0 1, (κ 2 - κ 0) * Y 0 2, (κ 3 - κ 0) * Y 0 3], ?_⟩
    have e10 := hY 1 0
    have e20 := hY 2 0
    have e30 := hY 3 0
    have e21 := hY 2 1
    have e31 := hY 3 1
    have e32 := hY 3 2
    simp only [e10, e20, e30, e21, e31, e32] at h0 h1 h2
    intro a b hab
    fin_cases a <;> fin_cases b <;>
      simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.isValue, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three, Matrix.tail_cons,
        Matrix.head_cons, ne_eq, not_true_eq_false, e10, e20, e30, e21, e31, e32] at hab ⊢ <;>
      first
      | ring1
      | linear_combination h0
      | linear_combination -h0
      | linear_combination h1
      | linear_combination -h1
      | linear_combination h2
      | linear_combination -h2

theorem cot_sub_mul {a b : ℝ} (ha : Real.sin a ≠ 0) (hb : Real.sin b ≠ 0) :
    (Real.cot a - Real.cot b) * Real.sin a * Real.sin b = Real.sin (b - a) := by
  rw [Real.cot_eq_cos_div_sin, Real.cot_eq_cos_div_sin, Real.sin_sub]
  field_simp

/-- **(20) ⟺ (21).** -/
theorem triN_eq (θ : Fin 4 → ℝ) (Y : Fin 4 → Fin 4 → ℝ) (k : Fin 3)
    (h : ∀ a, Real.sin (θ a) ≠ 0) :
    triN θ Y k = Real.sin (θ 0) * Real.sin (θ (triJ k)) * Real.sin (θ (triL k)) *
      triF (fun a => Real.cot (θ a)) Y k := by
  unfold triN triF
  rw [← cot_sub_mul (h 0) (h (triJ k)), ← cot_sub_mul (h (triJ k)) (h (triL k)),
    ← cot_sub_mul (h (triL k)) (h 0)]
  ring

theorem sin_sub_ne_zero {a b : ℝ} (ha : Real.sin a ≠ 0) (hb : Real.sin b ≠ 0)
    (h : Real.cot a ≠ Real.cot b) : Real.sin (b - a) ≠ 0 := by
  rw [← cot_sub_mul ha hb]
  exact mul_ne_zero (mul_ne_zero (sub_ne_zero.mpr h) ha) hb

end Four

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
  {A : Finset V}

/-! ### Enumerating the corners -/

section Cor

/-- The corners of a packet, enumerated. -/
noncomputable def cor (C : Pk G A) (a : Fin 4) : V :=
  (C.1.equivFin.symm (Fin.cast C.2.1.card.symm a)).1

theorem cor_mem (C : Pk G A) (a : Fin 4) : cor C a ∈ C.1 := (C.1.equivFin.symm _).2

theorem cor_injective (C : Pk G A) : Function.Injective (cor C) := by
  intro a b h
  have h1 : C.1.equivFin.symm (Fin.cast C.2.1.card.symm a) =
      C.1.equivFin.symm (Fin.cast C.2.1.card.symm b) := Subtype.ext h
  exact (Fin.cast_inj _).mp (C.1.equivFin.symm.injective h1)

theorem cor_ne (C : Pk G A) {a b : Fin 4} (h : a ≠ b) : cor C a ≠ cor C b :=
  fun h' => h (cor_injective C h')

theorem exists_cor (C : Pk G A) {v : V} (hv : v ∈ C.1) : ∃ a, cor C a = v := by
  refine ⟨Fin.cast C.2.1.card (C.1.equivFin ⟨v, hv⟩), ?_⟩
  simp [cor]

/-- The index of a corner. -/
noncomputable def corIdx (C : Pk G A) (v : V) : Fin 4 := by
  classical
  exact if h : ∃ a, cor C a = v then h.choose else 0

theorem cor_corIdx (C : Pk G A) {v : V} (hv : v ∈ C.1) : cor C (corIdx C v) = v := by
  classical
  have h := exists_cor C hv
  unfold corIdx
  rw [dif_pos h]
  exact h.choose_spec

theorem corIdx_cor (C : Pk G A) (a : Fin 4) : corIdx C (cor C a) = a :=
  cor_injective C (cor_corIdx C (cor_mem C a))

/-- The site `t_ab`. -/
noncomputable def sC (C : Pk G A) (a b : Fin 4) : V := site G (cor C a) (cor C b)

/-- The third anchor `r_ab`. -/
noncomputable def rr (C : Pk G A) (a b : Fin 4) : V := third G A (sC C a b)

theorem sC_isSiteOf (C : Pk G A) {a b : Fin 4} (h : a ≠ b) : IsSiteOf G C.1 (sC C a b) :=
  C.isSiteOf_site (cor_mem C a) (cor_mem C b) (cor_ne C h)

theorem sC_comm (hG : IsCubicGirthFive G) (C : Pk G A) (a b : Fin 4) : sC C a b = sC C b a := by
  by_cases h : a = b
  · rw [h]
  · exact C.site_comm hG (cor_mem C a) (cor_mem C b) (cor_ne C h)

/-- The two corners adjacent to a site of a packet. -/
theorem filter_adj_site (hG : IsCubicGirthFive G) (C : Pk G A) {i j : V} (hi : i ∈ C.1)
    (hj : j ∈ C.1) (hij : i ≠ j) : C.1.filter (fun k => G.Adj k (site G i j)) = {i, j} := by
  have hs := C.site_adj hi hj hij
  ext k
  simp only [mem_filter, mem_insert, mem_singleton]
  constructor
  · rintro ⟨hk, hkt⟩
    by_contra hne
    push_neg at hne
    have := C.2.1.distinct i hi j hj k hk i hi _ hij hne.1 hs.1 hs.2 hkt hs.1
    have hk' : k ∈ ({i, j} : Finset V) := by rw [this]; simp
    simp only [mem_insert, mem_singleton] at hk'
    rcases hk' with h | h
    · exact hne.1 h
    · exact hne.2 h
  · rintro (rfl | rfl)
    · exact ⟨hi, hs.1⟩
    · exact ⟨hj, hs.2⟩

/-- Sums over the sites of a packet are sums over the six pairs of corners. -/
theorem sum_siteSet (hG : IsCubicGirthFive G) (C : Pk G A) (f : V → ℝ) :
    ∑ t ∈ siteSet G A C, f t =
      ∑ p ∈ (univ : Finset (Fin 4 × Fin 4)).filter (fun p => p.1 < p.2), f (sC C p.1 p.2) := by
  symm
  refine Finset.sum_nbij (fun p => sC C p.1 p.2) ?_ ?_ ?_ (fun _ _ => rfl)
  · intro p hp
    have hp' : p.1 < p.2 := (mem_filter.mp hp).2
    exact mem_siteSet.mpr (sC_isSiteOf C hp'.ne)
  · intro p hp p' hp' h
    have hp1 : p.1 < p.2 := (mem_filter.mp hp).2
    have hp2 : p'.1 < p'.2 := (mem_filter.mp hp').2
    have hs := C.site_adj (cor_mem C p.1) (cor_mem C p.2) (cor_ne C hp1.ne)
    have hs' := C.site_adj (cor_mem C p'.1) (cor_mem C p'.2) (cor_ne C hp2.ne)
    have h' : sC C p.1 p.2 = sC C p'.1 p'.2 := h
    unfold sC at h'
    rw [← h'] at hs'
    have hd := C.2.1.distinct _ (cor_mem C p.1) _ (cor_mem C p.2) _ (cor_mem C p'.1) _
      (cor_mem C p'.2) _ (cor_ne C hp1.ne) (cor_ne C hp2.ne) hs.1 hs.2 hs'.1 hs'.2
    have m1 : cor C p.1 ∈ ({cor C p'.1, cor C p'.2} : Finset V) := by rw [← hd]; simp
    have m2 : cor C p.2 ∈ ({cor C p'.1, cor C p'.2} : Finset V) := by rw [← hd]; simp
    simp only [mem_insert, mem_singleton] at m1 m2
    have inj := cor_injective C
    rcases m1 with m1 | m1 <;> rcases m2 with m2 | m2
    · exact absurd (inj (m1.trans m2.symm)) hp1.ne
    · exact Prod.ext (inj m1) (inj m2)
    · have e1 := inj m1
      have e2 := inj m2
      rw [e1, e2] at hp1
      exact absurd (hp1.trans hp2) (lt_irrefl _)
    · exact absurd (inj (m1.trans m2.symm)) hp1.ne
  · intro t ht
    have ht' := mem_siteSet.mp ht
    obtain ⟨i, hi, j, hj, hij, hit, hjt⟩ := ht'
    obtain ⟨a, rfl⟩ := exists_cor C hi
    obtain ⟨b, rfl⟩ := exists_cor C hj
    have hab : a ≠ b := fun h => hij (by rw [h])
    rcases lt_or_gt_of_ne hab with h | h
    · refine ⟨(a, b), mem_filter.mpr ⟨mem_univ _, h⟩, ?_⟩
      exact (eq_site hG hij hit hjt).symm
    · refine ⟨(b, a), mem_filter.mpr ⟨mem_univ _, h⟩, ?_⟩
      exact (eq_site hG (Ne.symm hij) hjt hit).symm

/-- The values of a vector on the sites of `C`, as a symmetric matrix. -/
noncomputable def Ymat (C : Pk G A) (X : V → ℝ) (a b : Fin 4) : ℝ := X (sC C a b)

theorem Ymat_symm (hG : IsCubicGirthFive G) (C : Pk G A) (X : V → ℝ) (a b : Fin 4) :
    Ymat C X a b = Ymat C X b a := by
  unfold Ymat
  rw [sC_comm hG]

theorem inH_iff_fin (C : Pk G A) (κ X : V → ℝ) :
    InH G κ C.1 X ↔
      ∃ η : Fin 4 → ℝ, ∀ a b, a ≠ b → (κ (cor C a) - κ (cor C b)) * Ymat C X a b = η a - η b := by
  constructor
  · rintro ⟨η, hη⟩
    exact ⟨fun a => η (cor C a), fun a b hab =>
      hη _ (cor_mem C a) _ (cor_mem C b) (cor_ne C hab)⟩
  · rintro ⟨η, hη⟩
    refine ⟨fun v => η (corIdx C v), fun i hi j hj hij => ?_⟩
    have hij' : corIdx C i ≠ corIdx C j := fun h => hij (by
      rw [← cor_corIdx C hi, ← cor_corIdx C hj, h])
    have := hη _ _ hij'
    rw [cor_corIdx C hi, cor_corIdx C hj] at this
    unfold Ymat sC at this
    rw [cor_corIdx C hi, cor_corIdx C hj] at this
    exact this

/-- **(19) ⟺ (20).** -/
theorem inH_iff_tri (hG : IsCubicGirthFive G) (C : Pk G A) (κ X : V → ℝ) :
    InH G κ C.1 X ↔ ∀ k, triF (fun a => κ (cor C a)) (Ymat C X) k = 0 := by
  rw [inH_iff_fin]
  exact H_iff_tri _ _ (Ymat_symm hG C X)

/-- `X` agrees with `X'` on the sites of `C`. -/
theorem InH.congr {C : Pk G A} {κ X X' : V → ℝ} (h : InH G κ C.1 X)
    (hXX' : ∀ t, IsSiteOf G C.1 t → X t = X' t) : InH G κ C.1 X' := by
  obtain ⟨η, hη⟩ := h
  refine ⟨η, fun i hi j hj hij => ?_⟩
  rw [← hXX' _ (C.isSiteOf_site hi hj hij)]
  exact hη i hi j hj hij

theorem InH.of_zero {C : Pk G A} {κ X : V → ℝ} (h : ∀ t, IsSiteOf G C.1 t → X t = 0) :
    InH G κ C.1 X :=
  InH.zero.congr fun t ht => (h t ht).symm

end Cor

/-! ### The triangle rows -/

section Rows

/-- The shape angles of `C`, enumerated. -/
noncomputable def thC (x : Param G A → ℝ) (C : Pk G A) (a : Fin 4) : ℝ := shape x (cor C a)

/-- **The normalised triangle rows (21)**, as loads on `A°`. -/
noncomputable def triRow (x : Param G A → ℝ) (C : Pk G A) (k : Fin 3) : V → ℂ :=
  (Real.sin (thC x C (triJ k) - thC x C 0) * Real.sin (thC x C (triL k))) •
      single (rr C 0 (triJ k)) (zdir x C) +
    (Real.sin (thC x C (triL k) - thC x C (triJ k)) * Real.sin (thC x C 0)) •
      single (rr C (triJ k) (triL k)) (zdir x C) +
    (Real.sin (thC x C 0 - thC x C (triL k)) * Real.sin (thC x C (triJ k))) •
      single (rr C (triL k) 0) (zdir x C)

theorem rr_mem_Acirc (hG : IsCubicGirthFive G) (hA : IsMinimumSet G A) (C : Pk G A)
    {a b : Fin 4} (h : a ≠ b) : rr C a b ∈ Acirc G A :=
  third_mem_Acirc hG hA (sC_isSiteOf C h)

theorem Xc_sC (hG : IsCubicGirthFive G) (hA : IsMinimumSet G A) (x : Param G A → ℝ) (C : Pk G A)
    {a b : Fin 4} (h : a ≠ b) (U : V → ℂ) :
    Xc x U (sC C a b) = ⟪zdir x C, U (rr C a b)⟫_ℝ := by
  rw [Xc, zOf_eq_of_isSiteOf hG hA x (sC_isSiteOf C h)]
  rfl

theorem pairing_single_mem {S : Finset V} {a : V} (ha : a ∈ S) (U : V → ℂ) (z : ℂ) :
    pairing S (single a z) U = ⟪z, U a⟫_ℝ := by
  rw [single, pairing_single_left, if_pos ha]

theorem pairing_triRow (hG : IsCubicGirthFive G) (hA : IsMinimumSet G A) (x : Param G A → ℝ)
    (C : Pk G A) (k : Fin 3) (U : V → ℂ) :
    pairing (Acirc G A) (triRow x C k) U = triN (thC x C) (Ymat C (Xc x U)) k := by
  have h1 := triJ_ne_zero k
  have h2 := triL_ne_zero k
  have h3 := triJ_ne_triL k
  unfold triRow triN Ymat
  rw [pairing_add_left, pairing_add_left, pairing_smul_left, pairing_smul_left,
    pairing_smul_left, pairing_single_mem (rr_mem_Acirc hG hA C h1.symm) U,
    pairing_single_mem (rr_mem_Acirc hG hA C h3) U,
    pairing_single_mem (rr_mem_Acirc hG hA C h2) U,
    Xc_sC hG hA x C h1.symm, Xc_sC hG hA x C h3, Xc_sC hG hA x C h2]

theorem sin_thC_ne (hx : SinNe x) (C : Pk G A) (a : Fin 4) : Real.sin (thC x C a) ≠ 0 :=
  hx _ (isCorner_of_mem (cor_mem C a))

/-- **(19) ⟺ (21)**: for shapes with `sin θ_i ≠ 0`, `X^C(U) ∈ H_C` iff the normalised triangle
rows vanish at `U`. -/
theorem inH_iff_triRow (hG : IsCubicGirthFive G) (hA : IsMinimumSet G A) {x : Param G A → ℝ}
    (hx : SinNe x) (C : Pk G A) (U : V → ℂ) :
    InH G (kappa x) C.1 (Xc x U) ↔ ∀ k, pairing (Acirc G A) (triRow x C k) U = 0 := by
  rw [inH_iff_tri hG]
  refine forall_congr' fun k => ?_
  rw [pairing_triRow hG hA, triN_eq _ _ _ (sin_thC_ne hx C)]
  have hs := mul_ne_zero (mul_ne_zero (sin_thC_ne hx C 0) (sin_thC_ne hx C (triJ k)))
    (sin_thC_ne hx C (triL k))
  constructor
  · intro h
    have : triF (fun a => Real.cot (thC x C a)) (Ymat C (Xc x U)) k = 0 := h
    rw [this, mul_zero]
  · intro h
    exact (mul_eq_zero.mp h).resolve_left hs

/-- `K°` is cut out of `K(T°)` by the normalised triangle rows. -/
theorem mem_Kcirc_iff_rows (hG : IsCubicGirthFive G) (hA : IsMinimumSet G A) (W : HexWalk G A)
    {x : Param G A → ℝ} (hx : SinNe x) (U : V → ℂ) :
    U ∈ Kcirc W x ↔ U ∈ KT W x ∧ ∀ C k, pairing (Acirc G A) (triRow x C k) U = 0 := by
  rw [mem_Kcirc]
  exact and_congr Iff.rfl (forall_congr' fun C => inH_iff_triRow hG hA hx C U)

end Rows

/-! ### Lemma 5.4 -/

section Span

/-- The six-term sum of Lemma 5.4 in coordinates. -/
theorem span_fin (g : Fin 4 → Fin 4 → ℝ)
    (h : ∀ k₀ k₁ k₂ k₃ : ℝ, k₀ ≠ k₁ → k₀ ≠ k₂ → k₀ ≠ k₃ → k₁ ≠ k₂ → k₁ ≠ k₃ → k₂ ≠ k₃ →
      g 0 1 * (k₀ ^ 2 + k₀ * k₁ + k₁ ^ 2) + g 0 2 * (k₀ ^ 2 + k₀ * k₂ + k₂ ^ 2) +
        g 0 3 * (k₀ ^ 2 + k₀ * k₃ + k₃ ^ 2) + g 1 2 * (k₁ ^ 2 + k₁ * k₂ + k₂ ^ 2) +
        g 1 3 * (k₁ ^ 2 + k₁ * k₃ + k₃ ^ 2) + g 2 3 * (k₂ ^ 2 + k₂ * k₃ + k₃ ^ 2) = 0) :
    g 0 1 = 0 ∧ g 0 2 = 0 ∧ g 0 3 = 0 ∧ g 1 2 = 0 ∧ g 1 3 = 0 ∧ g 2 3 = 0 := by
  have p0 := h 0 10 20 30 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num)
  have pa := h 1 10 20 30 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num)
  have pb := h 0 11 20 30 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num)
  have pc := h 0 10 21 30 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num)
  have pd := h 0 10 20 31 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num)
  have pab := h 1 11 20 30 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num)
  have pac := h 1 10 21 30 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num)
  have pad := h 1 10 20 31 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num)
  have pbc := h 0 11 21 30 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num)
  have pbd := h 0 11 20 31 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num)
  have pcd := h 0 10 21 31 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num)
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · linear_combination pab - pa - pb + p0
  · linear_combination pac - pa - pc + p0
  · linear_combination pad - pa - pd + p0
  · linear_combination pbc - pb - pc + p0
  · linear_combination pbd - pb - pd + p0
  · linear_combination pcd - pc - pd + p0

/-- The vector `X_ij = κ_i² + κ_iκ_j + κ_j²` of the proof of Lemma 5.4, written without a choice of
the two corners of a site. -/
noncomputable def cubeX (C : Pk G A) (κ : V → ℝ) (t : V) : ℝ :=
  (∑ i ∈ C.1.filter (fun k => G.Adj k t), κ i) ^ 2 - ∏ i ∈ C.1.filter (fun k => G.Adj k t), κ i

theorem cubeX_site (hG : IsCubicGirthFive G) (C : Pk G A) (κ : V → ℝ) {i j : V} (hi : i ∈ C.1)
    (hj : j ∈ C.1) (hij : i ≠ j) :
    cubeX C κ (site G i j) = κ i ^ 2 + κ i * κ j + κ j ^ 2 := by
  unfold cubeX
  rw [filter_adj_site hG C hi hj hij, sum_pair hij, prod_pair hij]
  ring

theorem cubeX_inH (hG : IsCubicGirthFive G) (C : Pk G A) (κ : V → ℝ) :
    InH G κ C.1 (cubeX C κ) := by
  refine ⟨fun i => κ i ^ 3, fun i hi j hj hij => ?_⟩
  rw [cubeX_site hG C κ hi hj hij]
  ring

/-- **Lemma 5.4.** A linear form on the sites of a packet that vanishes on `H_C` for all families
of distinct `κ_i` is zero. -/
theorem span_H (hG : IsCubicGirthFive G) (C : Pk G A) (γ : V → ℝ)
    (h : ∀ κ : V → ℝ, (∀ i ∈ C.1, ∀ j ∈ C.1, i ≠ j → κ i ≠ κ j) → ∀ X : V → ℝ,
      InH G κ C.1 X → ∑ t ∈ siteSet G A C, γ t * X t = 0) :
    ∀ t ∈ siteSet G A C, γ t = 0 := by
  let g : Fin 4 → Fin 4 → ℝ := fun a b => γ (sC C a b)
  have hg := span_fin g (by
    intro k₀ k₁ k₂ k₃ h01 h02 h03 h12 h13 h23
    let κ' : Fin 4 → ℝ := ![k₀, k₁, k₂, k₃]
    have hinj : Function.Injective κ' := by
      intro a b hab
      fin_cases a <;> fin_cases b <;> simp [κ'] at hab ⊢ <;>
        first
        | exact absurd hab h01 | exact absurd hab h02 | exact absurd hab h03
        | exact absurd hab h12 | exact absurd hab h13 | exact absurd hab h23
        | exact absurd hab.symm h01 | exact absurd hab.symm h02 | exact absurd hab.symm h03
        | exact absurd hab.symm h12 | exact absurd hab.symm h13 | exact absurd hab.symm h23
    let κ : V → ℝ := fun v => κ' (corIdx C v)
    have hκ : ∀ i ∈ C.1, ∀ j ∈ C.1, i ≠ j → κ i ≠ κ j := by
      intro i hi j hj hij hκij
      apply hij
      rw [← cor_corIdx C hi, ← cor_corIdx C hj, hinj hκij]
    have h1 := h κ hκ (cubeX C κ) (cubeX_inH hG C κ)
    rw [sum_siteSet hG] at h1
    have hX : ∀ a b : Fin 4, a ≠ b →
        cubeX C κ (sC C a b) = κ' a ^ 2 + κ' a * κ' b + κ' b ^ 2 := by
      intro a b hab
      unfold sC
      rw [cubeX_site hG C κ (cor_mem C a) (cor_mem C b) (cor_ne C hab)]
      simp only [κ, corIdx_cor]
    have hsum : ∑ p ∈ (univ : Finset (Fin 4 × Fin 4)).filter (fun p => p.1 < p.2),
        γ (sC C p.1 p.2) * cubeX C κ (sC C p.1 p.2) =
        g 0 1 * cubeX C κ (sC C 0 1) + g 0 2 * cubeX C κ (sC C 0 2) +
          g 0 3 * cubeX C κ (sC C 0 3) + g 1 2 * cubeX C κ (sC C 1 2) +
          g 1 3 * cubeX C κ (sC C 1 3) + g 2 3 * cubeX C κ (sC C 2 3) := by
      rw [Finset.sum_filter, Fintype.sum_prod_type]
      simp only [Fin.sum_univ_four]
      simp only [g, Fin.isValue, lt_self_iff_false, if_false, Fin.reduceLT, if_true]
      ring
    rw [hsum, hX 0 1 (by decide), hX 0 2 (by decide), hX 0 3 (by decide), hX 1 2 (by decide),
      hX 1 3 (by decide), hX 2 3 (by decide)] at h1
    simpa [κ'] using h1)
  intro t ht
  obtain ⟨i, hi, j, hj, hij, hit, hjt⟩ := mem_siteSet.mp ht
  obtain ⟨a, rfl⟩ := exists_cor C hi
  obtain ⟨b, rfl⟩ := exists_cor C hj
  have hab : a ≠ b := fun h => hij (by rw [h])
  have htab : t = sC C a b := eq_site hG hij hit hjt
  have hgab : g a b = 0 := by
    obtain ⟨h01, h02, h03, h12, h13, h23⟩ := hg
    have hsymm : ∀ a b, g a b = g b a := fun a b => by simp only [g]; rw [sC_comm hG]
    fin_cases a <;> fin_cases b <;> simp at hab ⊢ <;>
      first
      | exact h01 | exact h02 | exact h03 | exact h12 | exact h13 | exact h23
      | (rw [hsymm]; exact h01) | (rw [hsymm]; exact h02) | (rw [hsymm]; exact h03)
      | (rw [hsymm]; exact h12) | (rw [hsymm]; exact h13) | (rw [hsymm]; exact h23)
  rw [htab]
  exact hgab

end Span

end TwoLevel

end FaithfulUnitDistance
