module

public import FaithfulUnitDistance.Collapsed.Defs
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.LinearAlgebra.Dual.Lemmas
public import Mathlib.LinearAlgebra.Dimension.OrzechProperty
public import Mathlib.LinearAlgebra.Complex.FiniteDimensional
public import Mathlib.LinearAlgebra.Dimension.Constructions

@[expose] public section

/-!
# Dependences (Section 3.3 of the paper)

The two bullet points after (3.6): a load vanishes on `K(T')` iff it is the load of a family of
coefficients satisfying the first condition of (3.6); the rows of `T'` are independent iff the only
dependence is zero. The second is our definition `RowsIndep`; we relate it to dimensions.

Both facts are finite-dimensional linear algebra. `K(T')` is cut out by finitely many linear forms
on `V → ℂ`: the rows `U ↦ u_t · (U_a - U_b)` and the forms `U ↦ Re U_v`, `U ↦ Im U_v` for the
sites `v` (which force the anchor velocities to vanish off `A`). The first fact is
`mem_span_of_iInf_ker_le_ker`: a form vanishing on a finite intersection of kernels is a
combination of the forms. The second is the dimension formula for the coannihilator of the span
of the forms, after choosing a base anchor `b_t ∈ N_t` and keeping the `|N_t| - 1` rows
`u_t · (U_a - U_{b_t})`, `a ≠ b_t`.
-/

namespace FaithfulUnitDistance

open SimpleGraph Finset Module
open scoped InnerProductSpace ComplexConjugate

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
  {A : Finset V}

/-- The linear form `U ↦ ⟪w, U v⟫`. -/
noncomputable def evalForm (w : ℂ) (v : V) : Module.Dual ℝ (V → ℂ) where
  toFun U := ⟪w, U v⟫_ℝ
  map_add' U U' := by simp only [Pi.add_apply, inner_add_right]
  map_smul' r U := by simp only [Pi.smul_apply, real_inner_smul_right, RingHom.id_apply,
    smul_eq_mul]

@[simp] theorem evalForm_apply (w : ℂ) (v : V) (U : V → ℂ) : evalForm w v U = ⟪w, U v⟫_ℝ := rfl

theorem inner_one_left (z : ℂ) : ⟪(1 : ℂ), z⟫_ℝ = z.re := by
  simp [Complex.inner]

theorem inner_I_left (z : ℂ) : ⟪Complex.I, z⟫_ℝ = z.im := by
  simp [Complex.inner]

theorem eq_zero_of_inner_one_I {z : ℂ} (h1 : ⟪(1 : ℂ), z⟫_ℝ = 0) (hI : ⟪Complex.I, z⟫_ℝ = 0) :
    z = 0 := by
  rw [inner_one_left] at h1
  rw [inner_I_left] at hI
  exact Complex.ext h1 hI

/-- The pairing with a load as a linear form. -/
noncomputable def pairingForm (A : Finset V) (W : V → ℂ) : Module.Dual ℝ (V → ℂ) :=
  ∑ a ∈ A, evalForm (W a) a

theorem pairingForm_apply (W U : V → ℂ) : pairingForm A W U = pairing A W U := by
  simp [pairingForm, pairing, LinearMap.sum_apply]

/-- The direction of the vanishing forms at a site. -/
noncomputable def bdir (β : Bool) : ℂ := if β then Complex.I else 1

variable (G A) in
/-- The family of forms cutting out `K(T')`. -/
noncomputable def kForms (u : V → ℂ) (T' : Finset V) :
    (V × V × V) ⊕ (V × Bool) → Module.Dual ℝ (V → ℂ)
  | .inl p => if p.1 ∈ T' ∧ p.2.1 ∈ N G A p.1 ∧ p.2.2 ∈ N G A p.1 then
      evalForm (u p.1) p.2.1 - evalForm (u p.1) p.2.2 else 0
  | .inr q => if q.1 ∉ A then evalForm (bdir q.2) q.1 else 0

theorem mem_Kspace_iff_kForms (u : V → ℂ) (T' : Finset V) (U : V → ℂ) :
    U ∈ Kspace G A u T' ↔ ∀ i, kForms G A u T' i U = 0 := by
  constructor
  · rintro ⟨h0, hK⟩ i
    rcases i with ⟨t, a, b⟩ | ⟨v, β⟩
    · simp only [kForms]
      split_ifs with h
      · simp only [LinearMap.sub_apply, evalForm_apply]
        rw [← inner_sub_right]
        exact hK t h.1 a h.2.1 b h.2.2
      · rfl
    · by_cases h : v ∈ A
      · simp [kForms, h]
      · simp [kForms, h, h0 v h]
  · intro h
    refine ⟨fun v hv => ?_, fun t ht a ha b hb => ?_⟩
    · have h1 := h (.inr (v, false))
      have h2 := h (.inr (v, true))
      simp only [kForms, if_pos hv, evalForm_apply, bdir] at h1 h2
      exact eq_zero_of_inner_one_I (by simpa using h1) (by simpa using h2)
    · have h1 := h (.inl (t, a, b))
      simp only [kForms, if_pos (⟨ht, ha, hb⟩ : t ∈ T' ∧ a ∈ N G A t ∧ b ∈ N G A t),
        LinearMap.sub_apply, evalForm_apply] at h1
      rw [inner_sub_right]
      exact h1

theorem Kspace_eq_iInf (u : V → ℂ) (T' : Finset V) :
    Kspace G A u T' = ⨅ i, LinearMap.ker (kForms G A u T' i) := by
  ext U
  rw [mem_Kspace_iff_kForms, Submodule.mem_iInf]
  simp [LinearMap.mem_ker]

theorem single_apply_of_ne {a v : V} (z : ℂ) (h : v ≠ a) : single a z v = 0 := by
  simp [single, Pi.single_apply, h]

theorem single_apply_self (a : V) (z : ℂ) : single a z a = z := by
  simp [single]

theorem kForms_inr_single (u : V → ℂ) (T' : Finset V) {a : V} (ha : a ∈ A) (z : ℂ)
    (q : V × Bool) : kForms G A u T' (.inr q) (single a z) = 0 := by
  by_cases h : q.1 ∈ A
  · simp [kForms, h]
  · have : q.1 ≠ a := fun h' => h (h' ▸ ha)
    simp [kForms, h, single_apply_of_ne z this]

/-- Sum manipulation: the combination of the pair rows, evaluated at `single a z`. -/
theorem sum_kForms_inl_single (u : V → ℂ) (T' : Finset V) (lam : (V × V × V) → ℝ) (a : V)
    (z : ℂ) :
    ∑ p : V × V × V, lam p * kForms G A u T' (.inl p) (single a z) =
      ∑ t, (∑ b, ((if t ∈ T' ∧ a ∈ N G A t ∧ b ∈ N G A t then lam (t, a, b) else 0) -
        (if t ∈ T' ∧ b ∈ N G A t ∧ a ∈ N G A t then lam (t, b, a) else 0))) * ⟪u t, z⟫_ℝ := by
  have key : ∀ p : V × V × V, lam p * kForms G A u T' (.inl p) (single a z) =
      ((if p.1 ∈ T' ∧ p.2.1 ∈ N G A p.1 ∧ p.2.2 ∈ N G A p.1 then lam p else 0) *
        (if p.2.1 = a then 1 else 0) -
       (if p.1 ∈ T' ∧ p.2.1 ∈ N G A p.1 ∧ p.2.2 ∈ N G A p.1 then lam p else 0) *
        (if p.2.2 = a then 1 else 0)) * ⟪u p.1, z⟫_ℝ := by
    rintro ⟨t, b, b'⟩
    simp only [kForms]
    split_ifs <;> simp_all [single, Pi.single_apply] <;> ring
  rw [Finset.sum_congr rfl (fun p _ => key p), Fintype.sum_prod_type]
  refine Finset.sum_congr rfl (fun t _ => ?_)
  rw [Fintype.sum_prod_type]
  dsimp only
  simp only [← Finset.sum_mul]
  congr 1
  simp only [Finset.sum_sub_distrib]
  congr 1
  · rw [Finset.sum_comm]
    refine Finset.sum_congr rfl (fun b _ => ?_)
    rw [Finset.sum_eq_single a]
    · simp
    · intro b' _ hb'; simp [hb']
    · simp
  · refine Finset.sum_congr rfl (fun b _ => ?_)
    rw [Finset.sum_eq_single a]
    · simp
    · intro b' _ hb'; simp [hb']
    · simp

/-- A load vanishes on `K(T')` iff it is a combination of rows. -/
theorem vanishesOn_Kspace_iff (u : V → ℂ) (T' : Finset V) (hT' : ∀ t ∈ T', t ∉ A) (W : V → ℂ) :
    VanishesOn A W (Kspace G A u T') ↔
      ∃ c : V → V → ℝ, (∀ t ∈ T', ∑ a ∈ N G A t, c t a = 0) ∧
        ∀ a ∈ A, ∑ t ∈ T'.filter (fun t => a ∈ N G A t), c t a • u t = W a := by
  constructor
  · intro hW
    have hle : ⨅ i, LinearMap.ker (kForms G A u T' i) ≤ LinearMap.ker (pairingForm A W) := by
      intro U hU
      rw [← Kspace_eq_iInf] at hU
      rw [LinearMap.mem_ker, pairingForm_apply]
      exact hW U hU
    obtain ⟨lam, hlam⟩ := (Submodule.mem_span_range_iff_exists_fun ℝ).1
      (mem_span_of_iInf_ker_le_ker hle)
    let m : V → V → V → ℝ := fun t a b =>
      if t ∈ T' ∧ a ∈ N G A t ∧ b ∈ N G A t then lam (.inl (t, a, b)) else 0
    refine ⟨fun t a => ∑ b, (m t a b - m t b a), fun t ht => ?_, fun a ha => ?_⟩
    · -- row sums vanish
      have hsupp : ∀ a, a ∉ N G A t → ∑ b, (m t a b - m t b a) = 0 := by
        intro a ha
        refine Finset.sum_eq_zero (fun b _ => ?_)
        simp [m, ha]
      rw [Finset.sum_subset (Finset.subset_univ _) (fun a _ ha => hsupp a ha)]
      simp only [Finset.sum_sub_distrib]
      rw [Finset.sum_comm (f := fun a b => m t b a), sub_self]
    · -- the load
      apply ext_inner_right ℝ
      intro z
      have hev := congrArg (fun f : Module.Dual ℝ (V → ℂ) => f (single a z)) hlam
      simp only [LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul,
        pairingForm_apply] at hev
      rw [Fintype.sum_sum_type] at hev
      simp only [kForms_inr_single u T' ha z, mul_zero, Finset.sum_const_zero, add_zero] at hev
      rw [sum_kForms_inl_single] at hev
      have hpair : pairing A W (single a z) = ⟪W a, z⟫_ℝ := by
        rw [pairing, Finset.sum_eq_single a]
        · rw [single_apply_self]
        · intro b _ hb; rw [single_apply_of_ne z hb, inner_zero_right]
        · intro h; exact absurd ha h
      rw [hpair] at hev
      rw [← hev, sum_inner]
      rw [Finset.sum_subset (Finset.subset_univ _) (fun t _ ht => ?_)]
      · refine Finset.sum_congr rfl (fun t _ => ?_)
        rw [real_inner_smul_left] <;> simp only [m]
      · have hn : ¬ (t ∈ T' ∧ a ∈ N G A t) := fun h => ht (Finset.mem_filter.2 ⟨h.1, h.2⟩)
        have hz : ∑ b, (m t a b - m t b a) = 0 := by
          refine Finset.sum_eq_zero (fun b _ => ?_)
          simp only [m]
          rw [if_neg (fun h => hn ⟨h.1, h.2.1⟩), if_neg (fun h => hn ⟨h.1, h.2.2⟩), sub_zero]
        dsimp only
        rw [hz, zero_smul, inner_zero_left]
  · rintro ⟨c, hc, hW⟩ U hU
    rw [pairing]
    have h1 : ∀ a ∈ A, ⟪W a, U a⟫_ℝ =
        ∑ t ∈ T'.filter (fun t => a ∈ N G A t), c t a * ⟪u t, U a⟫_ℝ := by
      intro a ha
      rw [← hW a ha, sum_inner]
      exact Finset.sum_congr rfl (fun t _ => real_inner_smul_left _ _ _)
    rw [Finset.sum_congr rfl h1]
    rw [Finset.sum_comm' (t := fun a => T'.filter (fun t => a ∈ N G A t)) (s := A)
      (t' := T') (s' := fun t => N G A t)]
    · refine Finset.sum_eq_zero (fun t ht => ?_)
      rcases (N G A t).eq_empty_or_nonempty with he | ⟨b, hb⟩
      · rw [he, Finset.sum_empty]
      · have : ∀ a ∈ N G A t, c t a * ⟪u t, U a⟫_ℝ = c t a * ⟪u t, U b⟫_ℝ := by
          intro a ha
          have := hU.2 t ht a ha b hb
          rw [inner_sub_right, sub_eq_zero] at this
          rw [this]
        rw [Finset.sum_congr rfl this, ← Finset.sum_mul, hc t ht, zero_mul]
    · intro a t
      simp only [Finset.mem_filter]
      constructor
      · rintro ⟨ha, ht, hat⟩
        exact ⟨hat, ht⟩
      · rintro ⟨hat, ht⟩
        exact ⟨(Finset.mem_filter.1 hat).2, ht, hat⟩

theorem RowsIndep.mono {u : V → ℂ} {T' T'' : Finset V} (h : RowsIndep G A u T')
    (hsub : T'' ⊆ T') : RowsIndep G A u T'' := by
  intro c hc t ht a ha
  classical
  let c' : V → V → ℝ := fun t a => if t ∈ T'' then c t a else 0
  have hc' : IsDep G A u T' c' := by
    refine ⟨fun t ht' => ?_, fun a ha => ?_⟩
    · by_cases htt : t ∈ T''
      · simp only [c', if_pos htt]; exact hc.1 t htt
      · simp [c', htt]
    · rw [← hc.2 a ha]
      rw [Finset.sum_filter, Finset.sum_filter]
      rw [← Finset.sum_subset hsub]
      · refine Finset.sum_congr rfl (fun t ht => ?_)
        simp [c', ht]
      · intro t _ ht
        simp [c', ht]
  have := h c' hc' t (hsub ht) a ha
  simpa [c', ht] using this

/-! ## Dimension count -/

/-- A chosen base anchor of `N_t`. -/
noncomputable def baseAnchor (G : SimpleGraph V) [DecidableRel G.Adj] (A : Finset V) (t : V) : V :=
  if h : (N G A t).Nonempty then h.choose else t

theorem baseAnchor_mem {t : V} (h : (N G A t).Nonempty) : baseAnchor G A t ∈ N G A t := by
  rw [baseAnchor, dif_pos h]; exact h.choose_spec

variable (G A) in
/-- The terminal rows: index set. -/
noncomputable def rowIdx (T' : Finset V) : Finset (Σ _ : V, V) :=
  T'.sigma (fun t => (N G A t).erase (baseAnchor G A t))

variable (G A) in
/-- The forms: terminal rows and the vanishing forms at the sites. -/
noncomputable def rowForms (u : V → ℂ) (T' : Finset V) :
    (rowIdx G A T') ⊕ ({v : V // v ∉ A} × Bool) → Module.Dual ℝ (V → ℂ)
  | .inl p => evalForm (u p.1.1) p.1.2 - evalForm (u p.1.1) (baseAnchor G A p.1.1)
  | .inr q => evalForm (bdir q.2) q.1.1

theorem mem_rowIdx {T' : Finset V} {t a : V} :
    (⟨t, a⟩ : Σ _ : V, V) ∈ rowIdx G A T' ↔ t ∈ T' ∧ a ≠ baseAnchor G A t ∧ a ∈ N G A t := by
  simp [rowIdx, Finset.mem_sigma, Finset.mem_erase]

theorem mem_Kspace_iff_rowForms (u : V → ℂ) (T' : Finset V)
    (hN : ∀ t ∈ T', (N G A t).Nonempty) (U : V → ℂ) :
    U ∈ Kspace G A u T' ↔ ∀ i, rowForms G A u T' i U = 0 := by
  constructor
  · rintro ⟨h0, hK⟩ i
    rcases i with ⟨⟨t, a⟩, hp⟩ | ⟨⟨v, hv⟩, β⟩
    · rw [mem_rowIdx] at hp
      simp only [rowForms, LinearMap.sub_apply, evalForm_apply]
      rw [← inner_sub_right]
      exact hK t hp.1 a hp.2.2 _ (baseAnchor_mem (hN t hp.1))
    · simp [rowForms, h0 v hv]
  · intro h
    refine ⟨fun v hv => ?_, fun t ht a ha b hb => ?_⟩
    · have h1 := h (.inr (⟨v, hv⟩, false))
      have h2 := h (.inr (⟨v, hv⟩, true))
      simp only [rowForms, evalForm_apply, bdir] at h1 h2
      exact eq_zero_of_inner_one_I (by simpa using h1) (by simpa using h2)
    · have hrow : ∀ a ∈ N G A t, ⟪u t, U a - U (baseAnchor G A t)⟫_ℝ = 0 := by
        intro a ha
        by_cases hab : a = baseAnchor G A t
        · rw [hab, sub_self, inner_zero_right]
        · have := h (.inl ⟨⟨t, a⟩, mem_rowIdx.2 ⟨ht, hab, ha⟩⟩)
          simp only [rowForms, LinearMap.sub_apply, evalForm_apply] at this
          rw [inner_sub_right]; exact this
      have e : U a - U b = (U a - U (baseAnchor G A t)) - (U b - U (baseAnchor G A t)) := by ring
      rw [e, inner_sub_right, hrow a ha, hrow b hb, sub_zero]

theorem Kspace_eq_dualCoannihilator (u : V → ℂ) (T' : Finset V)
    (hN : ∀ t ∈ T', (N G A t).Nonempty) :
    Kspace G A u T' =
      (Submodule.span ℝ (Set.range (rowForms G A u T'))).dualCoannihilator := by
  ext U
  rw [mem_Kspace_iff_rowForms u T' hN, Submodule.mem_dualCoannihilator]
  constructor
  · intro h φ hφ
    obtain ⟨g, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun ℝ).1 hφ
    simp [LinearMap.sum_apply, h]
  · intro h i
    exact h _ (Submodule.subset_span ⟨i, rfl⟩)

theorem card_rowForms_idx (T' : Finset V) (hN : ∀ t ∈ T', (N G A t).Nonempty) :
    Fintype.card ((rowIdx G A T') ⊕ ({v : V // v ∉ A} × Bool)) =
      numRows G A T' + 2 * (Fintype.card V - A.card) := by
  rw [Fintype.card_sum, Fintype.card_prod, Fintype.card_bool, Fintype.card_coe,
    Fintype.card_subtype_compl, Fintype.card_coe, rowIdx, Finset.card_sigma, numRows]
  congr 1
  · exact Finset.sum_congr rfl (fun t ht => Finset.card_erase_of_mem (baseAnchor_mem (hN t ht)))
  · ring

theorem rowsIndep_iff_linearIndependent (u : V → ℂ) (T' : Finset V)
    (hN : ∀ t ∈ T', (N G A t).Nonempty) :
    RowsIndep G A u T' ↔ LinearIndependent ℝ (rowForms G A u T') := by
  rw [Fintype.linearIndependent_iff]
  constructor
  · intro hR g hg
    -- evaluation of the relation
    have hev : ∀ U : V → ℂ, ∑ i, g i * rowForms G A u T' i U = 0 := by
      intro U
      have := congrArg (fun f : Module.Dual ℝ (V → ℂ) => f U) hg
      simpa [LinearMap.sum_apply] using this
    -- the coefficients of the vanishing forms vanish
    have hsite : ∀ (v : {v : V // v ∉ A}) (β : Bool), g (.inr (v, β)) = 0 := by
      have hv : ∀ (v : {v : V // v ∉ A}) (z : ℂ),
          g (.inr (v, false)) * z.re + g (.inr (v, true)) * z.im = 0 := by
        intro v z
        have := hev (single v.1 z)
        rw [Fintype.sum_sum_type] at this
        have h1 : ∀ p : rowIdx G A T', rowForms G A u T' (.inl p) (single v.1 z) = 0 := by
          rintro ⟨⟨t, a⟩, hp⟩
          rw [mem_rowIdx] at hp
          have ha : a ∈ A := (Finset.mem_filter.1 hp.2.2).2
          have hb : baseAnchor G A t ∈ A :=
            (Finset.mem_filter.1 (baseAnchor_mem ⟨a, hp.2.2⟩)).2
          have hva : a ≠ v.1 := fun h => v.2 (h ▸ ha)
          have hvb : baseAnchor G A t ≠ v.1 := fun h => v.2 (h ▸ hb)
          simp [rowForms, single_apply_of_ne z hva, single_apply_of_ne z hvb]
        simp only [h1, mul_zero, Finset.sum_const_zero, zero_add] at this
        rw [Fintype.sum_prod_type] at this
        simp only [Fintype.sum_bool] at this
        rw [Finset.sum_eq_single v] at this
        · simp only [rowForms, evalForm_apply, bdir, single_apply_self, if_true,
            Bool.false_eq_true, if_false, inner_one_left, inner_I_left] at this
          linarith
        · intro w _ hw
          have hw' : w.1 ≠ v.1 := fun h => hw (Subtype.ext h)
          simp [rowForms, single_apply_of_ne z hw']
        · simp
      intro v β
      cases β
      · simpa using hv v 1
      · simpa using hv v Complex.I
    -- the dependence
    classical
    let gx : V → V → ℝ := fun t a =>
      if h : (⟨t, a⟩ : Σ _ : V, V) ∈ rowIdx G A T' then g (.inl ⟨⟨t, a⟩, h⟩) else 0
    let c : V → V → ℝ := fun t a =>
      if a = baseAnchor G A t then -∑ a' ∈ N G A t, gx t a' else gx t a
    have hgx_base : ∀ t, gx t (baseAnchor G A t) = 0 := by
      intro t; simp [gx, mem_rowIdx]
    have hdep : IsDep G A u T' c := by
      refine ⟨fun t ht => ?_, fun a ha => ?_⟩
      · have hb := baseAnchor_mem (hN t ht)
        rw [← Finset.add_sum_erase _ _ hb]
        simp only [c, if_pos rfl]
        rw [Finset.sum_congr rfl (fun a ha' => if_neg (Finset.ne_of_mem_erase ha'))]
        rw [← Finset.add_sum_erase _ _ hb, hgx_base, zero_add, neg_add_cancel]
      · apply ext_inner_right ℝ
        intro z
        have := hev (single a z)
        rw [Fintype.sum_sum_type] at this
        have h2 : ∀ q : {v : V // v ∉ A} × Bool, g (.inr q) * rowForms G A u T' (.inr q)
            (single a z) = 0 := by
          rintro ⟨v, β⟩; rw [hsite v β, zero_mul]
        simp only [h2, Finset.sum_const_zero, add_zero] at this
        rw [inner_zero_left, ← this, sum_inner]
        -- rewrite the sum over the row index set
        have h3 : ∀ p : rowIdx G A T', g (.inl p) * rowForms G A u T' (.inl p) (single a z) =
            gx p.1.1 p.1.2 * ((if p.1.2 = a then 1 else 0) -
              (if baseAnchor G A p.1.1 = a then 1 else 0)) * ⟪u p.1.1, z⟫_ℝ := by
          rintro ⟨⟨t, b⟩, hp⟩
          simp only [gx, dif_pos hp, rowForms, LinearMap.sub_apply, evalForm_apply]
          by_cases h1 : b = a <;> by_cases h2 : baseAnchor G A t = a <;>
            simp [h1, h2, single, Pi.single_apply] <;> ring
        rw [Finset.sum_congr rfl (fun p _ => h3 p)]
        rw [Finset.sum_coe_sort (rowIdx G A T') (fun p => gx p.1 p.2 * ((if p.2 = a then 1 else 0)
            - (if baseAnchor G A p.1 = a then 1 else 0)) * ⟪u p.1, z⟫_ℝ)]
        rw [rowIdx, Finset.sum_sigma, Finset.sum_filter]
        refine Finset.sum_congr rfl (fun t ht => ?_)
        have hb := baseAnchor_mem (hN t ht)
        dsimp only
        rw [← Finset.sum_mul]
        by_cases hat : a ∈ N G A t
        · rw [if_pos hat, real_inner_smul_left]
          congr 1
          simp only [mul_sub, mul_ite, mul_one, mul_zero, Finset.sum_sub_distrib]
          rw [Finset.sum_ite_eq' ((N G A t).erase (baseAnchor G A t)) a]
          by_cases hab : a = baseAnchor G A t
          · simp only [c, if_pos hab, if_pos hab.symm]
            rw [if_neg (show a ∉ (N G A t).erase (baseAnchor G A t) by simp [hab])]
            rw [← Finset.add_sum_erase _ _ hb, hgx_base, zero_add]
            ring
          · simp only [c, if_neg hab, if_neg (Ne.symm hab)]
            simp [Finset.mem_erase, hab, hat]
        · rw [if_neg hat]
          have : ∀ x ∈ (N G A t).erase (baseAnchor G A t),
              gx t x * ((if x = a then (1:ℝ) else 0) - (if baseAnchor G A t = a then 1 else 0))
                = 0 := by
            intro x hx
            have hxa : x ≠ a := fun h => hat (h ▸ (Finset.mem_of_mem_erase hx))
            have hba : baseAnchor G A t ≠ a := fun h => hat (h ▸ hb)
            simp [hxa, hba]
          rw [Finset.sum_eq_zero this, zero_mul]
    intro i
    rcases i with ⟨⟨t, a⟩, hp⟩ | ⟨v, β⟩
    · have hp' := mem_rowIdx.1 hp
      have := hR c hdep t hp'.1 a hp'.2.2
      simp only [c, if_neg hp'.2.1, gx, dif_pos hp] at this
      exact this
    · exact hsite v β
  · intro hL c hc t ht a ha
    classical
    -- the coefficients on the rows
    let g : (rowIdx G A T') ⊕ ({v : V // v ∉ A} × Bool) → ℝ
      | .inl p => c p.1.1 p.1.2
      | .inr _ => 0
    have hzero : ∑ i, g i • rowForms G A u T' i = 0 := by
      refine LinearMap.ext (fun U => ?_)
      simp only [LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul,
        LinearMap.zero_apply]
      rw [Fintype.sum_sum_type]
      simp only [g, rowForms, zero_mul, Finset.sum_const_zero, add_zero]
      rw [Finset.sum_coe_sort (rowIdx G A T') (fun p => c p.1 p.2 *
        (evalForm (u p.1) p.2 - evalForm (u p.1) (baseAnchor G A p.1)) U)]
      rw [rowIdx, Finset.sum_sigma]
      simp only [LinearMap.sub_apply, evalForm_apply]
      have : ∀ t ∈ T', ∑ a ∈ (N G A t).erase (baseAnchor G A t),
          c t a * (⟪u t, U a⟫_ℝ - ⟪u t, U (baseAnchor G A t)⟫_ℝ) =
          ∑ a ∈ N G A t, c t a * ⟪u t, U a⟫_ℝ := by
        intro t ht
        have hb := baseAnchor_mem (hN t ht)
        simp only [mul_sub, Finset.sum_sub_distrib]
        rw [← Finset.sum_mul]
        have hs := hc.1 t ht
        rw [← Finset.add_sum_erase _ _ hb] at hs
        rw [← Finset.add_sum_erase (N G A t) (fun a => c t a * ⟪u t, U a⟫_ℝ) hb]
        have : ∑ x ∈ (N G A t).erase (baseAnchor G A t), c t x = -c t (baseAnchor G A t) := by
          linarith
        rw [this]; ring
      rw [Finset.sum_congr rfl this]
      -- swap the sums and use the second condition of (3.6)
      have hswap : ∑ t ∈ T', ∑ a ∈ N G A t, c t a * ⟪u t, U a⟫_ℝ =
          ∑ a ∈ A, ∑ t ∈ T'.filter (fun t => a ∈ N G A t), c t a * ⟪u t, U a⟫_ℝ := by
        apply Finset.sum_comm'
        intro t a
        simp only [Finset.mem_filter]
        constructor
        · rintro ⟨ht, ha⟩; exact ⟨⟨ht, ha⟩, (Finset.mem_filter.1 ha).2⟩
        · rintro ⟨⟨ht, ha⟩, _⟩; exact ⟨ht, ha⟩
      rw [hswap]
      refine Finset.sum_eq_zero (fun a ha => ?_)
      have := hc.2 a ha
      have h' : ∑ t ∈ T'.filter (fun t => a ∈ N G A t), c t a * ⟪u t, U a⟫_ℝ =
          ⟪∑ t ∈ T'.filter (fun t => a ∈ N G A t), c t a • u t, U a⟫_ℝ := by
        rw [sum_inner]
        exact Finset.sum_congr rfl (fun t _ => (real_inner_smul_left _ _ _).symm)
      rw [h', this, inner_zero_left]
    by_cases hab : a = baseAnchor G A t
    · -- the base coefficient is minus the sum of the others
      have hb := baseAnchor_mem (hN t ht)
      have hs := hc.1 t ht
      rw [← Finset.add_sum_erase _ _ hb] at hs
      have : ∀ x ∈ (N G A t).erase (baseAnchor G A t), c t x = 0 := by
        intro x hx
        have := hL g hzero (.inl ⟨⟨t, x⟩, mem_rowIdx.2 ⟨ht, Finset.ne_of_mem_erase hx,
          Finset.mem_of_mem_erase hx⟩⟩)
        simpa [g] using this
      rw [Finset.sum_eq_zero this, add_zero] at hs
      rw [hab]; exact hs
    · have := hL g hzero (.inl ⟨⟨t, a⟩, mem_rowIdx.2 ⟨ht, hab, ha⟩⟩)
      simpa [g] using this

/-- Independence of the rows in terms of the dimension of `K(T')`. -/
theorem rowsIndep_iff_finrank (u : V → ℂ) (T' : Finset V) (hT' : ∀ t ∈ T', t ∉ A)
    (hN : ∀ t ∈ T', (N G A t).Nonempty) :
    RowsIndep G A u T' ↔
      Module.finrank ℝ (Kspace G A u T') + numRows G A T' = 2 * A.card := by
  rw [rowsIndep_iff_linearIndependent u T' hN, linearIndependent_iff_card_eq_finrank_span,
    card_rowForms_idx T' hN, Set.finrank]
  have hdim := Subspace.finrank_add_finrank_dualCoannihilator_eq
    (Submodule.span ℝ (Set.range (rowForms G A u T')))
  rw [← Kspace_eq_dualCoannihilator u T' hN, Module.finrank_pi_fintype] at hdim
  simp only [Complex.finrank_real_complex, Finset.sum_const, Finset.card_univ, smul_eq_mul]
    at hdim
  have hA : A.card ≤ Fintype.card V := Finset.card_le_univ A
  omega

end FaithfulUnitDistance
