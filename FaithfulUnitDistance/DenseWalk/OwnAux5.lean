module

public import FaithfulUnitDistance.DenseWalk.OwnAux4

@[expose] public section

/-!
# Proposition 7.6, case (I)

`caseI`: in case (I) of Lemma 7.5 the form `Φ_ij` is not identically zero on the flexes. The
equal motions `eqMotion` of the two anchors of `C` give the trace (ds:trace); for
`Ω_C = {0, 2, 3, 5}` outside the special types, the motions `twoMotion` of rows two and three of the
table in the proof (`caseI_rows`).
-/

namespace FaithfulUnitDistance

namespace DenseSetting

open SimpleGraph Finset Complex Filter Topology
open scoped InnerProductSpace ComplexConjugate

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
  {ι : Type*} [Fintype ι] (S : DenseSetting G ι)

/-- Both anchors of `C` move with the velocity `v₀`. -/
noncomputable def eqMotion (C : Finset V) (v₀ : ℂ) : V → ℂ := fun v => if v ∈ C then v₀ else 0

/-- The anchor `y` moves with `V₁`, the anchor `y'` with `V₂`. -/
noncomputable def twoMotion (y y' : V) (V₁ V₂ : ℂ) : V → ℂ :=
  fun v => if v = y then V₁ else if v = y' then V₂ else 0

theorem zeroSets_four : ∀ D ∈ zeroSets, D.card = 4 →
    D = {0, 1, 3, 4} ∨ D = {1, 2, 4, 5} ∨ D = {0, 2, 3, 5} := by decide

theorem s7_τ_cases (i j : ℕ) : S.τ i j = 1 ∨ S.τ i j = -1 := by
  unfold τ; split_ifs <;> simp

theorem neg_τσ_cases (i j p : ℕ) : -(S.τ i j * S.σ p) = 1 ∨ -(S.τ i j * S.σ p) = -1 := by
  rcases S.s7_τ_cases i j with h | h <;> rcases S.σ_cases p with h' | h' <;> rw [h, h'] <;> norm_num

theorem neg_τσ_ne_zero (i j p : ℕ) : -(S.τ i j * S.σ p) ≠ 0 := by
  rcases S.neg_τσ_cases i j p with h | h <;> rw [h] <;> norm_num

theorem mk_zero_zero : (⟨0, 0⟩ : ℂ) = 0 := Complex.ext rfl rfl

theorem mem_AP_of_mem_pair {C : Finset V} (hC : C = {S.a, S.a'} ∨ C = {S.b, S.b'}) {v : V}
    (hv : v ∈ C) : v ∈ S.AP := by
  rcases hC with rfl | rfl <;> simp only [Finset.mem_insert, Finset.mem_singleton] at hv <;>
    rcases hv with rfl | rfl <;> simp [AP]

theorem not_mem_A_of_B (hd : Disjoint ({S.a, S.a'} : Finset V) {S.b, S.b'}) {v : V}
    (hv : v ∈ ({S.b, S.b'} : Finset V)) : v ∉ ({S.a, S.a'} : Finset V) :=
  fun h => Finset.disjoint_left.1 hd h hv

/-- The load of a degenerate pair at `a` and at `b`. -/
theorem load_at_a (hd : Disjoint ({S.a, S.a'} : Finset V) {S.b, S.b'}) (α β : ℝ) :
    (α • S.row0 + β • S.rowm) S.a = α • S.u0 0 := by
  have h1 : S.a ≠ S.a' := S.a_ne
  have h2 : S.a ≠ S.b := fun h => Finset.disjoint_left.1 hd S.a_mem_A (h ▸ S.b_mem_B)
  have h3 : S.a ≠ S.b' := fun h => Finset.disjoint_left.1 hd S.a_mem_A (h ▸ (by simp))
  simp [row0, rowm, termRow, single, h1, h2, h3]

theorem load_at_b (hd : Disjoint ({S.a, S.a'} : Finset V) {S.b, S.b'}) (α β : ℝ) :
    (α • S.row0 + β • S.rowm) S.b = β • S.u0 S.m := by
  have h1 : S.b ≠ S.b' := S.b_ne
  have h2 : S.b ≠ S.a := fun h => Finset.disjoint_left.1 hd S.a_mem_A (h ▸ S.b_mem_B)
  have h3 : S.b ≠ S.a' := fun h => Finset.disjoint_left.1 hd
    (show S.a' ∈ ({S.a, S.a'} : Finset V) by simp) (by rw [← h]; exact S.b_mem_B)
  simp [row0, rowm, termRow, single, h1, h2, h3]

theorem exists_ne_zero_of_add {x : ι → ℝ} {i j : ℕ} {α β : ℝ} {q₁ q₂ : V → ℂ}
    (h1 : q₁ ∈ flexSpace G (S.p0 x)) (h2 : q₂ ∈ flexSpace G (S.p0 x))
    (h : S.Phi i j α β x q₁ + S.Phi i j α β x q₂ ≠ 0) :
    ∃ q ∈ flexSpace G (S.p0 x), S.Phi i j α β x q ≠ 0 := by
  by_contra hno
  have e1 : S.Phi i j α β x q₁ = 0 := by by_contra h'; exact hno ⟨q₁, h1, h'⟩
  have e2 : S.Phi i j α β x q₂ = 0 := by by_contra h'; exact hno ⟨q₂, h2, h'⟩
  exact h (by rw [e1, e2, add_zero])

/-! ### Rows two and three -/

/-- The motions of rows two and three: two velocities of the anchors `y, y'` of `C` whose
difference is normal to `u_t`. -/
theorem caseI_two (hd : Disjoint ({S.a, S.a'} : Finset V) {S.b, S.b'}) {x : ι → ℝ}
    (hx : S.ExtendsAt x) (hx' : S.LoadExtAt x) {i j p : ℕ} {α β : ℝ} {out : Finset ℕ}
    (hpart : S.partSet i j = Icc p (p + 5) ∪ out) (hdisj : Disjoint (Icc p (p + 5)) out)
    (hpi : i ≤ p) (hpj : p + 5 ≤ j) (hjm : j ≤ S.m)
    (hσ : ∀ k, i ≤ k → k < j → p ≤ k + 1 → k ≤ p + 5 → S.σ k = S.σ p)
    {C : Finset V} (hC : C = {S.a, S.a'} ∨ C = {S.b, S.b'})
    (hsat : ∀ y ∈ C, S.IsSaturated y ∧ ((Icc p (p + 5)).filter (S.Occupies y)).card = 2)
    (hterm : S.termPos C ∉ Icc p (p + 5)) (htermP : S.termPos C ∉ S.partSet i j)
    (hends : ∀ l ∈ Icc p (p + 5), (l = i ∨ l = j) →
      S.c i j l = -(S.τ i j * S.σ p) ∨ S.anc l ∉ C)
    (hA : S.κ i j = 0 ∨ S.anc i ∉ C ∨ S.anc j ∉ C)
    (hα : C = {S.a, S.a'} → α = 0) (hβ : C = {S.b, S.b'} → β = 0)
    {y y' : V} (hyC : ({y, y'} : Finset V) = C) (hyy' : y ≠ y')
    (hpos : ∀ k < 6, (S.anc (p + k) = y ↔ k = 0 ∨ k = 3) ∧ (S.anc (p + k) = y' ↔ k = 2 ∨ k = 5))
    {V₁ V₂ : ℂ} {lam : ℝ} (hrow : V₁ - V₂ = (lam : ℂ) * (Complex.I * S.u0 (S.termPos C)))
    {u₁ v₁ u₂ v₂ : ℝ} (hV₁ : V₁ = S.u0 p * ⟨u₁, v₁⟩) (hV₂ : V₂ = S.u0 p * ⟨u₂, v₂⟩) :
    ∃ q ∈ flexSpace G (S.p0 x), S.Phi i j α β x q =
      -(S.τ i j * S.σ p) * Gform (Xw (two03 u₁ u₂) (two03 v₁ v₂) (s7_stepRot (S.σ p)).im)
        (Tw (two03 u₁ u₂) (two03 v₁ v₂) (s7_stepRot (S.σ p)).im) (s7_stepRot (S.σ p)).im
        (S.Y x q p) := by
  have hp : p + 5 ≤ S.m := by omega
  have hunif : ∀ k, p ≤ k → k < p + 5 → S.σ k = S.σ p := fun k h1 h2 =>
    hσ k (by omega) (by omega) (by omega) (by omega)
  have hyC' : y ∈ C := by rw [← hyC]; simp
  have hy'C : y' ∈ C := by rw [← hyC]; simp
  set U := twoMotion y y' V₁ V₂ with hU
  have hsupp : ∀ v, v ∉ C → U v = 0 := fun v hv => by
    have h1 : v ≠ y := fun h => hv (h ▸ hyC')
    have h2 : v ≠ y' := fun h => hv (h ▸ hy'C)
    simp [hU, twoMotion, h1, h2]
  have hUsat : ∀ v, U v ≠ 0 → v ∈ S.AP ∧ S.IsSaturated v := fun v hv => by
    have hvC : v ∈ C := by by_contra h; exact hv (hsupp v h)
    exact ⟨S.mem_AP_of_mem_pair hC hvC, (hsat v hvC).1⟩
  -- the rows vanish
  have hrowC : ∀ e e' : V, ({e, e'} : Finset V) = C → e ≠ e' →
      ⟪S.u0 (S.termPos C), U e - U e'⟫_ℝ = 0 := by
    intro e e' he hne
    have hmem : e ∈ ({y, y'} : Finset V) ∧ e' ∈ ({y, y'} : Finset V) := by
      rw [hyC, ← he]; simp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
    have hdiff : U y - U y' = V₁ - V₂ := by simp [hU, twoMotion, hyy'.symm]
    have hinner : ⟪S.u0 (S.termPos C), V₁ - V₂⟫_ℝ = 0 := by
      rw [hrow, ← Complex.real_smul, real_inner_smul_right, s7_inner_I_mul_self, mul_zero]
    obtain ⟨h1 | h1, h2 | h2⟩ := hmem
    · exact absurd (h1.trans h2.symm) hne
    · rw [h1, h2, hdiff]; exact hinner
    · rw [h1, h2, ← neg_sub, hdiff, inner_neg_right, hinner, neg_zero]
    · exact absurd (h1.trans h2.symm) hne
  have hUother : ∀ v, v ∉ C → U v = 0 := hsupp
  have h0 : ⟪S.u0 0, U S.a - U S.a'⟫_ℝ = 0 := by
    rcases hC with hC | hC
    · have := hrowC S.a S.a' hC.symm S.a_ne
      rwa [hC, S.termPos_A] at this
    · rw [hUother S.a (by intro hm; exact Finset.disjoint_left.1 hd S.a_mem_A (hC ▸ hm)),
        hUother S.a' (by intro hm; exact Finset.disjoint_left.1 hd (by simp) (hC ▸ hm)),
        sub_self, inner_zero_right]
  have hm : ⟪S.u0 S.m, U S.b - U S.b'⟫_ℝ = 0 := by
    rcases hC with hC | hC
    · rw [hUother S.b (by intro hm; exact Finset.disjoint_left.1 hd (hC ▸ hm) S.b_mem_B),
        hUother S.b' (by intro hm; exact Finset.disjoint_left.1 hd (hC ▸ hm) (by simp)),
        sub_self, inner_zero_right]
    · have := hrowC S.b S.b' hC.symm S.b_ne
      rwa [hC, S.termPos_B hd] at this
  obtain ⟨q, hq, hqU, -⟩ := S.exists_flex hx hx' hUsat h0 hm 0
  refine ⟨q, hq, ?_⟩
  have hloc : ∀ k < 6, U (S.anc (p + k)) = S.u0 p * ⟨two03 u₁ u₂ k, two03 v₁ v₂ k⟩ := by
    intro k hk
    obtain ⟨hk1, hk2⟩ := hpos k hk
    by_cases e1 : k = 0 ∨ k = 3
    · have : S.anc (p + k) = y := hk1.2 e1
      simp only [hU, twoMotion, this, ↓reduceIte, two03, e1, hV₁]
    · by_cases e2 : k = 2 ∨ k = 5
      · have : S.anc (p + k) = y' := hk2.2 e2
        simp only [hU, twoMotion, this, hyy'.symm, ↓reduceIte, two03, e1, e2, hV₂]
      · have n1 : S.anc (p + k) ≠ y := fun h => e1 (hk1.1 h)
        have n2 : S.anc (p + k) ≠ y' := fun h => e2 (hk2.1 h)
        simp only [hU, twoMotion, n1, n2, ↓reduceIte, two03, e1, e2, mk_zero_zero, mul_zero]
  rw [S.caseI_Phi_eq hd hq hqU hC hsupp hpart hdisj hpi hpj hjm hσ hsat hterm htermP hends,
    S.Gform_off hq hqU hp hunif hloc]
  have hκ0 : S.κ i j * S.X x q i * S.X x q j = 0 := by
    rcases hA with h | h | h
    · rw [h]; ring
    · rw [(S.XT_zero_of hq hqU (by omega) (hsupp _ h)).1]; ring
    · rw [(S.XT_zero_of hq hqU (by omega) (hsupp _ h)).1]; ring
  have hΓ : α * (S.T x q 0 - S.T0' x q) * (S.T x q 0 + S.T0' x q - 2 * S.Y x q 0) +
      β * (S.T x q S.m - S.Tm' x q) * (S.T x q S.m + S.Tm' x q - 2 * S.Y x q S.m) = 0 := by
    rcases hC with hC | hC
    · have hb : S.T x q S.m = 0 := by
        rw [S.T_flex hqU le_rfl, S.s7_anc_last,
          hUother S.b (by intro hm; exact Finset.disjoint_left.1 hd (hC ▸ hm) S.b_mem_B),
          inner_zero_right]
      have hb' : S.Tm' x q = 0 := by
        rw [S.Tm'_flex hqU,
          hUother S.b' (by intro hm; exact Finset.disjoint_left.1 hd (hC ▸ hm) (by simp)),
          inner_zero_right]
      rw [hα hC, hb, hb']; ring
    · have ha : S.T x q 0 = 0 := by
        rw [S.T_flex hqU (Nat.zero_le _), S.s7_anc_zero,
          hUother S.a (by intro hm; exact Finset.disjoint_left.1 hd S.a_mem_A (hC ▸ hm)),
          inner_zero_right]
      have ha' : S.T0' x q = 0 := by
        rw [S.T0'_flex hqU,
          hUother S.a' (by intro hm; exact Finset.disjoint_left.1 hd (by simp) (hC ▸ hm)),
          inner_zero_right]
      rw [hβ hC, ha, ha']; ring
  have : -(8 / 3 * S.κ i j * S.X x q i * S.X x q j) = 0 := by
    rw [show 8 / 3 * S.κ i j * S.X x q i * S.X x q j =
      8 / 3 * (S.κ i j * S.X x q i * S.X x q j) by ring, hκ0, mul_zero, neg_zero]
  linear_combination this + hΓ

theorem I_mul_eq (z : ℂ) : Complex.I * z = ⟨-z.im, z.re⟩ := Complex.ext (by simp) (by simp)

theorem one_add_I_mul_eq (z : ℂ) : (1 + Complex.I) * z = ⟨z.re - z.im, z.re + z.im⟩ :=
  Complex.ext (by simp) (by simp; ring)

theorem hpos_of {p : ℕ} {C : Finset V} {y y' : V} (hyy' : y ≠ y') (hy : y ∈ C) (hy' : y' ∈ C)
    (e0 : S.anc p = y) (e1 : S.anc (p + 1) ∉ C) (e2 : S.anc (p + 2) = y')
    (e3 : S.anc (p + 3) = y) (e4 : S.anc (p + 4) ∉ C) (e5 : S.anc (p + 5) = y') :
    ∀ k < 6, (S.anc (p + k) = y ↔ k = 0 ∨ k = 3) ∧ (S.anc (p + k) = y' ↔ k = 2 ∨ k = 5) := by
  intro k hk
  interval_cases k
  · rw [add_zero, e0]; simp [hyy']
  · have h1 : S.anc (p + 1) ≠ y := fun h => e1 (by rw [h]; exact hy)
    have h2 : S.anc (p + 1) ≠ y' := fun h => e1 (by rw [h]; exact hy')
    simp [h1, h2]
  · rw [e2]; simp [hyy'.symm]
  · rw [e3]; simp [hyy']
  · have h1 : S.anc (p + 4) ≠ y := fun h => e4 (by rw [h]; exact hy)
    have h2 : S.anc (p + 4) ≠ y' := fun h => e4 (by rw [h]; exact hy')
    simp [h1, h2]
  · rw [e5]; simp [hyy'.symm]

/-- Case (I) with `Ω_C = {0, 2, 3, 5}` when the term `κ X_i X_j` vanishes: rows two and three of
the table. -/
theorem caseI_rows (hd : Disjoint ({S.a, S.a'} : Finset V) {S.b, S.b'}) {x : ι → ℝ}
    (hx : S.ExtendsAt x) (hx' : S.LoadExtAt x) {i j p : ℕ} {α β : ℝ} {out : Finset ℕ}
    (hload : S.pairLoad i j = α • S.row0 + β • S.rowm)
    (hpart : S.partSet i j = Icc p (p + 5) ∪ out) (hdisj : Disjoint (Icc p (p + 5)) out)
    (hpi : i ≤ p) (hpj : p + 5 ≤ j) (hjm : j ≤ S.m)
    (hσ : ∀ k, i ≤ k → k < j → p ≤ k + 1 → k ≤ p + 5 → S.σ k = S.σ p)
    {C : Finset V} (hC : C = {S.a, S.a'} ∨ C = {S.b, S.b'}) (hO : S.offsets p C = {0, 2, 3, 5})
    (hsat : ∀ y ∈ C, S.IsSaturated y ∧ ((Icc p (p + 5)).filter (S.Occupies y)).card = 2)
    (hterm : S.termPos C ∉ Icc p (p + 5)) (htermP : S.termPos C ∉ S.partSet i j)
    (hends : ∀ l ∈ Icc p (p + 5), (l = i ∨ l = j) →
      S.c i j l = -(S.τ i j * S.σ p) ∨ S.anc l ∉ C)
    (hA : S.κ i j = 0 ∨ S.anc i ∉ C ∨ S.anc j ∉ C) :
    ∃ q ∈ flexSpace G (S.p0 x), S.Phi i j α β x q ≠ 0 := by
  have hp : p + 5 ≤ S.m := by omega
  have hunif : ∀ k, p ≤ k → k < p + 5 → S.σ k = S.σ p := fun k h1 h2 =>
    hσ k (by omega) (by omega) (by omega) (by omega)
  have hOm : ∀ k < 6, (S.anc (p + k) ∈ C ↔ k ∈ ({0, 2, 3, 5} : Finset ℕ)) := fun k hk => by
    rw [← hO, S.mem_offsets_iff hd hC hp]; exact ⟨fun h => ⟨hk, h⟩, fun h => h.2⟩
  have m0 : S.anc p ∈ C := by simpa using (hOm 0 (by norm_num)).2 (by simp)
  have m2 : S.anc (p + 2) ∈ C := (hOm 2 (by norm_num)).2 (by simp)
  have m3 : S.anc (p + 3) ∈ C := (hOm 3 (by norm_num)).2 (by simp)
  have m5 : S.anc (p + 5) ∈ C := (hOm 5 (by norm_num)).2 (by simp)
  have n1 : S.anc (p + 1) ∉ C := fun h => by simpa using (hOm 1 (by norm_num)).1 h
  have n4 : S.anc (p + 4) ∉ C := fun h => by simpa using (hOm 4 (by norm_num)).1 h
  obtain ⟨e₁, e₂, hCe, hne⟩ : ∃ e₁ e₂ : V, C = {e₁, e₂} ∧ e₁ ≠ e₂ := by
    rcases hC with rfl | rfl
    · exact ⟨_, _, rfl, S.a_ne⟩
    · exact ⟨_, _, rfl, S.b_ne⟩
  have gap : ∀ l l', l < l' → l' ≤ S.m → S.anc l = S.anc l' → l + 3 ≤ l' :=
    fun l l' h hl' he => S.gap_three (S.occupies_anc (by omega))
      (by rw [he]; exact S.occupies_anc hl') h
  have hyy' : S.anc p ≠ S.anc (p + 2) := fun h => by
    have := gap p (p + 2) (by omega) (by omega) h; omega
  have other : ∀ v ∈ C, v ≠ S.anc p → v = S.anc (p + 2) := fun v hv h =>
    eq_of_mem_pair_of_ne (hCe ▸ hv) (hCe ▸ m0) (hCe ▸ m2) h hyy'
  have h5 : S.anc (p + 5) = S.anc (p + 2) := by
    by_contra h5
    have e5 : S.anc (p + 5) = S.anc p := by
      by_contra h'; exact h5 (other _ m5 h')
    by_cases e3 : S.anc (p + 3) = S.anc p
    · have := gap (p + 3) (p + 5) (by omega) hp (e3.trans e5.symm); omega
    · have := gap (p + 2) (p + 3) (by omega) (by omega) (other _ m3 e3).symm; omega
  have h3 : S.anc (p + 3) = S.anc p := by
    by_contra e3
    have := gap (p + 2) (p + 3) (by omega) (by omega) (other _ m3 e3).symm; omega
  have hyC : ({S.anc p, S.anc (p + 2)} : Finset V) = C := by
    rw [hCe]; exact pair_eq_of_mem_of_ne hne (hCe ▸ m0) (hCe ▸ m2) hyy'
  have hpos := S.hpos_of hyy' m0 m2 rfl n1 rfl h3 n4 h5
  -- the weights at the positions of `C`
  have hcC : ∀ l ∈ Icc p (p + 5), S.anc l ∈ C → S.c i j l = -(S.τ i j * S.σ p) := by
    intro l hl hlC
    have hl' := Finset.mem_Icc.1 hl
    by_cases hij : l = i ∨ l = j
    · rcases hends l hl hij with h | h
      · exact h
      · exact absurd hlC h
    · simp only [not_or] at hij
      exact S.c_interior' (by omega) (by omega)
        (hσ (l - 1) (by omega) (by omega) (by omega) (by omega))
        (hσ l (by omega) (by omega) (by omega) (by omega))
  have hpartIcc : ∀ l ∈ S.partSet i j, l ≤ S.m := fun l hl => by
    have := (S.mem_partSet.1 hl).1; omega
  have hnotout : ∀ l ∈ out, S.anc l ∉ C := fun l hl hlC => by
    have hlP : l ∈ S.partSet i j := by rw [hpart]; exact Finset.mem_union_right _ hl
    rcases S.caseI_pos hd hC hsat hterm (hpartIcc l hlP) hlC with h | h
    · exact htermP (h ▸ hlP)
    · exact Finset.disjoint_left.1 hdisj h hl
  have hu3 : S.u0 (p + 3) = -S.u0 p := by
    rw [S.u0_add hunif 3 (by norm_num), stepRot_pow_three]; ring
  have hu5 : S.u0 (p + 5) = -S.u0 (p + 2) := by
    rw [S.u0_add hunif 5 (by norm_num), S.u0_add hunif 2 (by norm_num),
      show (5 : ℕ) = 3 + 2 by rfl, pow_add, stepRot_pow_three]; ring
  have hIcc : ∀ k ≤ 5, p + k ∈ Icc p (p + 5) := fun k hk => Finset.mem_Icc.2 ⟨by omega, by omega⟩
  have hW : ∀ v ∈ C, S.pairLoad i j v = 0 := by
    intro v hv
    by_cases hvy : v = S.anc p
    · rw [S.load_two hpart (q₁ := p) (q₂ := p + 3) (by omega) (Finset.mem_Icc.2 ⟨le_rfl, by omega⟩)
        (hIcc 3 (by norm_num)) hvy.symm (h3.trans hvy.symm) ?_]
      · rw [hcC p (Finset.mem_Icc.2 ⟨le_rfl, by omega⟩) m0, hcC (p + 3) (hIcc 3 (by norm_num)) m3,
          hu3, smul_neg, add_neg_cancel]
      · intro l hl hl1 hl2 hle
        rcases Finset.mem_union.1 hl with hlΩ | hlo
        · have hl' := Finset.mem_Icc.1 hlΩ
          obtain ⟨k, hk, rfl⟩ : ∃ k < 6, l = p + k := ⟨l - p, by omega, by omega⟩
          rcases (hpos k hk).1.1 (hle.trans hvy) with rfl | rfl <;> omega
        · exact hnotout l hlo (by rw [hle]; exact hv)
    · have hvy' : v = S.anc (p + 2) := other v hv hvy
      rw [S.load_two hpart (q₁ := p + 2) (q₂ := p + 5) (by omega) (hIcc 2 (by norm_num))
        (hIcc 5 le_rfl) hvy'.symm (h5.trans hvy'.symm) ?_]
      · rw [hcC (p + 2) (hIcc 2 (by norm_num)) m2, hcC (p + 5) (hIcc 5 le_rfl) m5,
          hu5, smul_neg, add_neg_cancel]
      · intro l hl hl1 hl2 hle
        rcases Finset.mem_union.1 hl with hlΩ | hlo
        · have hl' := Finset.mem_Icc.1 hlΩ
          obtain ⟨k, hk, rfl⟩ : ∃ k < 6, l = p + k := ⟨l - p, by omega, by omega⟩
          rcases (hpos k hk).2.1 (hle.trans hvy') with rfl | rfl <;> omega
        · exact hnotout l hlo (by rw [hle]; exact hv)
  have hα : C = {S.a, S.a'} → α = 0 := by
    intro hCA
    have h1 := hW S.a (hCA ▸ S.a_mem_A)
    rw [hload, S.load_at_a hd] at h1
    rcases smul_eq_zero.1 h1 with h | h
    · exact h
    · exact absurd h (S.s7_u0_ne_zero 0)
  have hβ : C = {S.b, S.b'} → β = 0 := by
    intro hCB
    have h1 := hW S.b (hCB ▸ S.b_mem_B)
    rw [hload, S.load_at_b hd] at h1
    rcases smul_eq_zero.1 h1 with h | h
    · exact h
    · exact absurd h (S.s7_u0_ne_zero S.m)
  have hc0 := S.neg_τσ_ne_zero i j p
  have hr := stepRot_im_sq (S.σ_cases p)
  have hr0 := stepRot_im_ne (S.σ p)
  have two := @DenseSetting.caseI_two V _ _ G _ ι _ S hd x hx hx' i j p α β out hpart hdisj hpi
    hpj hjm hσ C hC hsat hterm htermP hends hA hα hβ _ _ hyC hyy' hpos
  obtain ⟨k, hk, hku⟩ := S.u0_rel (S.σ_cases p) p (S.termPos C)
  have hre := fun k (hk : k < 6) => stepRot_pow_re (S.σ p) hk
  have him := fun k (hk : k < 6) => stepRot_pow_im (S.σ p) hk
  interval_cases k
  · obtain ⟨q, hq, hΦ⟩ := two (V₁ := Complex.I * S.u0 (S.termPos C)) (V₂ := 0) (lam := 1)
      (by simp) (u₁ := 0) (v₁ := 1) (u₂ := 0) (v₂ := 0)
      (by rw [hku, pow_zero, mul_one, mul_comm]; congr 1)
      (by rw [mk_zero_zero, mul_zero])
    refine ⟨q, hq, ?_⟩
    rw [hΦ, G_row2 (by norm_num : (1 : ℝ) ^ 2 = 1)]
    exact mul_ne_zero hc0 (by norm_num)
  · obtain ⟨q, hq, hΦ⟩ := two (V₁ := (1 + Complex.I) * S.u0 (S.termPos C))
      (V₂ := S.u0 (S.termPos C)) (lam := 1) (by push_cast; ring)
      (u₁ := 1 * (1 / 2 - (s7_stepRot (S.σ p)).im)) (v₁ := 1 * ((s7_stepRot (S.σ p)).im + 1 / 2))
      (u₂ := 1 / 2) (v₂ := 1 * (s7_stepRot (S.σ p)).im)
      (by
        rw [hku, mul_left_comm]; congr 1
        rw [one_add_I_mul_eq, hre 1 (by norm_num), him 1 (by norm_num)]
        apply Complex.ext <;> norm_num [hexA, hexB]; ring)
      (by
        rw [hku]; congr 1
        apply Complex.ext
        · rw [hre 1 (by norm_num)]; norm_num [hexA, hexB]
        · rw [him 1 (by norm_num)]; norm_num [hexA, hexB])
    refine ⟨q, hq, ?_⟩
    rw [hΦ, G_row3 hr (by norm_num : (1 : ℝ) ^ 2 = 1)]
    exact mul_ne_zero hc0 (mul_ne_zero (by norm_num) hr0)
  · obtain ⟨q, hq, hΦ⟩ := two (V₁ := 0) (V₂ := Complex.I * S.u0 (S.termPos C)) (lam := -1)
      (by push_cast; ring) (u₁ := 0) (v₁ := 0) (u₂ := -(1 * (s7_stepRot (S.σ p)).im))
      (v₂ := -1 / 2)
      (by rw [mk_zero_zero, mul_zero])
      (by
        rw [hku, mul_left_comm]; congr 1
        rw [I_mul_eq, hre 2 (by norm_num), him 2 (by norm_num)]
        norm_num [hexA, hexB])
    refine ⟨q, hq, ?_⟩
    rw [hΦ, G_row2' hr (by norm_num : (1 : ℝ) ^ 2 = 1)]
    exact mul_ne_zero hc0 (by norm_num)
  · obtain ⟨q, hq, hΦ⟩ := two (V₁ := Complex.I * S.u0 (S.termPos C)) (V₂ := 0) (lam := 1)
      (by simp) (u₁ := 0) (v₁ := -1) (u₂ := 0) (v₂ := 0)
      (by
        rw [hku, stepRot_pow_three, mul_left_comm]; congr 1
        exact Complex.ext (by simp) (by simp))
      (by rw [mk_zero_zero, mul_zero])
    refine ⟨q, hq, ?_⟩
    rw [hΦ, G_row2 (by norm_num : (-1 : ℝ) ^ 2 = 1)]
    exact mul_ne_zero hc0 (by norm_num)
  · obtain ⟨q, hq, hΦ⟩ := two (V₁ := (1 + Complex.I) * S.u0 (S.termPos C))
      (V₂ := S.u0 (S.termPos C)) (lam := 1) (by push_cast; ring)
      (u₁ := -1 * (1 / 2 - (s7_stepRot (S.σ p)).im)) (v₁ := -1 * ((s7_stepRot (S.σ p)).im + 1 / 2))
      (u₂ := -1 / 2) (v₂ := -1 * (s7_stepRot (S.σ p)).im)
      (by
        rw [hku, mul_left_comm]; congr 1
        rw [one_add_I_mul_eq, hre 4 (by norm_num), him 4 (by norm_num)]
        apply Complex.ext <;> norm_num [hexA, hexB]; ring)
      (by
        rw [hku]; congr 1
        apply Complex.ext
        · rw [hre 4 (by norm_num)]; norm_num [hexA, hexB]
        · rw [him 4 (by norm_num)]; norm_num [hexA, hexB])
    refine ⟨q, hq, ?_⟩
    rw [hΦ, G_row3 hr (by norm_num : (-1 : ℝ) ^ 2 = 1)]
    exact mul_ne_zero hc0 (mul_ne_zero (by norm_num) hr0)
  · obtain ⟨q, hq, hΦ⟩ := two (V₁ := 0) (V₂ := Complex.I * S.u0 (S.termPos C)) (lam := -1)
      (by push_cast; ring) (u₁ := 0) (v₁ := 0) (u₂ := -(-1 * (s7_stepRot (S.σ p)).im))
      (v₂ := -(-1) / 2)
      (by rw [mk_zero_zero, mul_zero])
      (by
        rw [hku, mul_left_comm]; congr 1
        rw [I_mul_eq, hre 5 (by norm_num), him 5 (by norm_num)]
        norm_num [hexA, hexB])
    refine ⟨q, hq, ?_⟩
    rw [hΦ, G_row2' hr (by norm_num : (-1 : ℝ) ^ 2 = 1)]
    exact mul_ne_zero hc0 (by norm_num)

end DenseSetting

end FaithfulUnitDistance
