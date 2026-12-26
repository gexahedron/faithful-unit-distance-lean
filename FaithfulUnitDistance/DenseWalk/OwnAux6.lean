module

public import FaithfulUnitDistance.DenseWalk.OwnAux5

@[expose] public section

/-!
# Proposition 7.6, case (I): the equal motions and the conclusion

`caseI`: the trace (ds:trace) of the equal motions `U_y = U_{y'} = u_p w` (`w = 1, i`) of the
anchors of `C` is `-4/3 c` or `-8/3` unless `Ω_C = {0, 2, 3, 5}` outside the special types, where
`caseI_rows` applies. The special types (U5), (T1) are encoded by the hypothesis
`κ = 1 ∧ c = 1 ∧ j = p + 5 ∧ u_i = u_p`.
-/

namespace FaithfulUnitDistance

namespace DenseSetting

open SimpleGraph Finset Complex Filter Topology
open scoped InnerProductSpace ComplexConjugate

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
  {ι : Type*} [Fintype ι] (S : DenseSetting G ι)

theorem inner_u0_self_mul (p : ℕ) (w : ℂ) : ⟪S.u0 p, S.u0 p * w⟫_ℝ = w.re := by
  have := inner_unit_mul (S.norm_u0 p) 1 w
  rw [mul_one] at this
  rw [this, inner_eq_re_im]; simp

theorem pair_mem_iff (hd : Disjoint ({S.a, S.a'} : Finset V) {S.b, S.b'}) {C : Finset V}
    (hC : C = {S.a, S.a'} ∨ C = {S.b, S.b'}) :
    (S.a ∈ C ↔ S.a' ∈ C) ∧ (S.b ∈ C ↔ S.b' ∈ C) := by
  have hb : S.b ∉ ({S.a, S.a'} : Finset V) := S.not_mem_A_of_B hd S.b_mem_B
  have hb' : S.b' ∉ ({S.a, S.a'} : Finset V) := S.not_mem_A_of_B hd (by simp)
  have ha : S.a ∉ ({S.b, S.b'} : Finset V) := fun h => Finset.disjoint_left.1 hd S.a_mem_A h
  have ha' : S.a' ∉ ({S.b, S.b'} : Finset V) := fun h => Finset.disjoint_left.1 hd (by simp) h
  rcases hC with rfl | rfl
  · exact ⟨by simp, iff_of_false hb hb'⟩
  · exact ⟨iff_of_false ha ha', by simp⟩

/-- **Case (I)** of the proof of Proposition 7.6. -/
theorem caseI (hd : Disjoint ({S.a, S.a'} : Finset V) {S.b, S.b'}) {x : ι → ℝ}
    (hx : S.ExtendsAt x) (hx' : S.LoadExtAt x) {i j p : ℕ} {α β : ℝ} {out : Finset ℕ}
    (hload : S.pairLoad i j = α • S.row0 + β • S.rowm)
    (hpart : S.partSet i j = Icc p (p + 5) ∪ out) (hdisj : Disjoint (Icc p (p + 5)) out)
    (hpi : i ≤ p) (hpj : p + 5 ≤ j) (hjm : j ≤ S.m)
    (hσ : ∀ k, i ≤ k → k < j → p ≤ k + 1 → k ≤ p + 5 → S.σ k = S.σ p)
    {C : Finset V} (hC : C = {S.a, S.a'} ∨ C = {S.b, S.b'}) (hO4 : (S.offsets p C).card = 4)
    (hOz : S.offsets p C ∈ zeroSets)
    (hsat : ∀ y ∈ C, S.IsSaturated y ∧ ((Icc p (p + 5)).filter (S.Occupies y)).card = 2)
    (hterm : S.termPos C ∉ Icc p (p + 5)) (htermP : S.termPos C ∉ S.partSet i j)
    (hends : ∀ l ∈ Icc p (p + 5), (l = i ∨ l = j) →
      S.c i j l = -(S.τ i j * S.σ p) ∨ S.anc l ∉ C)
    (hκ : (S.κ i j = 0 ∨ S.anc i ∉ C ∨ S.anc j ∉ C) ∨
      (S.κ i j = 1 ∧ -(S.τ i j * S.σ p) = 1 ∧ j = p + 5 ∧ S.u0 i = S.u0 p)) :
    ∃ q ∈ flexSpace G (S.p0 x), S.Phi i j α β x q ≠ 0 := by
  have hp : p + 5 ≤ S.m := by omega
  have hunif : ∀ k, p ≤ k → k < p + 5 → S.σ k = S.σ p := fun k h1 h2 =>
    hσ k (by omega) (by omega) (by omega) (by omega)
  have hOm : ∀ k < 6, (S.anc (p + k) ∈ C ↔ k ∈ S.offsets p C) := fun k hk => by
    rw [S.mem_offsets_iff hd hC hp]; exact ⟨fun h => ⟨hk, h⟩, fun h => h.2⟩
  have hc0 := S.neg_τσ_ne_zero i j p
  have hr := stepRot_im_sq (S.σ_cases p)
  have hAA := S.pair_mem_iff hd hC
  -- the equal motions
  have equal : ∀ w : ℂ, ∃ q ∈ flexSpace G (S.p0 x),
      S.Phi i j α β x q = -(S.τ i j * S.σ p) *
        Gform (Xw (fun k => if k ∈ S.offsets p C then w.re else 0)
            (fun k => if k ∈ S.offsets p C then w.im else 0) (s7_stepRot (S.σ p)).im)
          (Tw (fun k => if k ∈ S.offsets p C then w.re else 0)
            (fun k => if k ∈ S.offsets p C then w.im else 0) (s7_stepRot (S.σ p)).im)
          (s7_stepRot (S.σ p)).im (S.Y x q p) - 8 / 3 * S.κ i j * S.X x q i * S.X x q j ∧
      (S.anc i ∉ C → S.X x q i = 0) ∧ (S.anc j ∉ C → S.X x q j = 0) ∧
      (S.anc i ∈ C → S.u0 i = S.u0 p → S.X x q i = w.re) ∧
      (j = p + 5 → S.X x q j = Xw (fun k => if k ∈ S.offsets p C then w.re else 0)
        (fun k => if k ∈ S.offsets p C then w.im else 0) (s7_stepRot (S.σ p)).im 5) := by
    intro w
    set U := eqMotion C (S.u0 p * w) with hU
    have hsupp : ∀ v, v ∉ C → U v = 0 := fun v hv => by simp [hU, eqMotion, hv]
    have hUsat : ∀ v, U v ≠ 0 → v ∈ S.AP ∧ S.IsSaturated v := fun v hv => by
      have hvC : v ∈ C := by by_contra h; exact hv (hsupp v h)
      exact ⟨S.mem_AP_of_mem_pair hC hvC, (hsat v hvC).1⟩
    have hUA : U S.a = U S.a' := by simp only [hU, eqMotion, hAA.1]
    have hUB : U S.b = U S.b' := by simp only [hU, eqMotion, hAA.2]
    obtain ⟨q, hq, hqU, -⟩ := S.exists_flex hx hx' hUsat
      (by rw [hUA, sub_self, inner_zero_right]) (by rw [hUB, sub_self, inner_zero_right]) 0
    have hloc : ∀ k < 6, U (S.anc (p + k)) = S.u0 p * ⟨if k ∈ S.offsets p C then w.re else 0,
        if k ∈ S.offsets p C then w.im else 0⟩ := by
      intro k hk
      by_cases hkO : k ∈ S.offsets p C
      · simp only [hU, eqMotion, (hOm k hk).2 hkO, hkO, ↓reduceIte, Complex.eta]
      · have : S.anc (p + k) ∉ C := fun h => hkO ((hOm k hk).1 h)
        simp only [hU, eqMotion, this, hkO, ↓reduceIte, mk_zero_zero, mul_zero]
    refine ⟨q, hq, ?_, fun h => ?_, fun h => ?_, fun h hu => ?_, fun h => ?_⟩
    · rw [S.caseI_Phi_eq hd hq hqU hC hsupp hpart hdisj hpi hpj hjm hσ hsat hterm htermP hends,
        S.Gform_off hq hqU hp hunif hloc]
      have hT0 : S.T x q 0 = S.T0' x q := by
        rw [S.T_flex hqU (Nat.zero_le _), S.s7_anc_zero, S.T0'_flex hqU, hUA]
      have hTm : S.T x q S.m = S.Tm' x q := by
        rw [S.T_flex hqU le_rfl, S.s7_anc_last, S.Tm'_flex hqU, hUB]
      rw [hT0, hTm]; ring
    · exact (S.XT_zero_of hq hqU (by omega) (hsupp _ h)).1
    · exact (S.XT_zero_of hq hqU (by omega) (hsupp _ h)).1
    · rw [S.X_flex_anc hq hqU (by omega), show U (S.anc i) = S.u0 p * w by simp [hU, eqMotion, h],
        hu, S.inner_u0_self_mul]
    · rw [h]; exact (S.XT_off hq hqU hp hunif hloc 5 (by norm_num)).1
  obtain ⟨q₁, hq₁, e₁, a₁, b₁, c₁, d₁⟩ := equal 1
  obtain ⟨q₂, hq₂, e₂, a₂, b₂, c₂, d₂⟩ := equal Complex.I
  have f1 : (fun k => if k ∈ S.offsets p C then (1 : ℂ).re else 0) = s7_ind (S.offsets p C) := by
    funext k; simp [s7_ind]
  have f2 : (fun k => if k ∈ S.offsets p C then (1 : ℂ).im else 0) = fun _ => (0 : ℝ) := by
    funext k; simp
  have f3 : (fun k => if k ∈ S.offsets p C then Complex.I.re else 0) = fun _ => (0 : ℝ) := by
    funext k; simp
  have f4 : (fun k => if k ∈ S.offsets p C then Complex.I.im else 0) = s7_ind (S.offsets p C) := by
    funext k; simp [s7_ind]
  rw [f1, f2] at e₁ d₁
  rw [f3, f4] at e₂ d₂
  have hκ' : (S.κ i j = 0 ∨ S.anc i ∉ C ∨ S.anc j ∉ C) ∨
      (S.κ i j = 1 ∧ -(S.τ i j * S.σ p) = 1 ∧ j = p + 5 ∧ S.u0 i = S.u0 p ∧ S.anc i ∈ C) := by
    rcases hκ with h | ⟨h1, h2, h3, h4⟩
    · exact Or.inl h
    · by_cases hi : S.anc i ∈ C
      · exact Or.inr ⟨h1, h2, h3, h4, hi⟩
      · exact Or.inl (Or.inr (Or.inl hi))
  rcases hκ' with hA | ⟨hκ1, hc1, hj5, hu, hi⟩
  · -- the term `κ X_i X_j` vanishes
    have K₁ : S.κ i j * S.X x q₁ i * S.X x q₁ j = 0 := by
      rcases hA with h | h | h
      · rw [h]; ring
      · rw [a₁ h]; ring
      · rw [b₁ h]; ring
    have K₂ : S.κ i j * S.X x q₂ i * S.X x q₂ j = 0 := by
      rcases hA with h | h | h
      · rw [h]; ring
      · rw [a₂ h]; ring
      · rw [b₂ h]; ring
    have hsum : S.Phi i j α β x q₁ + S.Phi i j α β x q₂ = -(S.τ i j * S.σ p) *
        (Gform (Xw (s7_ind (S.offsets p C)) (fun _ => 0) (s7_stepRot (S.σ p)).im)
            (Tw (s7_ind (S.offsets p C)) (fun _ => 0) (s7_stepRot (S.σ p)).im)
            (s7_stepRot (S.σ p)).im (S.Y x q₁ p) +
          Gform (Xw (fun _ => 0) (s7_ind (S.offsets p C)) (s7_stepRot (S.σ p)).im)
            (Tw (fun _ => 0) (s7_ind (S.offsets p C)) (s7_stepRot (S.σ p)).im)
            (s7_stepRot (S.σ p)).im (S.Y x q₂ p)) := by
      rw [e₁, e₂]; linear_combination (-8 / 3) * K₁ + (-8 / 3) * K₂
    rcases zeroSets_four _ hOz hO4 with hO | hO | hO
    · refine S.exists_ne_zero_of_add hq₁ hq₂ ?_
      rw [hsum, hO, trace_0134' hr]
      exact mul_ne_zero hc0 (by norm_num)
    · refine S.exists_ne_zero_of_add hq₁ hq₂ ?_
      rw [hsum, hO, trace_1245' hr]
      exact mul_ne_zero hc0 (by norm_num)
    · exact S.caseI_rows hd hx hx' hload hpart hdisj hpi hpj hjm hσ hC hO hsat hterm htermP
        hends hA
  · -- the special types: `κ = 1`, `c = 1`, `j = p + 5`, `u_i = u_p`, `a_i ∈ C`
    have hXi1 : S.X x q₁ i = 1 := by rw [c₁ hi hu]; simp
    have hXi2 : S.X x q₂ i = 0 := by rw [c₂ hi hu]; simp
    have hXj1 := d₁ hj5
    have hsum : S.Phi i j α β x q₁ + S.Phi i j α β x q₂ =
        (Gform (Xw (s7_ind (S.offsets p C)) (fun _ => 0) (s7_stepRot (S.σ p)).im)
            (Tw (s7_ind (S.offsets p C)) (fun _ => 0) (s7_stepRot (S.σ p)).im)
            (s7_stepRot (S.σ p)).im (S.Y x q₁ p) +
          Gform (Xw (fun _ => 0) (s7_ind (S.offsets p C)) (s7_stepRot (S.σ p)).im)
            (Tw (fun _ => 0) (s7_ind (S.offsets p C)) (s7_stepRot (S.σ p)).im)
            (s7_stepRot (S.σ p)).im (S.Y x q₂ p)) -
        8 / 3 * Xw (s7_ind (S.offsets p C)) (fun _ => 0) (s7_stepRot (S.σ p)).im 5 := by
      rw [e₁, e₂, hc1, hκ1, hXi1, hXi2, hXj1]; ring
    refine S.exists_ne_zero_of_add hq₁ hq₂ ?_
    rw [hsum]
    rcases zeroSets_four _ hOz hO4 with hO | hO | hO <;> rw [hO]
    · rw [trace_0134' hr]; simp only [Xw, s7_ind]; norm_num [hexA, hexB]
    · rw [trace_1245' hr]; simp only [Xw, s7_ind]; norm_num [hexA, hexB]
    · rw [trace_0235' hr]; simp only [Xw, s7_ind]; norm_num [hexA, hexB]

end DenseSetting

end FaithfulUnitDistance
