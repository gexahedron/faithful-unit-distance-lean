module

public import FaithfulUnitDistance.DenseWalk.OwnAux6

@[expose] public section

/-!
# Proposition 7.6, case (II)

`caseII`: the motions `U_y = J u_{p+2}`, `U_z = s' J u_{p+3}` (`s' = ±1`) of the anchors `y, z`
of case (II) of Lemma 7.5 with `η = 0`. Then `Y₀ = Y_m = 0` (`Y_const`), the term `Γ` does not
depend on `s'` (`sq_inner_twoMotion`), and the difference of the two values of `Φ_ij` is `-12c`
for type (U1) and `-8` for type (U5) (`G_caseII`, `XX_caseII`).
-/

namespace FaithfulUnitDistance

namespace DenseSetting

open SimpleGraph Finset Complex Filter Topology
open scoped InnerProductSpace ComplexConjugate

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
  {ι : Type*} [Fintype ι] (S : DenseSetting G ι)

/-- `Y` is constant along positions with `X = 0`. -/
theorem Y_const {x : ι → ℝ} {q : V → ℂ} (hq : q ∈ flexSpace G (S.p0 x)) {a : ℕ} (n : ℕ)
    (hn : a + n ≤ S.m) (hX : ∀ l, a ≤ l → l ≤ a + n → S.X x q l = 0) :
    S.Y x q (a + n) = S.Y x q a := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [← add_assoc, S.Y_succ hq (by omega), ih (by omega) (fun l h1 h2 => hX l h1 (by omega)),
      hX (a + n) (by omega) (by omega), hX (a + n + 1) (by omega) (by omega)]
    ring

omit [Fintype V] in
theorem sq_inner_twoMotion (y z : V) (V₁ V₂ w : ℂ) {s' : ℝ} (hs : s' ^ 2 = 1) (v : V) :
    ⟪w, twoMotion y z V₁ ((s' : ℂ) * V₂) v⟫_ℝ ^ 2 = ⟪w, twoMotion y z V₁ V₂ v⟫_ℝ ^ 2 := by
  unfold twoMotion
  split_ifs
  · rfl
  · rw [← Complex.real_smul, real_inner_smul_right, mul_pow, hs, one_mul]
  · rfl

theorem exists_ne_zero_of_sub {x : ι → ℝ} {i j : ℕ} {α β : ℝ} {q₁ q₂ : V → ℂ}
    (h1 : q₁ ∈ flexSpace G (S.p0 x)) (h2 : q₂ ∈ flexSpace G (S.p0 x))
    (h : S.Phi i j α β x q₁ - S.Phi i j α β x q₂ ≠ 0) :
    ∃ q ∈ flexSpace G (S.p0 x), S.Phi i j α β x q ≠ 0 := by
  by_contra hno
  have e1 : S.Phi i j α β x q₁ = 0 := by by_contra h'; exact hno ⟨q₁, h1, h'⟩
  have e2 : S.Phi i j α β x q₂ = 0 := by by_contra h'; exact hno ⟨q₂, h2, h'⟩
  exact h (by rw [e1, e2, sub_zero])

/-- The anchors of two different pairs are different. -/
theorem ne_of_pairs (hd : Disjoint ({S.a, S.a'} : Finset V) {S.b, S.b'}) {y y' z z' : V}
    (hpairs : (({y, y'} : Finset V) = {S.a, S.a'} ∧ ({z, z'} : Finset V) = {S.b, S.b'}) ∨
        (({y, y'} : Finset V) = {S.b, S.b'} ∧ ({z, z'} : Finset V) = {S.a, S.a'}))
    {v w : V} (hv : v ∈ ({y, y'} : Finset V)) (hw : w ∈ ({z, z'} : Finset V)) : v ≠ w := by
  rintro rfl
  rcases hpairs with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · rw [h1] at hv; rw [h2] at hw; exact Finset.disjoint_left.1 hd hv hw
  · rw [h1] at hv; rw [h2] at hw; exact Finset.disjoint_left.1 hd hw hv

/-- **Case (II)** of the proof of Proposition 7.6. -/
theorem caseII (hd : Disjoint ({S.a, S.a'} : Finset V) {S.b, S.b'}) {x : ι → ℝ}
    (hx : S.ExtendsAt x) (hx' : S.LoadExtAt x) {i j p : ℕ} {α β : ℝ}
    (hpart : S.partSet i j = Icc p (p + 5)) (hpi : i ≤ p) (hpj : p + 5 ≤ j) (hjm : j ≤ S.m)
    (h0 : 0 ∉ Icc p (p + 5)) (hmΩ : S.m ∉ Icc p (p + 5))
    {y y' z z' : V}
    (hpairs : (({y, y'} : Finset V) = {S.a, S.a'} ∧ ({z, z'} : Finset V) = {S.b, S.b'}) ∨
        (({y, y'} : Finset V) = {S.b, S.b'} ∧ ({z, z'} : Finset V) = {S.a, S.a'}))
    (ey0 : S.anc p = y) (ey4 : S.anc (p + 4) = y) (ez1 : S.anc (p + 1) = z)
    (ez5 : S.anc (p + 5) = z) (ey2 : S.anc (p + 2) = y') (ez3 : S.anc (p + 3) = z')
    (hty : S.u0 (S.termPos {y, y'}) = S.u0 (p + 2) ∨ S.u0 (S.termPos {y, y'}) = -S.u0 (p + 2))
    (htz : S.u0 (S.termPos {z, z'}) = S.u0 (p + 3) ∨ S.u0 (S.termPos {z, z'}) = -S.u0 (p + 3))
    (hcΩ : ∀ l ∈ Icc p (p + 5), S.c i j l = -(S.τ i j * S.σ p))
    (htype : (i + 1 = p ∧ j = p + 6) ∨
      (i = p ∧ j = p + 5 ∧ S.κ i j = 1 ∧ -(S.τ i j * S.σ p) = 1)) :
    ∃ q ∈ flexSpace G (S.p0 x), S.Phi i j α β x q ≠ 0 := by
  have hp : p + 5 ≤ S.m := by omega
  have hp1 : 1 ≤ p := by
    by_contra h; exact h0 (Finset.mem_Icc.2 ⟨by omega, by omega⟩)
  have hpm : p + 5 < S.m := by
    by_contra h; exact hmΩ (Finset.mem_Icc.2 ⟨by omega, by omega⟩)
  have hCy : ({y, y'} : Finset V) = {S.a, S.a'} ∨ ({y, y'} : Finset V) = {S.b, S.b'} := by
    rcases hpairs with ⟨h, -⟩ | ⟨h, -⟩
    · exact Or.inl h
    · exact Or.inr h
  have hCz : ({z, z'} : Finset V) = {S.a, S.a'} ∨ ({z, z'} : Finset V) = {S.b, S.b'} := by
    rcases hpairs with ⟨-, h⟩ | ⟨-, h⟩
    · exact Or.inr h
    · exact Or.inl h
  have hyz : y ≠ z := S.ne_of_pairs hd hpairs (by simp) (by simp)
  have hyz' : y ≠ z' := S.ne_of_pairs hd hpairs (by simp) (by simp)
  have hy'z : y' ≠ z := S.ne_of_pairs hd hpairs (by simp) (by simp)
  have gap : ∀ l l', l < l' → l' ≤ S.m → S.anc l = S.anc l' → l + 3 ≤ l' :=
    fun l l' h hl' he => S.gap_three (S.occupies_anc (by omega))
      (by rw [he]; exact S.occupies_anc hl') h
  have hyy' : y ≠ y' := fun h => by
    have := gap p (p + 2) (by omega) (by omega) (by rw [ey0, ey2, h]); omega
  have hzz' : z ≠ z' := fun h => by
    have := gap (p + 1) (p + 3) (by omega) (by omega) (by rw [ez1, ez3, h]); omega
  -- `p ≠ 1`
  have hp2 : 2 ≤ p := by
    by_contra hlt
    have hp1' : p = 1 := by omega
    subst hp1'
    have hyA : y ∉ ({S.a, S.a'} : Finset V) := by
      rw [← ey0]; exact S.anc_not_mem_A (Or.inl rfl) (by omega)
    have hzA : ({z, z'} : Finset V) = {S.a, S.a'} := by
      rcases hpairs with ⟨h, -⟩ | ⟨-, h⟩
      · exact absurd (by rw [← h]; simp) hyA
      · exact h
    rw [hzA, S.termPos_A] at htz
    have hunif1 : ∀ k, 1 ≤ k → k < 1 + 3 → S.σ k = S.σ 1 := fun k h1 _ => S.σ_eq_one_of_pos h1
    have hu4 : S.u0 (1 + 3) = -(S.u0 0 * s7_stepRot (S.σ 0)) := by
      rw [S.u0_add hunif1 3 le_rfl, stepRot_pow_three, S.u0_succ' 0]; ring
    have key : s7_stepRot (S.σ 0) = -1 ∨ s7_stepRot (S.σ 0) = 1 := by
      rcases htz with h | h
      · rw [hu4] at h
        have : S.u0 0 * (s7_stepRot (S.σ 0) + 1) = 0 := by linear_combination h
        rcases mul_eq_zero.1 this with h' | h'
        · exact absurd h' (S.s7_u0_ne_zero 0)
        · left; linear_combination h'
      · rw [hu4, neg_neg] at h
        have : S.u0 0 * (s7_stepRot (S.σ 0) - 1) = 0 := by linear_combination -h
        rcases mul_eq_zero.1 this with h' | h'
        · exact absurd h' (S.s7_u0_ne_zero 0)
        · right; linear_combination h'
    have := stepRot_im_ne (S.σ 0)
    rcases key with h | h <;> rw [h] at this <;> simp at this
  have hσp : ∀ k, p - 1 ≤ k → S.σ k = S.σ p := fun k hk => by
    rw [S.σ_eq_one_of_pos (by omega : 1 ≤ k), S.σ_eq_one_of_pos (by omega : 1 ≤ p)]
  have hunif : ∀ k, p ≤ k → k < p + 5 → S.σ k = S.σ p := fun k h1 _ => hσp k (by omega)
  -- saturation and positions of `y` and `z`
  obtain ⟨hysat, hypos⟩ := S.anc_eq_of_two (S.termPos_cases hd hCy)
    (by rw [S.N_termPos hd hCy]; simp) (by omega : 0 < p) (by omega : p < p + 4) (by omega) ey0 ey4
  obtain ⟨hzsat, hzpos⟩ := S.anc_eq_of_two (S.termPos_cases hd hCz)
    (by rw [S.N_termPos hd hCz]; simp) (by omega : 0 < p + 1) (by omega : p + 1 < p + 5)
    (by omega) ez1 ez5
  have hr := stepRot_im_sq (S.σ_cases p)
  have hc0 := S.neg_τσ_ne_zero i j p
  have hre := fun k (hk : k < 6) => stepRot_pow_re (S.σ p) hk
  have him := fun k (hk : k < 6) => stepRot_pow_im (S.σ p) hk
  -- the motions
  set U₁ := twoMotion y z (Complex.I * S.u0 (p + 2)) (Complex.I * S.u0 (p + 3)) with hU₁
  have motion : ∀ s' : ℝ, (s' = 1 ∨ s' = -1) → ∃ q ∈ flexSpace G (S.p0 x),
      S.Phi i j α β x q = -(S.τ i j * S.σ p) *
          Gform (Xw (wrII (s7_stepRot (S.σ p)).im) (wiII s') (s7_stepRot (S.σ p)).im)
            (Tw (wrII (s7_stepRot (S.σ p)).im) (wiII s') (s7_stepRot (S.σ p)).im)
            (s7_stepRot (S.σ p)).im (1 / 2) -
        8 / 3 * S.κ i j * S.X x q i * S.X x q j +
        (α * (⟪Complex.I * S.u0 0, U₁ S.a⟫_ℝ ^ 2 - ⟪Complex.I * S.u0 0, U₁ S.a'⟫_ℝ ^ 2) +
          β * (⟪Complex.I * S.u0 S.m, U₁ S.b⟫_ℝ ^ 2 -
            ⟪Complex.I * S.u0 S.m, U₁ S.b'⟫_ℝ ^ 2)) ∧
      (i + 1 = p → S.X x q i = 0) ∧
      S.X x q p = Xw (wrII (s7_stepRot (S.σ p)).im) (wiII s') (s7_stepRot (S.σ p)).im 0 ∧
      S.X x q (p + 5) = Xw (wrII (s7_stepRot (S.σ p)).im) (wiII s') (s7_stepRot (S.σ p)).im 5 := by
    intro s' hs'
    have hs2 : s' ^ 2 = 1 := by rcases hs' with rfl | rfl <;> norm_num
    set U := twoMotion y z (Complex.I * S.u0 (p + 2)) ((s' : ℂ) * (Complex.I * S.u0 (p + 3)))
      with hU
    have hUy : U y = Complex.I * S.u0 (p + 2) := by simp [hU, twoMotion]
    have hUz : U z = (s' : ℂ) * (Complex.I * S.u0 (p + 3)) := by
      simp [hU, twoMotion, hyz.symm]
    have hUo : ∀ v, v ≠ y → v ≠ z → U v = 0 := fun v h1 h2 => by simp [hU, twoMotion, h1, h2]
    have hUsat : ∀ v, U v ≠ 0 → v ∈ S.AP ∧ S.IsSaturated v := fun v hv => by
      by_cases h1 : v = y
      · subst h1; exact ⟨S.mem_AP_of_mem_pair hCy (by simp), hysat⟩
      · by_cases h2 : v = z
        · subst h2; exact ⟨S.mem_AP_of_mem_pair hCz (by simp), hzsat⟩
        · exact absurd (hUo v h1 h2) hv
    have hrowy : ∀ v ∈ ({y, y'} : Finset V), ⟪S.u0 (S.termPos {y, y'}), U v⟫_ℝ = 0 := by
      intro v hv
      simp only [Finset.mem_insert, Finset.mem_singleton] at hv
      rcases hv with rfl | rfl
      · rw [hUy]
        rcases hty with h | h
        · rw [h]; exact s7_inner_I_mul_self _
        · rw [h, inner_neg_left, s7_inner_I_mul_self, neg_zero]
      · rw [hUo _ hyy'.symm hy'z, inner_zero_right]
    have hrowz : ∀ v ∈ ({z, z'} : Finset V), ⟪S.u0 (S.termPos {z, z'}), U v⟫_ℝ = 0 := by
      intro v hv
      simp only [Finset.mem_insert, Finset.mem_singleton] at hv
      rcases hv with rfl | rfl
      · rw [hUz, ← Complex.real_smul, real_inner_smul_right]
        rcases htz with h | h
        · rw [h, s7_inner_I_mul_self, mul_zero]
        · rw [h, inner_neg_left, s7_inner_I_mul_self, neg_zero, mul_zero]
      · rw [hUo _ hyz'.symm hzz'.symm, inner_zero_right]
    have rowA : ∀ P : Finset V, P = {S.a, S.a'} →
        (∀ v ∈ P, ⟪S.u0 (S.termPos P), U v⟫_ℝ = 0) → ⟪S.u0 0, U S.a - U S.a'⟫_ℝ = 0 := by
      intro P hP h
      subst hP
      rw [S.termPos_A] at h
      rw [inner_sub_right, h S.a (by simp), h S.a' (by simp), sub_zero]
    have rowB : ∀ P : Finset V, P = {S.b, S.b'} →
        (∀ v ∈ P, ⟪S.u0 (S.termPos P), U v⟫_ℝ = 0) → ⟪S.u0 S.m, U S.b - U S.b'⟫_ℝ = 0 := by
      intro P hP h
      subst hP
      rw [S.termPos_B hd] at h
      rw [inner_sub_right, h S.b (by simp), h S.b' (by simp), sub_zero]
    have h0row : ⟪S.u0 0, U S.a - U S.a'⟫_ℝ = 0 := by
      rcases hpairs with ⟨h, -⟩ | ⟨-, h⟩
      · exact rowA _ h hrowy
      · exact rowA _ h hrowz
    have hmrow : ⟪S.u0 S.m, U S.b - U S.b'⟫_ℝ = 0 := by
      rcases hpairs with ⟨-, h⟩ | ⟨h, -⟩
      · exact rowB _ h hrowz
      · exact rowB _ h hrowy
    obtain ⟨q, hq, hqU, hY0⟩ := S.exists_flex hx hx' hUsat h0row hmrow 0
    -- the values of `X`
    have hX0 : ∀ l ≤ S.m, l ≠ p → l ≠ p + 1 → l ≠ p + 4 → l ≠ p + 5 → S.X x q l = 0 := by
      intro l hl n0 n1 n4 n5
      rw [S.X_flex_anc hq hqU hl]
      by_cases e1 : S.anc l = y
      · have hl' : l = 0 ∨ l = S.m := by
          rcases hypos l hl e1 with h | h | h | h
          · exact Or.inl h
          · exact Or.inr h
          · exact absurd h n0
          · exact absurd h n4
        have ht := S.termPos_of_anc hd hCy hl' (by rw [e1]; simp)
        have := hrowy y (by simp)
        rw [← ht, ← e1] at this
        exact this
      · by_cases e2 : S.anc l = z
        · have hl' : l = 0 ∨ l = S.m := by
            rcases hzpos l hl e2 with h | h | h | h
            · exact Or.inl h
            · exact Or.inr h
            · exact absurd h n1
            · exact absurd h n5
          have ht := S.termPos_of_anc hd hCz hl' (by rw [e2]; simp)
          have := hrowz z (by simp)
          rw [← ht, ← e2] at this
          exact this
        · rw [hUo _ e1 e2, inner_zero_right]
    have hloc : ∀ k < 6, U (S.anc (p + k)) =
        S.u0 p * ⟨wrII (s7_stepRot (S.σ p)).im k, wiII s' k⟩ := by
      have hVy : Complex.I * S.u0 (p + 2) = S.u0 p * ⟨-(s7_stepRot (S.σ p)).im, -1 / 2⟩ := by
        rw [S.u0_add hunif 2 (by norm_num), mul_left_comm]; congr 1
        rw [I_mul_eq, hre 2 (by norm_num), him 2 (by norm_num)]
        norm_num [hexA, hexB]
      have hVz : (s' : ℂ) * (Complex.I * S.u0 (p + 3)) = S.u0 p * ⟨0, -s'⟩ := by
        rw [S.u0_add hunif 3 (by norm_num), stepRot_pow_three,
          show (⟨0, -s'⟩ : ℂ) = -(s' : ℂ) * Complex.I from Complex.ext (by simp) (by simp)]
        ring
      intro k hk
      interval_cases k
      · rw [add_zero, ey0, hUy, hVy]; simp [wrII, wiII]
      · rw [ez1, hUz, hVz]; simp [wrII, wiII]
      · rw [ey2, hUo _ hyy'.symm hy'z]; simp [wrII, wiII, mk_zero_zero]
      · rw [ez3, hUo _ hyz'.symm hzz'.symm]; simp [wrII, wiII, mk_zero_zero]
      · rw [ey4, hUy, hVy]; simp [wrII, wiII]
      · rw [ez5, hUz, hVz]; simp [wrII, wiII]
    have hXT := S.XT_off hq hqU hp hunif hloc
    have hXp : S.X x q p = Xw (wrII (s7_stepRot (S.σ p)).im) (wiII s') (s7_stepRot (S.σ p)).im 0 := by
      have := (hXT 0 (by norm_num)).1; rwa [add_zero] at this
    have hXp5 := (hXT 5 (by norm_num)).1
    -- `Y` at `p`, `p + 5` and `m`
    have hYp1 : S.Y x q (p - 1) = 0 := by
      have := S.Y_const hq (a := 0) (p - 1) (by omega) (fun l _ h2 =>
        hX0 l (by omega) (by omega) (by omega) (by omega) (by omega))
      rw [zero_add] at this; rw [this, hY0]
    have hYp : S.Y x q p = 1 / 2 := by
      have h := S.Y_succ hq (l := p - 1) (by omega)
      rw [show p - 1 + 1 = p by omega, hYp1, hX0 (p - 1) (by omega) (by omega) (by omega)
        (by omega) (by omega), hXp, hσp (p - 1) le_rfl, zero_add, mul_div_right_comm,
        div_sqrt3 (S.σ_cases p)] at h
      rw [h, ← Yp_caseII hr (s' := s')]; ring
    have hYΩ := S.Y_Omega hq hp (S.σ_cases p) hunif
    have hY5 : S.Y x q (p + 5) = Yv (Xw (wrII (s7_stepRot (S.σ p)).im) (wiII s')
        (s7_stepRot (S.σ p)).im) (s7_stepRot (S.σ p)).im (1 / 2) 5 := by
      rw [hYΩ 5 le_rfl, hYp]
      exact Yv_congr (fun k hk => (hXT k hk).1) _ _ 5 (by norm_num)
    have hY6 : S.Y x q (p + 6) = 0 := by
      have h := S.Y_succ hq (l := p + 5) (by omega)
      rw [hX0 (p + 5 + 1) (by omega) (by omega) (by omega) (by omega) (by omega), add_zero,
        hσp (p + 5) (by omega), mul_div_right_comm, div_sqrt3 (S.σ_cases p), hY5, hXp5] at h
      rw [show p + 6 = p + 5 + 1 by rfl, h]
      exact Ym_caseII hr
    have hYm : S.Y x q S.m = 0 := by
      have := S.Y_const hq (a := p + 6) (S.m - (p + 6)) (by omega) (fun l h1 h2 =>
        hX0 l (by omega) (by omega) (by omega) (by omega) (by omega))
      rw [show p + 6 + (S.m - (p + 6)) = S.m by omega] at this
      rw [this, hY6]
    refine ⟨q, hq, ?_, fun hi => hX0 i (by omega) (by omega) (by omega) (by omega) (by omega),
      hXp, hXp5⟩
    rw [S.Phi_Omega (out := ∅) hq (by rw [hpart, Finset.union_empty]) (Finset.disjoint_empty_right _)
      hpi hpj hp (S.σ_cases p) (fun k h1 _ => hunif k h1 (by omega)) (fun l hl => Or.inl (hcΩ l hl))
      (by ring) (fun l hl => absurd hl (Finset.notMem_empty l)) ?_]
    · rw [S.Gform_off hq hqU hp hunif hloc, hYp, hY0, hYm, S.T_flex hqU (Nat.zero_le _),
        S.s7_anc_zero, S.T0'_flex hqU, S.T_flex hqU le_rfl, S.s7_anc_last, S.Tm'_flex hqU]
      have e1 := sq_inner_twoMotion y z (Complex.I * S.u0 (p + 2)) (Complex.I * S.u0 (p + 3))
        (Complex.I * S.u0 0) hs2
      have e2 := sq_inner_twoMotion y z (Complex.I * S.u0 (p + 2)) (Complex.I * S.u0 (p + 3))
        (Complex.I * S.u0 S.m) hs2
      rw [← hU, ← hU₁] at e1 e2
      have := e1 S.a; have := e1 S.a'; have := e2 S.b; have := e2 S.b'
      linear_combination α * (e1 S.a - e1 S.a') + β * (e2 S.b - e2 S.b')
    · intro l hl hlO
      have hl' := Finset.mem_Ico.1 hl
      by_cases h5 : l = p + 5
      · rw [hX0 (l + 1) (by omega) (by omega) (by omega) (by omega) (by omega), mul_zero]
      · have : l ∉ Ico p (p + 5) := hlO
        rw [hX0 l (by omega) (fun h => this (Finset.mem_Ico.2 ⟨by omega, by omega⟩))
          (fun h => this (Finset.mem_Ico.2 ⟨by omega, by omega⟩))
          (fun h => this (Finset.mem_Ico.2 ⟨by omega, by omega⟩)) h5, zero_mul]
  obtain ⟨q₁, hq₁, e₁, i₁, p₁, j₁⟩ := motion 1 (Or.inl rfl)
  obtain ⟨q₂, hq₂, e₂, i₂, p₂, j₂⟩ := motion (-1) (Or.inr rfl)
  have hG := G_caseII hr
  refine S.exists_ne_zero_of_sub hq₁ hq₂ ?_
  rcases htype with ⟨hi, -⟩ | ⟨hi, hj, hκ1, hc1⟩
  · have : S.Phi i j α β x q₁ - S.Phi i j α β x q₂ = -(S.τ i j * S.σ p) * (-12) := by
      rw [e₁, e₂, i₁ hi, i₂ hi]; linear_combination (-(S.τ i j * S.σ p)) * hG
    rw [this]; exact mul_ne_zero hc0 (by norm_num)
  · have hXX := XX_caseII hr
    have a₁ : S.X x q₁ i = Xw (wrII (s7_stepRot (S.σ p)).im) (wiII 1) (s7_stepRot (S.σ p)).im 0 := by
      rw [hi]; exact p₁
    have a₂ : S.X x q₂ i = Xw (wrII (s7_stepRot (S.σ p)).im) (wiII (-1)) (s7_stepRot (S.σ p)).im 0 := by
      rw [hi]; exact p₂
    have b₁ : S.X x q₁ j = Xw (wrII (s7_stepRot (S.σ p)).im) (wiII 1) (s7_stepRot (S.σ p)).im 5 := by
      rw [hj]; exact j₁
    have b₂ : S.X x q₂ j = Xw (wrII (s7_stepRot (S.σ p)).im) (wiII (-1)) (s7_stepRot (S.σ p)).im 5 := by
      rw [hj]; exact j₂
    have : S.Phi i j α β x q₁ - S.Phi i j α β x q₂ = -8 := by
      rw [e₁, e₂, a₁, a₂, b₁, b₂, hκ1, hc1]; linear_combination hG - 8 / 3 * hXX
    rw [this]; norm_num

end DenseSetting

end FaithfulUnitDistance
