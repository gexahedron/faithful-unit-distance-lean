module

public import FaithfulUnitDistance.DenseWalk.OwnAux3

@[expose] public section

/-!
# Proposition 7.6: positions of the moving anchors, and the form for motions of one pair

* Signs and directions: `σ_eq_one_of_pos` (all steps after the first have one sign), `u0_rel`
  (any two directions differ by a power of `ζ`).
* `anc_eq_of_two`: an anchor of a terminal with two inner positions is saturated and has no
  further inner position.
* `caseI_pos`, `caseI_Phi_eq`: in case (I) of Lemma 7.5 the anchors of `C` are visible only at
  `Ω` and at their terminal, and `Φ_ij` is given by (ds:Phi) for every motion of `C`.
-/

namespace FaithfulUnitDistance

namespace DenseSetting

open SimpleGraph Finset Complex Filter Topology
open scoped InnerProductSpace ComplexConjugate

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
  {ι : Type*} [Fintype ι] (S : DenseSetting G ι)

/-! ### Signs and directions -/

theorem σ_eq_one_of_pos {k : ℕ} (hk : 1 ≤ k) : S.σ k = S.σ 1 := by
  have h : k ≠ 0 := by omega
  simp [σ, denseSign, h]

theorem s7_inner_I_mul_self (z : ℂ) : ⟪z, Complex.I * z⟫_ℝ = 0 := by
  rw [inner_eq_re_im]; simp; ring

theorem stepRot_neg_eq_pow_five {s : ℝ} (hs : s = 1 ∨ s = -1) :
    s7_stepRot (-s) = s7_stepRot s ^ 5 := by
  have h1 := stepRot_neg_mul hs
  have h6 := stepRot_pow_six s
  calc s7_stepRot (-s) = s7_stepRot (-s) * s7_stepRot s ^ 6 := by rw [h6, mul_one]
    _ = (s7_stepRot (-s) * s7_stepRot s) * s7_stepRot s ^ 5 := by ring
    _ = _ := by rw [h1, one_mul]

theorem stepRot_pow_mod (s : ℝ) (n : ℕ) : s7_stepRot s ^ n = s7_stepRot s ^ (n % 6) := by
  conv_lhs => rw [← Nat.div_add_mod n 6, pow_add, pow_mul, stepRot_pow_six, one_pow, one_mul]

theorem u0_from_zero {s : ℝ} (hs : s = 1 ∨ s = -1) (l : ℕ) :
    ∃ k < 6, S.u0 l = S.u0 0 * s7_stepRot s ^ k := by
  induction l with
  | zero => exact ⟨0, by norm_num, by simp⟩
  | succ l ih =>
    obtain ⟨k, -, he⟩ := ih
    have hstep : ∃ n : ℕ, s7_stepRot (S.σ l) = s7_stepRot s ^ n := by
      rcases S.σ_cases l with h | h <;> rcases hs with rfl | rfl
      · exact ⟨1, by rw [h, pow_one]⟩
      · exact ⟨5, by rw [h, ← stepRot_neg_eq_pow_five (Or.inr rfl), neg_neg]⟩
      · exact ⟨5, by rw [h, ← stepRot_neg_eq_pow_five (Or.inl rfl)]⟩
      · exact ⟨1, by rw [h, pow_one]⟩
    obtain ⟨n, hn⟩ := hstep
    refine ⟨(k + n) % 6, Nat.mod_lt _ (by norm_num), ?_⟩
    rw [S.u0_succ', he, hn, mul_assoc, ← pow_add, ← stepRot_pow_mod]

/-- Any two directions of the walk differ by a power of `ζ`. -/
theorem u0_rel {s : ℝ} (hs : s = 1 ∨ s = -1) (l l' : ℕ) :
    ∃ k < 6, S.u0 l' = S.u0 l * s7_stepRot s ^ k := by
  obtain ⟨a, ha, hea⟩ := S.u0_from_zero hs l'
  obtain ⟨b, hb, heb⟩ := S.u0_from_zero hs l
  refine ⟨(a + 6 - b) % 6, Nat.mod_lt _ (by norm_num), ?_⟩
  rw [hea, heb, mul_assoc, ← pow_add, stepRot_pow_mod s (b + _)]
  congr 2
  omega

/-! ### Weights -/

theorem c_interior {i j l : ℕ} (h1 : i < l) (h2 : l < j) :
    S.c i j l = -(S.τ i j / 2) * (S.σ (l - 1) + S.σ l) := by
  have n1 : ¬ l = i := by omega
  have n2 : ¬ l = j := by omega
  simp only [c, weight, n1, n2, h1, h2, and_self, ↓reduceIte]

theorem c_interior' {i j l : ℕ} (h1 : i < l) (h2 : l < j) {s : ℝ} (e1 : S.σ (l - 1) = s)
    (e2 : S.σ l = s) : S.c i j l = -(S.τ i j * s) := by
  rw [S.c_interior h1 h2, e1, e2]; ring

/-! ### Anchors of terminals -/

/-- An anchor of a terminal of `P` with two inner positions `l₁ < l₂` is saturated and has no
further inner position. -/
theorem anc_eq_of_two {y : V} {t : ℕ} (ht : t = 0 ∨ t = S.m) (hy : y ∈ N G S.A (S.s t))
    {l₁ l₂ : ℕ} (h1 : 0 < l₁) (h12 : l₁ < l₂) (h2 : l₂ < S.m) (e1 : S.anc l₁ = y)
    (e2 : S.anc l₂ = y) :
    S.IsSaturated y ∧ ∀ l ≤ S.m, S.anc l = y → l = 0 ∨ l = S.m ∨ l = l₁ ∨ l = l₂ := by
  have hL : ∀ l ∈ ({l₁, l₂} : Finset ℕ), 0 < l ∧ l < S.m ∧ S.anc l = y := by
    intro l hl
    simp only [Finset.mem_insert, Finset.mem_singleton] at hl
    rcases hl with rfl | rfl
    · exact ⟨h1, by omega, e1⟩
    · exact ⟨by omega, h2, e2⟩
  have hc2 : ({l₁, l₂} : Finset ℕ).card = 2 := Finset.card_pair (by omega)
  refine ⟨(S.card_inner_le_two ht hy hL).2 hc2, fun l hl he => ?_⟩
  by_contra hne
  simp only [not_or] at hne
  obtain ⟨n0, nm, n1, n2⟩ := hne
  have hL3 : ∀ l' ∈ ({l, l₁, l₂} : Finset ℕ), 0 < l' ∧ l' < S.m ∧ S.anc l' = y := by
    intro l' hl'
    simp only [Finset.mem_insert, Finset.mem_singleton] at hl'
    rcases hl' with h | h | h <;> subst h
    · exact ⟨by omega, by omega, he⟩
    · exact ⟨h1, by omega, e1⟩
    · exact ⟨by omega, h2, e2⟩
  have hc3 : ({l, l₁, l₂} : Finset ℕ).card = 3 := by
    rw [Finset.card_insert_of_notMem (by simp [n1, n2]), Finset.card_pair (by omega)]
  have := (S.card_inner_le_two ht hy hL3).1
  omega

theorem termPos_cases (hd : Disjoint ({S.a, S.a'} : Finset V) {S.b, S.b'}) {C : Finset V}
    (hC : C = {S.a, S.a'} ∨ C = {S.b, S.b'}) : S.termPos C = 0 ∨ S.termPos C = S.m := by
  rcases hC with rfl | rfl
  · left; exact S.termPos_A
  · right; exact S.termPos_B hd

theorem N_termPos (hd : Disjoint ({S.a, S.a'} : Finset V) {S.b, S.b'}) {C : Finset V}
    (hC : C = {S.a, S.a'} ∨ C = {S.b, S.b'}) : N G S.A (S.s (S.termPos C)) = C := by
  rcases hC with rfl | rfl
  · rw [S.termPos_A, S.N_zero]
  · rw [S.termPos_B hd, S.N_last]

theorem termPos_le (hd : Disjoint ({S.a, S.a'} : Finset V) {S.b, S.b'}) {C : Finset V}
    (hC : C = {S.a, S.a'} ∨ C = {S.b, S.b'}) : S.termPos C ≤ S.m := by
  rcases S.termPos_cases hd hC with h | h <;> omega

theorem occupies_termPos (hd : Disjoint ({S.a, S.a'} : Finset V) {S.b, S.b'}) {C : Finset V}
    (hC : C = {S.a, S.a'} ∨ C = {S.b, S.b'}) {y : V} (hy : y ∈ C) :
    S.Occupies y (S.termPos C) :=
  ⟨S.termPos_le hd hC, by rw [S.N_termPos hd hC]; exact hy⟩

/-- An anchor of `C` at a terminal: the terminal is that of `C`. -/
theorem termPos_of_anc (hd : Disjoint ({S.a, S.a'} : Finset V) {S.b, S.b'}) {C : Finset V}
    (hC : C = {S.a, S.a'} ∨ C = {S.b, S.b'}) {l : ℕ} (hl : l = 0 ∨ l = S.m) (h : S.anc l ∈ C) :
    l = S.termPos C := by
  rcases hl with rfl | rfl
  · rw [S.s7_anc_zero] at h
    rcases hC with rfl | rfl
    · exact S.termPos_A.symm
    · exact absurd h (Finset.disjoint_left.1 hd S.a_mem_A)
  · rw [S.s7_anc_last] at h
    rcases hC with rfl | rfl
    · exact absurd S.b_mem_B (Finset.disjoint_left.1 hd h)
    · exact (S.termPos_B hd).symm

/-! ### Case (I): positions -/

/-- In case (I) an anchor of `C` occupies only its terminal and positions of `Ω`. -/
theorem caseI_pos (hd : Disjoint ({S.a, S.a'} : Finset V) {S.b, S.b'}) {p : ℕ}
    {C : Finset V} (hC : C = {S.a, S.a'} ∨ C = {S.b, S.b'})
    (hsat : ∀ y ∈ C, S.IsSaturated y ∧ ((Icc p (p + 5)).filter (S.Occupies y)).card = 2)
    (hterm : S.termPos C ∉ Icc p (p + 5)) {l : ℕ} (hl : l ≤ S.m) (hlC : S.anc l ∈ C) :
    l = S.termPos C ∨ l ∈ Icc p (p + 5) := by
  obtain ⟨-, hcard⟩ := hsat (S.anc l) hlC
  obtain ⟨l₁, l₂, hne, hfil⟩ := Finset.card_eq_two.1 hcard
  have hmem : ∀ l' ∈ ({l₁, l₂} : Finset ℕ),
      l' ∈ Icc p (p + 5) ∧ 0 < l' ∧ l' < S.m ∧ S.anc l' = S.anc l := by
    intro l' hl'
    rw [← hfil, Finset.mem_filter] at hl'
    obtain ⟨hI, hocc⟩ := hl'
    have hlm := hocc.1
    have h0 : l' ≠ 0 := by
      rintro rfl
      have hyA : S.anc l ∈ ({S.a, S.a'} : Finset V) := by
        rcases S.occupies_zero_iff.1 hocc with h | h <;> simp [h]
      rcases hC with rfl | rfl
      · exact hterm (by rw [S.termPos_A]; exact hI)
      · exact Finset.disjoint_left.1 hd hyA hlC
    have hm : l' ≠ S.m := by
      rintro rfl
      have hyB : S.anc l ∈ ({S.b, S.b'} : Finset V) := by
        rcases S.occupies_last_iff.1 hocc with h | h <;> simp [h]
      rcases hC with rfl | rfl
      · exact Finset.disjoint_left.1 hd hlC hyB
      · exact hterm (by rw [S.termPos_B hd]; exact hI)
    exact ⟨hI, by omega, by omega, ((S.occupies_iff_anc (by omega) (by omega)).1 hocc).symm⟩
  have key : ∀ l₁ l₂ : ℕ, l₁ < l₂ → (∀ l' ∈ ({l₁, l₂} : Finset ℕ),
      l' ∈ Icc p (p + 5) ∧ 0 < l' ∧ l' < S.m ∧ S.anc l' = S.anc l) →
      l = S.termPos C ∨ l ∈ Icc p (p + 5) := by
    intro l₁ l₂ h12 hm'
    obtain ⟨hI1, h01, -, e1⟩ := hm' l₁ (by simp)
    obtain ⟨hI2, -, hm2, e2⟩ := hm' l₂ (by simp)
    obtain ⟨-, hall⟩ := S.anc_eq_of_two (S.termPos_cases hd hC)
      (by rw [S.N_termPos hd hC]; exact hlC) h01 h12 hm2 e1 e2
    rcases hall l hl rfl with h | h | h | h
    · exact Or.inl (S.termPos_of_anc hd hC (Or.inl h) hlC)
    · exact Or.inl (S.termPos_of_anc hd hC (Or.inr h) hlC)
    · exact Or.inr (h ▸ hI1)
    · exact Or.inr (h ▸ hI2)
  rcases lt_or_gt_of_ne hne with h | h
  · exact key l₁ l₂ h hmem
  · exact key l₂ l₁ h (by rw [Finset.pair_comm]; exact hmem)

theorem XT_zero_of {x : ι → ℝ} {q : V → ℂ} (hq : q ∈ flexSpace G (S.p0 x)) {U : V → ℂ}
    (hqU : ∀ v ∈ S.Ao, q v = rot (x S.φ) * U v) {l : ℕ} (hl : l ≤ S.m)
    (h : U (S.anc l) = 0) : S.X x q l = 0 ∧ S.T x q l = 0 := by
  rw [S.X_flex_anc hq hqU hl, S.T_flex hqU hl, h]; simp

/-- **(ds:Phi)** in case (I): the form for any motion of the anchors of `C`. -/
theorem caseI_Phi_eq (hd : Disjoint ({S.a, S.a'} : Finset V) {S.b, S.b'}) {x : ι → ℝ}
    {q : V → ℂ} (hq : q ∈ flexSpace G (S.p0 x)) {U : V → ℂ}
    (hqU : ∀ v ∈ S.Ao, q v = rot (x S.φ) * U v) {C : Finset V}
    (hC : C = {S.a, S.a'} ∨ C = {S.b, S.b'}) (hsupp : ∀ v, v ∉ C → U v = 0)
    {i j p : ℕ} {α β : ℝ} {out : Finset ℕ}
    (hpart : S.partSet i j = Icc p (p + 5) ∪ out) (hdisj : Disjoint (Icc p (p + 5)) out)
    (hpi : i ≤ p) (hpj : p + 5 ≤ j) (hjm : j ≤ S.m)
    (hσ : ∀ k, i ≤ k → k < j → p ≤ k + 1 → k ≤ p + 5 → S.σ k = S.σ p)
    (hsat : ∀ y ∈ C, S.IsSaturated y ∧ ((Icc p (p + 5)).filter (S.Occupies y)).card = 2)
    (hterm : S.termPos C ∉ Icc p (p + 5)) (htermP : S.termPos C ∉ S.partSet i j)
    (hends : ∀ l ∈ Icc p (p + 5), (l = i ∨ l = j) →
      S.c i j l = -(S.τ i j * S.σ p) ∨ S.anc l ∉ C) :
    S.Phi i j α β x q =
      -(S.τ i j * S.σ p) * Gform (fun k => S.X x q (p + k)) (fun k => S.T x q (p + k))
        (s7_stepRot (S.σ p)).im (S.Y x q p) -
      8 / 3 * S.κ i j * S.X x q i * S.X x q j +
      (α * (S.T x q 0 - S.T0' x q) * (S.T x q 0 + S.T0' x q - 2 * S.Y x q 0) +
        β * (S.T x q S.m - S.Tm' x q) * (S.T x q S.m + S.Tm' x q - 2 * S.Y x q S.m)) := by
  have hp : p + 5 ≤ S.m := by omega
  have hpartIcc : ∀ l ∈ S.partSet i j, l ≤ S.m := fun l hl => by
    have := (S.mem_partSet.1 hl).1; omega
  have hzero : ∀ l ≤ S.m, S.anc l ∉ C → S.X x q l = 0 ∧ S.T x q l = 0 := fun l hl h =>
    S.XT_zero_of hq hqU hl (hsupp _ h)
  refine S.Phi_Omega hq hpart hdisj hpi hpj hp (S.σ_cases p)
    (fun k h1 h2 => hσ k (by omega) (by omega) (by omega) (by omega)) ?_ (by ring) ?_ ?_
  · intro l hl
    have hl' := Finset.mem_Icc.1 hl
    by_cases hij : l = i ∨ l = j
    · rcases hends l hl hij with h | h
      · exact Or.inl h
      · exact Or.inr (hzero l (by omega) h)
    · simp only [not_or] at hij
      left
      exact S.c_interior' (by omega) (by omega)
        (hσ (l - 1) (by omega) (by omega) (by omega) (by omega))
        (hσ l (by omega) (by omega) (by omega) (by omega))
  · intro l hl
    have hlP : l ∈ S.partSet i j := by rw [hpart]; exact Finset.mem_union_right _ hl
    refine hzero l (hpartIcc l hlP) (fun hC' => ?_)
    rcases S.caseI_pos hd hC hsat hterm (hpartIcc l hlP) hC' with h | h
    · exact htermP (h ▸ hlP)
    · exact Finset.disjoint_left.1 hdisj h hl
  · intro l hl hlO
    have hl' := Finset.mem_Ico.1 hl
    by_contra hne
    have h1 : S.anc l ∈ C := by
      by_contra h; rw [(hzero l (by omega) h).1, zero_mul] at hne; exact hne rfl
    have h2 : S.anc (l + 1) ∈ C := by
      by_contra h; rw [(hzero (l + 1) (by omega) h).1, mul_zero] at hne; exact hne rfl
    rcases S.caseI_pos hd hC hsat hterm (by omega) h1 with e1 | e1 <;>
      rcases S.caseI_pos hd hC hsat hterm (by omega) h2 with e2 | e2
    · omega
    · have := S.gap_three (S.occupies_termPos hd hC h2) (S.occupies_anc (by omega))
        (by omega : S.termPos C < l + 1)
      omega
    · have := S.gap_three (S.occupies_anc (by omega)) (S.occupies_termPos hd hC h1)
        (by omega : l < S.termPos C)
      omega
    · have := Finset.mem_Icc.1 e1
      have := Finset.mem_Icc.1 e2
      exact hlO (Finset.mem_Ico.2 ⟨by omega, by omega⟩)

end DenseSetting

end FaithfulUnitDistance
