module

public import FaithfulUnitDistance.DenseWalk.OneAnchor
public import FaithfulUnitDistance.DenseWalk.SecondAuxTwo

@[expose] public section

/-!
# Moving two anchors (Section 6.5: Lemma 6.10)

## Lean route

* For a flex `q` with `U_z = 0` for the anchors `z ≠ y, y'`, `X_l` and `T_l` vanish outside the two
  triples `O = {l₁ < l₂ < l₃}`, `O' = {m₁ < m₂ < m₃}`: an anchor occupying a position outside its
  triple would occupy four positions (`mem_occIn_of_triple`). In particular the `α`, `β` terms
  of (30) vanish, and `κ X_i X_j = 0` (`κ = 0` for a coincident pair; for a unit pair `i` or `j`
  lies outside `O ∪ O'` by hypothesis).
* As in the paper, (36) is used with `O ∪ O'` in place of `O`, written along the whole stretch
  from `p₀ = min(l₁, m₁)` (`Y_prefix`): `Y_k = C - (σ/√3)(2 Σ_{p₀ ≤ k' < k} X_{k'} + X_k)`. The sums
  `Σ_{k' < k} X_{k'}` split into the parts from `O` and from `O'`; the parts within one triple give
  its pure part, which vanishes for a forward triple (`triple_pure`, the computation of
  Lemma 6.8 (iii)), and the cross parts together with `Σ_{l ∈ [i, j)} σ_l X_l X_{l+1}` (only pairs
  `(l, l + 1)` with one position in each triple contribute, `next_term`) give the mixed part
  `twoSum` (`two_formula`, the paper's (37)). The term `Σ_{g,h} T_{l_g} X_{m_h}` left over is
  `(Σ_g T_{l_g})(Σ_h X_{m_h}) = 0`.
* The two assertions are then `twoSum_eq_zero` and `twoSum_exists_ne` of
  `DenseWalk.SecondAuxTwo` (see the Lean route there: a finite check by kernel evaluation replaces
  the paper's computation with sixth roots of unity). For the first assertion `y`, `y'` are free
  (each occupies three inner positions), so `exists_motion_two` gives a flex with prescribed
  `U_y = u_{l₁}(X + iT)`, `U_{y'} = u_{m₁}(X' + iT')`.
-/

namespace FaithfulUnitDistance

namespace DenseSetting

open SimpleGraph Finset Complex Filter Topology
open scoped InnerProductSpace ComplexConjugate

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
  {ι : Type*} [Fintype ι] (S : DenseSetting G ι)

/-- Two sets of three integers interleave if `O'` is contained in none of the three sets
`{k | k < l₁ ∨ k > l₃}`, `{k | l₁ < k < l₂}`, `{k | l₂ < k < l₃}`, where `O = {l₁ < l₂ < l₃}`. -/
def Interleave (O O' : Finset ℕ) : Prop :=
  ∃ l₁ l₂ l₃, l₁ < l₂ ∧ l₂ < l₃ ∧ O = {l₁, l₂, l₃} ∧
    ¬ (∀ k ∈ O', k < l₁ ∨ l₃ < k) ∧ ¬ (∀ k ∈ O', l₁ < k ∧ k < l₂) ∧
    ¬ (∀ k ∈ O', l₂ < k ∧ k < l₃)

/-- Two sets of integers are adjacent if some element of one and some element of the other
differ by `1`. -/
def AreAdjacent (O O' : Finset ℕ) : Prop := ∃ r ∈ O, ∃ r' ∈ O', r = r' + 1 ∨ r' = r + 1

/-! ### Auxiliary lemmas -/

theorem sorted_triple_eq {a b c a' b' c' : ℕ} (h1 : a < b) (h2 : b < c) (h1' : a' < b')
    (h2' : b' < c') (h : ({a, b, c} : Finset ℕ) = {a', b', c'}) : a = a' ∧ b = b' ∧ c = c' := by
  have ha : a ∈ ({a', b', c'} : Finset ℕ) := by rw [← h]; simp
  have hb : b ∈ ({a', b', c'} : Finset ℕ) := by rw [← h]; simp
  have hc : c ∈ ({a', b', c'} : Finset ℕ) := by rw [← h]; simp
  simp only [Finset.mem_insert, Finset.mem_singleton] at ha hb hc
  omega

theorem interleave_iff {l₁ l₂ l₃ m₁ m₂ m₃ : ℕ} (h12 : l₁ < l₂) (h23 : l₂ < l₃) {O O' : Finset ℕ}
    (hO : O = {l₁, l₂, l₃}) (hO' : O' = {m₁, m₂, m₃}) :
    Interleave O O' ↔
      ¬ ((m₁ < l₁ ∨ l₃ < m₁) ∧ (m₂ < l₁ ∨ l₃ < m₂) ∧ (m₃ < l₁ ∨ l₃ < m₃)) ∧
        ¬ ((l₁ < m₁ ∧ m₁ < l₂) ∧ (l₁ < m₂ ∧ m₂ < l₂) ∧ (l₁ < m₃ ∧ m₃ < l₂)) ∧
        ¬ ((l₂ < m₁ ∧ m₁ < l₃) ∧ (l₂ < m₂ ∧ m₂ < l₃) ∧ (l₂ < m₃ ∧ m₃ < l₃)) := by
  subst hO hO'
  constructor
  · rintro ⟨a, b, c, hab, hbc, hO2, n1, n2, n3⟩
    obtain ⟨e1, e2, e3⟩ := sorted_triple_eq h12 h23 hab hbc hO2
    subst e1 e2 e3
    simp only [Finset.mem_insert, Finset.mem_singleton, forall_eq_or_imp, forall_eq] at n1 n2 n3
    exact ⟨by omega, by omega, by omega⟩
  · rintro ⟨n1, n2, n3⟩
    refine ⟨l₁, l₂, l₃, h12, h23, rfl, ?_, ?_, ?_⟩ <;>
      simp only [Finset.mem_insert, Finset.mem_singleton, forall_eq_or_imp, forall_eq] <;> omega

theorem adjacent_iff {l₁ l₂ l₃ m₁ m₂ m₃ : ℕ} {O O' : Finset ℕ} (hO : O = {l₁, l₂, l₃})
    (hO' : O' = {m₁, m₂, m₃}) :
    AreAdjacent O O' ↔ AdjS l₁ l₂ l₃ m₁ ∨ AdjS l₁ l₂ l₃ m₂ ∨ AdjS l₁ l₂ l₃ m₃ := by
  subst hO hO'
  unfold AreAdjacent
  constructor
  · rintro ⟨r, hr, r', hr', hrr⟩
    simp only [Finset.mem_insert, Finset.mem_singleton] at hr hr'
    unfold AdjS
    rcases hr with rfl | rfl | rfl <;> rcases hr' with rfl | rfl | rfl <;>
      first
      | exact Or.inl (Or.inl hrr)
      | exact Or.inl (Or.inr (Or.inl hrr))
      | exact Or.inl (Or.inr (Or.inr hrr))
      | exact Or.inr (Or.inl (Or.inl hrr))
      | exact Or.inr (Or.inl (Or.inr (Or.inl hrr)))
      | exact Or.inr (Or.inl (Or.inr (Or.inr hrr)))
      | exact Or.inr (Or.inr (Or.inl hrr))
      | exact Or.inr (Or.inr (Or.inr (Or.inl hrr)))
      | exact Or.inr (Or.inr (Or.inr (Or.inr hrr)))
  · intro h
    unfold AdjS at h
    rcases h with ((h | h | h) | (h | h | h) | (h | h | h))
    · exact ⟨l₁, by simp, m₁, by simp, h⟩
    · exact ⟨l₂, by simp, m₁, by simp, h⟩
    · exact ⟨l₃, by simp, m₁, by simp, h⟩
    · exact ⟨l₁, by simp, m₂, by simp, h⟩
    · exact ⟨l₂, by simp, m₂, by simp, h⟩
    · exact ⟨l₃, by simp, m₂, by simp, h⟩
    · exact ⟨l₁, by simp, m₃, by simp, h⟩
    · exact ⟨l₂, by simp, m₃, by simp, h⟩
    · exact ⟨l₃, by simp, m₃, by simp, h⟩

/-- A sum over `[a, b)` of a function vanishing off `P ⊆ [a, ∞)`. -/
theorem sum_Ico_eq_sum_ite {f : ℕ → ℝ} {a b : ℕ} {P : Finset ℕ} (hsub : ∀ k ∈ P, a ≤ k)
    (h0 : ∀ k, a ≤ k → k < b → k ∉ P → f k = 0) :
    ∑ k ∈ Ico a b, f k = ∑ k ∈ P, if k < b then f k else 0 := by
  apply sum_eq_sum_ite_of_zero (p := fun k => k < b)
  · intro k hk hkb
    exact Finset.mem_Ico.2 ⟨hsub k hk, hkb⟩
  · intro k hk
    exact (Finset.mem_Ico.1 hk).2
  · intro k hk hkP
    exact h0 k (Finset.mem_Ico.1 hk).1 (Finset.mem_Ico.1 hk).2 hkP

/-- An anchor forming a triple occupies no other position. -/
theorem mem_occIn_of_triple {i j : ℕ} {y : V} {e : ℝ}
    (hT : S.FormsTriple (S.occIn (S.partSet i j) y) e) {l : ℕ} (hl : S.Occupies y l) :
    l ∈ S.occIn (S.partSet i j) y := by
  by_contra hn
  obtain ⟨l₁, l₂, l₃, h12, h23, hO, -, -⟩ := hT
  have hc := S.card_le_three_of_occupies (y := y) (O := insert l (S.occIn (S.partSet i j) y))
    (by
      intro k hk
      rw [Finset.mem_insert] at hk
      rcases hk with rfl | hk
      · exact hl
      · exact ((S.mem_occIn_partSet).1 hk).2.2.2)
  rw [Finset.card_insert_of_notMem hn, hO,
    Finset.card_insert_of_notMem (by simp only [Finset.mem_insert, Finset.mem_singleton]; omega),
    Finset.card_pair h23.ne] at hc
  omega

theorem inner_u_mul (x : ι → ℝ) (l : ℕ) (z : ℂ) :
    ⟪S.u x l, S.u x l * z⟫_ℝ = z.re ∧ ⟪Complex.I * S.u x l, S.u x l * z⟫_ℝ = z.im := by
  have hn : (S.u x l).re * (S.u x l).re + (S.u x l).im * (S.u x l).im = 1 := by
    rw [← Complex.normSq_apply, ← Complex.sq_norm, S.norm_u x l, one_pow]
  rw [inner_eq_re, inner_I_eq_im]
  simp only [Complex.mul_re, Complex.mul_im, Complex.conj_re, Complex.conj_im]
  constructor
  · linear_combination z.re * hn
  · linear_combination z.im * hn

/-- Coordinates at two positions with the same anchor, a third of a turn apart. -/
theorem triple_step (x : ι → ℝ) {q : V → ℂ} (hq : q ∈ flexSpace G (S.p0 x)) {l l' : ℕ}
    (hl : l ≤ S.m) (hl' : l' ≤ S.m) (ha : S.anc l' = S.anc l) {e : ℝ} (he : e = 1 ∨ e = -1)
    (hu : S.u0 l' = rot (e * (2 * Real.pi / 3)) * S.u0 l) :
    S.X x q l' = rotX e (S.X x q l) (S.T x q l) ∧ S.T x q l' = rotT e (S.X x q l) (S.T x q l) := by
  obtain ⟨hρre, hρim⟩ := rot_third he
  have hu' : S.u x l' = S.u x l * rot (e * (2 * Real.pi / 3)) := by
    simp only [DenseSetting.u]; rw [hu]; ring
  rw [S.flex_spoke x hq hl' (S.anc_mem_N hl'), S.flex_spoke x hq hl (S.anc_mem_N hl)]
  unfold T
  rw [ha, hu', inner_mul_right_eq, inner_I_mul_right_eq, hρre, hρim]
  unfold rotX rotT
  constructor <;> ring

/-- The coordinates along a triple. -/
theorem triple_vals {i j : ℕ} (hjm : j ≤ S.m) {y : V} (hy : y ∉ S.AP) {l₁ l₂ l₃ : ℕ}
    (hlO : S.occIn (S.partSet i j) y = {l₁, l₂, l₃})
    (hu2 : S.u0 l₂ = rot (S.pairSign i j * (2 * Real.pi / 3)) * S.u0 l₁)
    (hu3 : S.u0 l₃ = rot (S.pairSign i j * (2 * Real.pi / 3)) * S.u0 l₂) (x : ι → ℝ)
    {q : V → ℂ} (hq : q ∈ flexSpace G (S.p0 x)) :
    (S.X x q l₂ = rotX (S.pairSign i j) (S.X x q l₁) (S.T x q l₁) ∧
      S.T x q l₂ = rotT (S.pairSign i j) (S.X x q l₁) (S.T x q l₁)) ∧
    (S.X x q l₃ = rotX (S.pairSign i j) (S.X x q l₂) (S.T x q l₂) ∧
      S.T x q l₃ = rotT (S.pairSign i j) (S.X x q l₂) (S.T x q l₂)) := by
  have mem : ∀ k, k = l₁ ∨ k = l₂ ∨ k = l₃ → k ≤ S.m ∧ S.anc k = y := by
    intro k hk
    have hk' : k ∈ S.occIn (S.partSet i j) y := by
      rw [hlO]; simp only [Finset.mem_insert, Finset.mem_singleton]; exact hk
    obtain ⟨-, h2, -, h4⟩ := (S.mem_occIn_partSet).1 hk'
    exact ⟨h2.trans hjm, S.anc_eq_of_occupies hy h4⟩
  obtain ⟨b1, a1⟩ := mem l₁ (Or.inl rfl)
  obtain ⟨b2, a2⟩ := mem l₂ (Or.inr (Or.inl rfl))
  obtain ⟨b3, a3⟩ := mem l₃ (Or.inr (Or.inr rfl))
  exact ⟨S.triple_step x hq b1 b2 (a2.trans a1.symm) (S.pairSign_cases i j) hu2,
    S.triple_step x hq b2 b3 (a3.trans a2.symm) (S.pairSign_cases i j) hu3⟩

/-- `Y` along a stretch of the pair: (36), summed from `p`. -/
theorem Y_prefix {i j : ℕ} (hij : i + 2 ≤ j) (hj : j ≤ S.m) (x : ι → ℝ) {q : V → ℂ}
    (hq : q ∈ flexSpace G (S.p0 x)) {p : ℕ} (hip : i ≤ p) (hp0 : p ≠ 0) (n : ℕ)
    (hn : p + n ≤ j) :
    S.Y x q (p + n) = S.Y x q p + S.pairSign i j * Real.sqrt 3 / 3 * S.X x q p -
      S.pairSign i j * Real.sqrt 3 / 3 *
        (2 * ∑ k ∈ Ico p (p + n), S.X x q k + S.X x q (p + n)) := by
  induction n with
  | zero =>
    simp only [Nat.add_zero, Finset.Ico_self, Finset.sum_empty]
    ring
  | succ n ih =>
    have ih' := ih (by omega)
    have hf := S.flex_path x hq (l := p + n) (by omega)
    rw [S.sign_eq hij hj (k := p + n) (by omega) (by omega) (by omega)] at hf
    have hσ := S.pairSign_sq i j
    have hr := sqrt3_sq
    rw [show p + (n + 1) = p + n + 1 by omega, Finset.sum_Ico_succ_top (by omega : p ≤ p + n)]
    linear_combination ih' + (S.pairSign i j * Real.sqrt 3 / 3) * hf -
      ((S.Y x q (p + n + 1) - S.Y x q (p + n)) * S.pairSign i j ^ 2 / 3) * hr -
      (S.Y x q (p + n + 1) - S.Y x q (p + n)) * hσ

/-- The product `σ_l X_l X_{l+1}` for `l` in one triple: only a position of the other triple can
follow `l`. -/
theorem next_term {i j : ℕ} (hij : i + 2 ≤ j) (hj : j ≤ S.m) (x : ι → ℝ) {q : V → ℂ}
    {O O' : Finset ℕ} (hz : ∀ k, k ≤ S.m → k ∉ O → k ∉ O' → S.X x q k = 0) {l : ℕ}
    (hil : i ≤ l) (hlj : l ≤ j) (hl0 : l ≠ 0) (hnext : l + 1 ∉ O) {m₁ m₂ m₃ : ℕ}
    (hm12 : m₁ < m₂) (hm23 : m₂ < m₃) (hO' : O' = {m₁, m₂, m₃}) (hm3 : m₃ ≤ j) :
    (if l < j then S.σ l * S.X x q l * S.X x q (l + 1) else 0) =
      S.pairSign i j * S.X x q l * (indR (l + 1 = m₁) * S.X x q m₁ +
        indR (l + 1 = m₂) * S.X x q m₂ + indR (l + 1 = m₃) * S.X x q m₃) := by
  by_cases hlt : l < j
  · rw [ite_eq_left hlt, S.sign_eq hij hj hil hlt hl0,
      decomp3 (S.X x q) (k := l + 1) hm12 hm23 (fun h1 h2 h3 => hz _ (by omega) hnext (by
        rw [hO']; simp only [Finset.mem_insert, Finset.mem_singleton]; omega))]
  · rw [ite_eq_right hlt, indR_neg (show ¬ l + 1 = m₁ by omega),
      indR_neg (show ¬ l + 1 = m₂ by omega), indR_neg (show ¬ l + 1 = m₃ by omega)]
    ring

/-- `Φ_ij` for a flex moving only the anchors `y`, `y'` of two forward triples: `c` times the mixed
part (37). -/
theorem two_formula {i j : ℕ} {α β : ℝ} (h : S.DegenPair i j α β) {y y' : V} (hne : y ≠ y')
    (hy : y ∉ S.AP) (hy' : y' ∉ S.AP) {l₁ l₂ l₃ m₁ m₂ m₃ : ℕ}
    (h12 : l₁ < l₂) (h23 : l₂ < l₃) (hlO : S.occIn (S.partSet i j) y = {l₁, l₂, l₃})
    (hu2 : S.u0 l₂ = rot (S.pairSign i j * (2 * Real.pi / 3)) * S.u0 l₁)
    (hu3 : S.u0 l₃ = rot (S.pairSign i j * (2 * Real.pi / 3)) * S.u0 l₂)
    (hm12 : m₁ < m₂) (hm23 : m₂ < m₃) (hmO : S.occIn (S.partSet i j) y' = {m₁, m₂, m₃})
    (hv2 : S.u0 m₂ = rot (S.pairSign i j * (2 * Real.pi / 3)) * S.u0 m₁)
    (hv3 : S.u0 m₃ = rot (S.pairSign i j * (2 * Real.pi / 3)) * S.u0 m₂)
    (hc : S.IsCoincident i j →
      i ∉ S.occIn (S.partSet i j) y ∪ S.occIn (S.partSet i j) y' ∧
        j ∉ S.occIn (S.partSet i j) y ∪ S.occIn (S.partSet i j) y')
    (hu : S.IsUnitPair i j →
      ¬ (i ∈ S.occIn (S.partSet i j) y ∪ S.occIn (S.partSet i j) y' ∧
        j ∈ S.occIn (S.partSet i j) y ∪ S.occIn (S.partSet i j) y'))
    (x : ι → ℝ) {q : V → ℂ} (hq : q ∈ flexSpace G (S.p0 x))
    (hrest : ∀ z ∈ S.Ao, z ≠ y → z ≠ y' → q z = 0) :
    S.Phi i j α β x q = -(S.τ i j * S.pairSign i j) *
      twoSum (S.pairSign i j) l₁ l₂ l₃ m₁ m₂ m₃ (S.X x q l₁) (S.T x q l₁) (S.X x q l₂)
        (S.T x q l₂) (S.X x q l₃) (S.T x q l₃) (S.X x q m₁) (S.T x q m₁) (S.X x q m₂)
        (S.T x q m₂) (S.X x q m₃) (S.T x q m₃) := by
  have hij := h.two_le
  have hjm := h.le_m
  have hσ2 := S.pairSign_sq i j
  have hOt : S.FormsTriple (S.occIn (S.partSet i j) y) (S.pairSign i j) :=
    ⟨l₁, l₂, l₃, h12, h23, hlO, hu2, hu3⟩
  have hOt' : S.FormsTriple (S.occIn (S.partSet i j) y') (S.pairSign i j) :=
    ⟨m₁, m₂, m₃, hm12, hm23, hmO, hv2, hv3⟩
  have mem : ∀ k, k ∈ S.occIn (S.partSet i j) y ↔ k = l₁ ∨ k = l₂ ∨ k = l₃ := by
    intro k; rw [hlO]; simp only [Finset.mem_insert, Finset.mem_singleton]
  have mem' : ∀ k, k ∈ S.occIn (S.partSet i j) y' ↔ k = m₁ ∨ k = m₂ ∨ k = m₃ := by
    intro k; rw [hmO]; simp only [Finset.mem_insert, Finset.mem_singleton]
  have prop : ∀ k ∈ S.occIn (S.partSet i j) y,
      i ≤ k ∧ k ≤ j ∧ k ≠ 0 ∧ S.Occupies y k ∧ S.anc k = y := by
    intro k hk
    obtain ⟨h1, h2, -, h4⟩ := (S.mem_occIn_partSet).1 hk
    exact ⟨h1, h2, fun h0 => S.not_occupies_zero hy (h0 ▸ h4), h4, S.anc_eq_of_occupies hy h4⟩
  have prop' : ∀ k ∈ S.occIn (S.partSet i j) y',
      i ≤ k ∧ k ≤ j ∧ k ≠ 0 ∧ S.Occupies y' k ∧ S.anc k = y' := by
    intro k hk
    obtain ⟨h1, h2, -, h4⟩ := (S.mem_occIn_partSet).1 hk
    exact ⟨h1, h2, fun h0 => S.not_occupies_zero hy' (h0 ▸ h4), h4, S.anc_eq_of_occupies hy' h4⟩
  have mem1 := (mem l₁).2 (Or.inl rfl)
  have mem2 := (mem l₂).2 (Or.inr (Or.inl rfl))
  have mem3 := (mem l₃).2 (Or.inr (Or.inr rfl))
  have mem1' := (mem' m₁).2 (Or.inl rfl)
  have mem2' := (mem' m₂).2 (Or.inr (Or.inl rfl))
  have mem3' := (mem' m₃).2 (Or.inr (Or.inr rfl))
  obtain ⟨hi1, hj1, hz1, ho1, ha1⟩ := prop l₁ mem1
  obtain ⟨hi2, hj2, hz2, ho2, ha2⟩ := prop l₂ mem2
  obtain ⟨hi3, hj3, hz3, ho3, ha3⟩ := prop l₃ mem3
  obtain ⟨hi1', hj1', hz1', ho1', ha1'⟩ := prop' m₁ mem1'
  obtain ⟨hi2', hj2', hz2', ho2', ha2'⟩ := prop' m₂ mem2'
  obtain ⟨hi3', hj3', hz3', ho3', ha3'⟩ := prop' m₃ mem3'
  have hlm : ∀ a b, S.anc a = y → S.anc b = y' → a ≠ b := fun a b ha hb e =>
    hne (by rw [← ha, ← hb, e])
  have hdisj : Disjoint (S.occIn (S.partSet i j) y) (S.occIn (S.partSet i j) y') :=
    Finset.disjoint_left.2 fun k hk hk' =>
      hlm k k (prop k hk).2.2.2.2 (prop' k hk').2.2.2.2 rfl
  -- `X` and `T` vanish off the two triples
  have hz : ∀ k, k ≤ S.m → k ∉ S.occIn (S.partSet i j) y → k ∉ S.occIn (S.partSet i j) y' →
      S.X x q k = 0 ∧ S.T x q k = 0 := by
    intro k hk hkO hkO'
    have hy1 : S.anc k ≠ y := fun h' => hkO (S.mem_occIn_of_triple hOt (S.occupies_of_anc hk h'))
    have hy2 : S.anc k ≠ y' := fun h' =>
      hkO' (S.mem_occIn_of_triple hOt' (S.occupies_of_anc hk h'))
    have h0 : q (S.anc k) = 0 := hrest _ (S.anc_mem_Ao hk) hy1 hy2
    refine ⟨?_, ?_⟩
    · rw [S.flex_spoke x hq hk (S.anc_mem_N hk), h0, inner_zero_right]
    · unfold T; rw [h0, inner_zero_right]
  have hzX : ∀ k, k ≤ S.m → k ∉ S.occIn (S.partSet i j) y → k ∉ S.occIn (S.partSet i j) y' →
      S.X x q k = 0 := fun k a b c => (hz k a b c).1
  have hzX' : ∀ k, k ≤ S.m → k ∉ S.occIn (S.partSet i j) y' → k ∉ S.occIn (S.partSet i j) y →
      S.X x q k = 0 := fun k a b c => (hz k a c b).1
  -- the `α`, `β` terms
  obtain ⟨hya, hya', hyb, hyb'⟩ := S.not_mem_AP hy
  obtain ⟨hy'a, hy'a', hy'b, hy'b'⟩ := S.not_mem_AP hy'
  have hT0 : S.T x q 0 = 0 := by
    unfold T; rw [S.anc_zero, hrest _ S.so_a_mem_Ao (Ne.symm hya) (Ne.symm hy'a), inner_zero_right]
  have hT0' : S.T0' x q = 0 := by
    unfold T0'; rw [hrest _ S.so_a'_mem_Ao (Ne.symm hya') (Ne.symm hy'a'), inner_zero_right]
  have hTm : S.T x q S.m = 0 := by
    unfold T; rw [S.anc_last, hrest _ S.so_b_mem_Ao (Ne.symm hyb) (Ne.symm hy'b), inner_zero_right]
  have hTm' : S.Tm' x q = 0 := by
    unfold Tm'; rw [hrest _ S.so_b'_mem_Ao (Ne.symm hyb') (Ne.symm hy'b'), inner_zero_right]
  -- `κ X_i X_j`
  have hκ : S.κ i j * S.X x q i * S.X x q j = 0 := by
    rcases h.kind with hu1 | hco
    · by_cases hiP : i ∈ S.occIn (S.partSet i j) y ∪ S.occIn (S.partSet i j) y'
      · by_cases hjP : j ∈ S.occIn (S.partSet i j) y ∪ S.occIn (S.partSet i j) y'
        · exact (hu hu1 ⟨hiP, hjP⟩).elim
        · rw [Finset.mem_union, not_or] at hjP
          rw [hzX j hjm hjP.1 hjP.2, mul_zero]
      · rw [Finset.mem_union, not_or] at hiP
        rw [hzX i (by omega) hiP.1 hiP.2, mul_zero, zero_mul]
    · rw [S.so_κ_of_coincident hco, zero_mul, zero_mul]
  -- the weights
  have hcy : S.IsCoincident i j → ¬ S.Occupies y i ∧ ¬ S.Occupies y j := fun hco => by
    obtain ⟨h1, h2⟩ := hc hco
    exact ⟨fun ho => h1 (Finset.mem_union_left _ (S.mem_occIn_of_triple hOt ho)),
      fun ho => h2 (Finset.mem_union_left _ (S.mem_occIn_of_triple hOt ho))⟩
  have hcy' : S.IsCoincident i j → ¬ S.Occupies y' i ∧ ¬ S.Occupies y' j := fun hco => by
    obtain ⟨h1, h2⟩ := hc hco
    exact ⟨fun ho => h1 (Finset.mem_union_right _ (S.mem_occIn_of_triple hOt' ho)),
      fun ho => h2 (Finset.mem_union_right _ (S.mem_occIn_of_triple hOt' ho))⟩
  obtain ⟨hw, -⟩ := S.occ_props h hy hcy
  obtain ⟨hw', -⟩ := S.occ_props h hy' hcy'
  -- the sum over `[i, j]` reduces to the two triples
  have hred : ∑ l ∈ Icc i j, S.c i j l *
        (S.X x q l ^ 2 / 3 + 2 * S.Y x q l * S.T x q l - S.T x q l ^ 2) =
      ∑ l ∈ S.occIn (S.partSet i j) y ∪ S.occIn (S.partSet i j) y', S.c i j l *
        (S.X x q l ^ 2 / 3 + 2 * S.Y x q l * S.T x q l - S.T x q l ^ 2) := by
    symm
    apply Finset.sum_subset
    · intro k hk
      rcases Finset.mem_union.1 hk with hk | hk
      · exact Finset.mem_Icc.2 ⟨(prop k hk).1, (prop k hk).2.1⟩
      · exact Finset.mem_Icc.2 ⟨(prop' k hk).1, (prop' k hk).2.1⟩
    · intro k hk hkn
      rw [Finset.mem_union, not_or] at hkn
      have hk' := Finset.mem_Icc.1 hk
      obtain ⟨e1, e2⟩ := hz k (by omega) hkn.1 hkn.2
      rw [e1, e2]; ring
  have hsubN : ∀ k ∈ S.occIn (S.partSet i j) y ∪ S.occIn (S.partSet i j) y', i ≤ k := by
    intro k hk
    rcases Finset.mem_union.1 hk with hk | hk
    · exact (prop k hk).1
    · exact (prop' k hk).1
  have hzN : ∀ k, i ≤ k → k < j →
      k ∉ S.occIn (S.partSet i j) y ∪ S.occIn (S.partSet i j) y' →
        S.σ k * S.X x q k * S.X x q (k + 1) = 0 := by
    intro k h1 h2 hk
    rw [Finset.mem_union, not_or] at hk
    rw [hzX k (by omega) hk.1 hk.2]; ring
  have hnext : ∀ k ∈ S.occIn (S.partSet i j) y, k + 1 ∉ S.occIn (S.partSet i j) y := by
    intro k hk hk1
    have := S.gap_three (prop k hk).2.2.2.1 (prop _ hk1).2.2.2.1 (Nat.lt_succ_self k)
    omega
  have hnext' : ∀ k ∈ S.occIn (S.partSet i j) y', k + 1 ∉ S.occIn (S.partSet i j) y' := by
    intro k hk hk1
    have := S.gap_three (prop' k hk).2.2.2.1 (prop' _ hk1).2.2.2.1 (Nat.lt_succ_self k)
    omega
  have hn1 := S.next_term hij hjm x hzX hi1 hj1 hz1 (hnext l₁ mem1) hm12 hm23 hmO hj3'
  have hn2 := S.next_term hij hjm x hzX hi2 hj2 hz2 (hnext l₂ mem2) hm12 hm23 hmO hj3'
  have hn3 := S.next_term hij hjm x hzX hi3 hj3 hz3 (hnext l₃ mem3) hm12 hm23 hmO hj3'
  have hn1' := S.next_term hij hjm x hzX' hi1' hj1' hz1' (hnext' m₁ mem1') h12 h23 hlO hj3
  have hn2' := S.next_term hij hjm x hzX' hi2' hj2' hz2' (hnext' m₂ mem2') h12 h23 hlO hj3
  have hn3' := S.next_term hij hjm x hzX' hi3' hj3' hz3' (hnext' m₃ mem3') h12 h23 hlO hj3
  -- `Y` from `p₀ = min l₁ m₁`
  have hp0i : i ≤ min l₁ m₁ := by omega
  have hp00 : min l₁ m₁ ≠ 0 := by omega
  have hYk : ∀ k, min l₁ m₁ ≤ k → k ≤ j → S.Y x q k = S.Y x q (min l₁ m₁) +
      S.pairSign i j * Real.sqrt 3 / 3 * S.X x q (min l₁ m₁) -
      S.pairSign i j * Real.sqrt 3 / 3 *
        (2 * ((∑ k' ∈ ({l₁, l₂, l₃} : Finset ℕ), if k' < k then S.X x q k' else 0) +
          (∑ k' ∈ ({m₁, m₂, m₃} : Finset ℕ), if k' < k then S.X x q k' else 0)) +
          S.X x q k) := by
    intro k hk1 hk2
    have e := S.Y_prefix hij hjm x hq hp0i hp00 (k - min l₁ m₁) (by omega)
    rw [show min l₁ m₁ + (k - min l₁ m₁) = k by omega] at e
    have hsubP : ∀ k' ∈ S.occIn (S.partSet i j) y ∪ S.occIn (S.partSet i j) y',
        min l₁ m₁ ≤ k' := by
      intro k' hk'
      rcases Finset.mem_union.1 hk' with hk' | hk'
      · rcases (mem k').1 hk' with rfl | rfl | rfl <;> omega
      · rcases (mem' k').1 hk' with rfl | rfl | rfl <;> omega
    have hzP : ∀ k', min l₁ m₁ ≤ k' → k' < k →
        k' ∉ S.occIn (S.partSet i j) y ∪ S.occIn (S.partSet i j) y' → S.X x q k' = 0 := by
      intro k' h1 h2 hk'
      rw [Finset.mem_union, not_or] at hk'
      exact hzX k' (by omega) hk'.1 hk'.2
    rw [e, sum_Ico_eq_sum_ite hsubP hzP, Finset.sum_union hdisj, hlO, hmO]
  have hY1 := hYk l₁ (by omega) hj1
  rw [(prefix3 (S.X x q) h12 h23).1, cross3 (S.X x q) hm12 hm23] at hY1
  have hY2 := hYk l₂ (by omega) hj2
  rw [(prefix3 (S.X x q) h12 h23).2.1, cross3 (S.X x q) hm12 hm23] at hY2
  have hY3 := hYk l₃ (by omega) hj3
  rw [(prefix3 (S.X x q) h12 h23).2.2, cross3 (S.X x q) hm12 hm23] at hY3
  have hZ1 := hYk m₁ (by omega) hj1'
  rw [cross3 (S.X x q) h12 h23, (prefix3 (S.X x q) hm12 hm23).1] at hZ1
  have hZ2 := hYk m₂ (by omega) hj2'
  rw [cross3 (S.X x q) h12 h23, (prefix3 (S.X x q) hm12 hm23).2.1] at hZ2
  have hZ3 := hYk m₃ (by omega) hj3'
  rw [cross3 (S.X x q) h12 h23, (prefix3 (S.X x q) hm12 hm23).2.2] at hZ3
  -- the pure parts
  obtain ⟨⟨t2X, t2T⟩, ⟨t3X, t3T⟩⟩ := S.triple_vals hjm hy hlO hu2 hu3 x hq
  obtain ⟨⟨s2X, s2T⟩, ⟨s3X, s3T⟩⟩ := S.triple_vals hjm hy' hmO hv2 hv3 x hq
  have hp := triple_pure (S.pairSign i j) _ _ _ _ _ _ hσ2 t2X t2T t3X t3T
  have hp' := triple_pure (S.pairSign i j) _ _ _ _ _ _ hσ2 s2X s2T s3X s3T
  have e11 := indR_lt_add (hlm l₁ m₁ ha1 ha1')
  have e12 := indR_lt_add (hlm l₁ m₂ ha1 ha2')
  have e13 := indR_lt_add (hlm l₁ m₃ ha1 ha3')
  have e21 := indR_lt_add (hlm l₂ m₁ ha2 ha1')
  have e22 := indR_lt_add (hlm l₂ m₂ ha2 ha2')
  have e23 := indR_lt_add (hlm l₂ m₃ ha2 ha3')
  have e31 := indR_lt_add (hlm l₃ m₁ ha3 ha1')
  have e32 := indR_lt_add (hlm l₃ m₂ ha3 ha2')
  have e33 := indR_lt_add (hlm l₃ m₃ ha3 ha3')
  have hPhi : S.Phi i j α β x q = (∑ l ∈ Icc i j, S.c i j l *
        (S.X x q l ^ 2 / 3 + 2 * S.Y x q l * S.T x q l - S.T x q l ^ 2)) +
      8 / 3 * (S.τ i j * ∑ l ∈ Ico i j, S.σ l * S.X x q l * S.X x q (l + 1) -
        S.κ i j * S.X x q i * S.X x q j) +
      α * (S.T x q 0 - S.T0' x q) * (S.T x q 0 + S.T0' x q - 2 * S.Y x q 0) +
      β * (S.T x q S.m - S.Tm' x q) * (S.T x q S.m + S.Tm' x q - 2 * S.Y x q S.m) := rfl
  rw [hPhi, hred, hκ, hT0, hT0', hTm, hTm', sum_Ico_eq_sum_ite hsubN hzN,
    Finset.sum_union hdisj, Finset.sum_union hdisj, hlO, hmO, sum_triple _ h12 h23,
    sum_triple _ hm12 hm23, sum_triple _ h12 h23, sum_triple _ hm12 hm23,
    hw l₁ mem1, hw l₂ mem2, hw l₃ mem3, hw' m₁ mem1', hw' m₂ mem2', hw' m₃ mem3',
    hn1, hn2, hn3, hn1', hn2', hn3']
  unfold twoSum pairTermR
  linear_combination
    (2 * (-(S.τ i j * S.pairSign i j)) * S.T x q l₁) * hY1 +
    (2 * (-(S.τ i j * S.pairSign i j)) * S.T x q l₂) * hY2 +
    (2 * (-(S.τ i j * S.pairSign i j)) * S.T x q l₃) * hY3 +
    (2 * (-(S.τ i j * S.pairSign i j)) * S.T x q m₁) * hZ1 +
    (2 * (-(S.τ i j * S.pairSign i j)) * S.T x q m₂) * hZ2 +
    (2 * (-(S.τ i j * S.pairSign i j)) * S.T x q m₃) * hZ3 +
    (-(S.τ i j * S.pairSign i j)) * hp.1 + (-(S.τ i j * S.pairSign i j)) * hp'.1 +
    (2 * (-(S.τ i j * S.pairSign i j)) * (S.Y x q (min l₁ m₁) +
      S.pairSign i j * Real.sqrt 3 / 3 * S.X x q (min l₁ m₁))) * (hp.2.2 + hp'.2.2) -
    (4 * (-(S.τ i j * S.pairSign i j)) * (S.pairSign i j * Real.sqrt 3 / 3)) *
      (S.T x q l₁ * S.X x q m₁ * e11 + S.T x q l₁ * S.X x q m₂ * e12 +
        S.T x q l₁ * S.X x q m₃ * e13 + S.T x q l₂ * S.X x q m₁ * e21 +
        S.T x q l₂ * S.X x q m₂ * e22 + S.T x q l₂ * S.X x q m₃ * e23 +
        S.T x q l₃ * S.X x q m₁ * e31 + S.T x q l₃ * S.X x q m₂ * e32 +
        S.T x q l₃ * S.X x q m₃ * e33 + (S.X x q m₁ + S.X x q m₂ + S.X x q m₃) * hp.2.2)

/-- **Lemma 6.10**, first assertion: if the forward triples `O`, `O'` of two anchors `y ≠ y'`
outside `A_P` interleave or are adjacent, then for generic parameters `Φ_ij` is non-zero for some
flex moving only `y` and `y'`. -/
theorem twoAnchors_nonzero {i j : ℕ} {α β : ℝ} (h : S.DegenPair i j α β) {y y' : V}
    (hne : y ≠ y') (hy : y ∉ S.AP) (hy' : y' ∉ S.AP)
    (hO : S.FormsTriple (S.occIn (S.partSet i j) y) (S.pairSign i j))
    (hO' : S.FormsTriple (S.occIn (S.partSet i j) y') (S.pairSign i j))
    (hc : S.IsCoincident i j →
      i ∉ S.occIn (S.partSet i j) y ∪ S.occIn (S.partSet i j) y' ∧
        j ∉ S.occIn (S.partSet i j) y ∪ S.occIn (S.partSet i j) y')
    (hu : S.IsUnitPair i j →
      ¬ (i ∈ S.occIn (S.partSet i j) y ∪ S.occIn (S.partSet i j) y' ∧
        j ∈ S.occIn (S.partSet i j) y ∪ S.occIn (S.partSet i j) y'))
    (hIA : Interleave (S.occIn (S.partSet i j) y) (S.occIn (S.partSet i j) y') ∨
      AreAdjacent (S.occIn (S.partSet i j) y) (S.occIn (S.partSet i j) y')) :
    Generic (fun x => ∃ q ∈ flexSpace G (S.p0 x), S.Phi i j α β x q ≠ 0 ∧
      ∀ z ∈ S.Ao, z ≠ y → z ≠ y' → q z = 0) := by
  have hij := h.two_le
  have hjm := h.le_m
  obtain ⟨l₁, l₂, l₃, h12, h23, hlO, hu2, hu3⟩ := hO
  obtain ⟨m₁, m₂, m₃, hm12, hm23, hmO, hv2, hv3⟩ := hO'
  have prop : ∀ {z : V} (hz : z ∉ S.AP) (k : ℕ), k ∈ S.occIn (S.partSet i j) z →
      k ≤ j ∧ S.Occupies z k ∧ S.anc k = z := by
    intro z hz k hk
    obtain ⟨-, h2, -, h4⟩ := (S.mem_occIn_partSet).1 hk
    exact ⟨h2, h4, S.anc_eq_of_occupies hz h4⟩
  have mem1 : l₁ ∈ S.occIn (S.partSet i j) y := by rw [hlO]; simp
  have mem2 : l₂ ∈ S.occIn (S.partSet i j) y := by rw [hlO]; simp
  have mem3 : l₃ ∈ S.occIn (S.partSet i j) y := by rw [hlO]; simp
  have mem1' : m₁ ∈ S.occIn (S.partSet i j) y' := by rw [hmO]; simp
  have mem2' : m₂ ∈ S.occIn (S.partSet i j) y' := by rw [hmO]; simp
  have mem3' : m₃ ∈ S.occIn (S.partSet i j) y' := by rw [hmO]; simp
  obtain ⟨hj1, ho1, ha1⟩ := prop hy l₁ mem1
  obtain ⟨hj2, ho2, ha2⟩ := prop hy l₂ mem2
  obtain ⟨hj3, ho3, ha3⟩ := prop hy l₃ mem3
  obtain ⟨hj1', ho1', ha1'⟩ := prop hy' m₁ mem1'
  obtain ⟨hj2', ho2', ha2'⟩ := prop hy' m₂ mem2'
  obtain ⟨hj3', ho3', ha3'⟩ := prop hy' m₃ mem3'
  have hl1 : 0 < l₁ := Nat.pos_of_ne_zero fun h0 => S.not_occupies_zero hy (h0 ▸ ho1)
  have hm1 : 0 < m₁ := Nat.pos_of_ne_zero fun h0 => S.not_occupies_zero hy' (h0 ▸ ho1')
  have hl3 : l₃ < S.m := lt_of_le_of_ne (hj3.trans hjm) fun h0 =>
    S.not_occupies_last hy (h0 ▸ ho3)
  have hm3 : m₃ < S.m := lt_of_le_of_ne (hj3'.trans hjm) fun h0 =>
    S.not_occupies_last hy' (h0 ▸ ho3')
  have hfy := S.isFree_of_three h12 h23 hl1 hl3 ho1 ho2 ho3
  have hfy' := S.isFree_of_three hm12 hm23 hm1 hm3 ho1' ho2' ho3'
  have hyAo := S.mem_Ao_of_occupies ho1
  have hy'Ao := S.mem_Ao_of_occupies ho1'
  have g12 := S.gap_three ho1 ho2 h12
  have g23 := S.gap_three ho2 ho3 h23
  have g12' := S.gap_three ho1' ho2' hm12
  have g23' := S.gap_three ho2' ho3' hm23
  have hlm : ∀ a b, S.anc a = y → S.anc b = y' → b ≠ a := fun a b ha hb e =>
    hne (by rw [← ha, ← hb, e])
  have hIA' := hIA
  rw [interleave_iff h12 h23 hlO hmO, adjacent_iff hlO hmO] at hIA'
  obtain ⟨X0, T0, X0', T0', hne0⟩ := twoSum_exists_ne (S.pairSign i j) (S.pairSign_cases i j)
    g12 g23 g12' g23'
    ⟨hlm _ _ ha1 ha1', hlm _ _ ha2 ha1', hlm _ _ ha3 ha1'⟩
    ⟨hlm _ _ ha1 ha2', hlm _ _ ha2 ha2', hlm _ _ ha3 ha2'⟩
    ⟨hlm _ _ ha1 ha3', hlm _ _ ha2 ha3', hlm _ _ ha3 ha3'⟩ hIA'
  refine (S.extendsAt_generic.and S.loadExtAt_generic).mono fun x hx => ?_
  obtain ⟨q, hq, hqy, hqy', hrest, -⟩ := S.exists_motion_two hx.1 hx.2 hyAo hy'Ao hne hfy hfy'
    (S.u x l₁ * ⟨X0, T0⟩) (S.u x m₁ * ⟨X0', T0'⟩) 0
  refine ⟨q, hq, ?_, hrest⟩
  rw [S.two_formula h hne hy hy' h12 h23 hlO hu2 hu3 hm12 hm23 hmO hv2 hv3 hc hu x hq hrest]
  obtain ⟨⟨t2X, t2T⟩, ⟨t3X, t3T⟩⟩ := S.triple_vals hjm hy hlO hu2 hu3 x hq
  obtain ⟨⟨s2X, s2T⟩, ⟨s3X, s3T⟩⟩ := S.triple_vals hjm hy' hmO hv2 hv3 x hq
  have t1X : S.X x q l₁ = X0 := by
    rw [S.flex_spoke x hq (hj1.trans hjm) (S.anc_mem_N (hj1.trans hjm)), ha1, hqy]
    exact (S.inner_u_mul x l₁ _).1
  have t1T : S.T x q l₁ = T0 := by
    unfold T; rw [ha1, hqy]; exact (S.inner_u_mul x l₁ _).2
  have s1X : S.X x q m₁ = X0' := by
    rw [S.flex_spoke x hq (hj1'.trans hjm) (S.anc_mem_N (hj1'.trans hjm)), ha1', hqy']
    exact (S.inner_u_mul x m₁ _).1
  have s1T : S.T x q m₁ = T0' := by
    unfold T; rw [ha1', hqy']; exact (S.inner_u_mul x m₁ _).2
  rw [t3X, t3T, t2X, t2T, t1X, t1T, s3X, s3T, s2X, s2T, s1X, s1T]
  exact mul_ne_zero (neg_ne_zero.2 (S.τσ_ne_zero i j)) hne0

/-- **Lemma 6.10**, second assertion: if they neither interleave nor are adjacent, then
`Φ_ij(q) = 0` for every flex `q` with `U_z = 0` for all anchors `z ≠ y, y'`. -/
theorem twoAnchors_zero {i j : ℕ} {α β : ℝ} (h : S.DegenPair i j α β) {y y' : V}
    (hne : y ≠ y') (hy : y ∉ S.AP) (hy' : y' ∉ S.AP)
    (hO : S.FormsTriple (S.occIn (S.partSet i j) y) (S.pairSign i j))
    (hO' : S.FormsTriple (S.occIn (S.partSet i j) y') (S.pairSign i j))
    (hc : S.IsCoincident i j →
      i ∉ S.occIn (S.partSet i j) y ∪ S.occIn (S.partSet i j) y' ∧
        j ∉ S.occIn (S.partSet i j) y ∪ S.occIn (S.partSet i j) y')
    (hu : S.IsUnitPair i j →
      ¬ (i ∈ S.occIn (S.partSet i j) y ∪ S.occIn (S.partSet i j) y' ∧
        j ∈ S.occIn (S.partSet i j) y ∪ S.occIn (S.partSet i j) y'))
    (hn : ¬ Interleave (S.occIn (S.partSet i j) y) (S.occIn (S.partSet i j) y') ∧
      ¬ AreAdjacent (S.occIn (S.partSet i j) y) (S.occIn (S.partSet i j) y'))
    (x : ι → ℝ) {q : V → ℂ} (hq : q ∈ flexSpace G (S.p0 x))
    (hrest : ∀ z ∈ S.Ao, z ≠ y → z ≠ y' → q z = 0) : S.Phi i j α β x q = 0 := by
  have hij := h.two_le
  have hjm := h.le_m
  obtain ⟨hn1, hn2⟩ := hn
  obtain ⟨l₁, l₂, l₃, h12, h23, hlO, hu2, hu3⟩ := hO
  obtain ⟨m₁, m₂, m₃, hm12, hm23, hmO, hv2, hv3⟩ := hO'
  rw [S.two_formula h hne hy hy' h12 h23 hlO hu2 hu3 hm12 hm23 hmO hv2 hv3 hc hu x hq hrest]
  obtain ⟨⟨t2X, t2T⟩, ⟨t3X, t3T⟩⟩ := S.triple_vals hjm hy hlO hu2 hu3 x hq
  obtain ⟨⟨s2X, s2T⟩, ⟨s3X, s3T⟩⟩ := S.triple_vals hjm hy' hmO hv2 hv3 x hq
  have hp := triple_pure (S.pairSign i j) _ _ _ _ _ _ (S.pairSign_sq i j) t2X t2T t3X t3T
  have hp' := triple_pure (S.pairSign i j) _ _ _ _ _ _ (S.pairSign_sq i j) s2X s2T s3X s3T
  rw [interleave_iff h12 h23 hlO hmO] at hn1
  rw [adjacent_iff hlO hmO] at hn2
  have hni : ((m₁ < l₁ ∨ l₃ < m₁) ∧ (m₂ < l₁ ∨ l₃ < m₂) ∧ (m₃ < l₁ ∨ l₃ < m₃)) ∨
      ((l₁ < m₁ ∧ m₁ < l₂) ∧ (l₁ < m₂ ∧ m₂ < l₂) ∧ (l₁ < m₃ ∧ m₃ < l₂)) ∨
      ((l₂ < m₁ ∧ m₁ < l₃) ∧ (l₂ < m₂ ∧ m₂ < l₃) ∧ (l₂ < m₃ ∧ m₃ < l₃)) := by
    by_contra hcon
    exact hn1 ⟨fun hA => hcon (Or.inl hA), fun hB => hcon (Or.inr (Or.inl hB)),
      fun hC => hcon (Or.inr (Or.inr hC))⟩
  have hna : ¬ AdjS l₁ l₂ l₃ m₁ ∧ ¬ AdjS l₁ l₂ l₃ m₂ ∧ ¬ AdjS l₁ l₂ l₃ m₃ :=
    ⟨fun hA => hn2 (Or.inl hA), fun hA => hn2 (Or.inr (Or.inl hA)),
      fun hA => hn2 (Or.inr (Or.inr hA))⟩
  rw [twoSum_eq_zero (S.pairSign i j) h12 h23 hp.2.1 hp.2.2 hp'.2.1 hp'.2.2 hna hni, mul_zero]

end DenseSetting

end FaithfulUnitDistance
