module

public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.NumberTheory.Real.Irrational
public import Mathlib.Data.Fintype.Basic
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

@[expose] public section

/-!
# A finite model of two forward triples (proof of Lemma 6.10 for opposite pairs)

For two anchors whose participating positions form forward triples `O = {r₀ < r₁ < r₂}` and
`O' = {s₀ < s₁ < s₂}`, the value of `3Φ` on the four test flexes `(ζ, ζ') ∈ {1, i}²` of the proof of
Lemma 6.10 (velocities `u_{r₀} ζ` and `u_{s₀} ζ'`) is an element `a + b√3` of `ℤ[√3]` that depends
only on the sign `σ`, on the numbers `k_h = #{t : r_t < s_h}` and on which positions are adjacent.
This file computes that element (`modelVal`) and checks by a finite computation (`modelClaim`) that
it is non-zero for some test flex whenever the triples interleave or are adjacent. This replaces the
computation with `𝒦`, `ℒ`, `𝒩` at the end of the paper's proof of Lemma 6.10.
-/

namespace FaithfulUnitDistance

namespace OppAux

/-- The real number `a + b√3`. -/
noncomputable def z3val (x : ℤ × ℤ) : ℝ := (x.1 : ℝ) + (x.2 : ℝ) * Real.sqrt 3

/-- Multiplication in `ℤ[√3]`. -/
def z3mul (x y : ℤ × ℤ) : ℤ × ℤ := (x.1 * y.1 + 3 * (x.2 * y.2), x.1 * y.2 + x.2 * y.1)

theorem z3val_add (x y : ℤ × ℤ) : z3val (x + y) = z3val x + z3val y := by
  simp only [z3val, Prod.fst_add, Prod.snd_add, Int.cast_add]
  ring

theorem z3val_mul (x y : ℤ × ℤ) : z3val (z3mul x y) = z3val x * z3val y := by
  have h := Real.sq_sqrt (show (0 : ℝ) ≤ 3 by norm_num)
  simp only [z3val, z3mul]
  push_cast
  linear_combination (-((x.2 : ℝ) * y.2)) * h

theorem z3val_zero : z3val (0, 0) = 0 := by simp [z3val]

theorem z3val_eq_zero {x : ℤ × ℤ} (h : z3val x = 0) : x = (0, 0) := by
  obtain ⟨a, b⟩ := x
  simp only [z3val] at h
  have hirr : Irrational (Real.sqrt 3) := by
    have := Nat.prime_three.irrational_sqrt
    simpa using this
  by_cases hb : b = 0
  · subst hb
    simp only [Int.cast_zero, zero_mul, add_zero, Int.cast_eq_zero] at h
    rw [h]
  · exfalso
    have hb' : (b : ℝ) ≠ 0 := Int.cast_ne_zero.2 hb
    have h2 : Real.sqrt 3 = ((-a / b : ℚ) : ℝ) := by
      push_cast
      field_simp
      linarith
    exact hirr ⟨_, h2.symm⟩

/-- Twice `(X, T)` at the three positions of a forward triple, for the start `(1, 0)` (`false`)
or `(0, 1)` (`true`), in `ℤ[√3]`. -/
def tripleXT (sig : ℤ) : Bool → ℕ → (ℤ × ℤ) × (ℤ × ℤ)
  | false, 0 => ((2, 0), (0, 0))
  | false, 1 => ((-1, 0), (0, -sig))
  | false, _ => ((-1, 0), (0, sig))
  | true, 0 => ((0, 0), (2, 0))
  | true, 1 => ((0, sig), (-1, 0))
  | true, _ => ((0, -sig), (-1, 0))

/-- `r_t` and `s_h` are adjacent, in terms of `k = k_h` and the adjacency state `st` of `s_h`
(`1`: `s_h = r_{k-1} + 1`, `2`: `s_h + 1 = r_k`). -/
def adjM (k st t : ℕ) : Bool := (st == 1 && t + 1 == k) || (st == 2 && t == k)

/-- The term `X_{r_t} T_{s_h}` or `X_{s_h} T_{r_t}` of `16 Q`... (four times doubled values). -/
def qTerm (sig : ℤ) (z z' : Bool) (k t h : ℕ) : ℤ × ℤ :=
  if t < k then z3mul (tripleXT sig z t).1 (tripleXT sig z' h).2
  else z3mul (tripleXT sig z' h).1 (tripleXT sig z t).2

/-- The adjacency term `X_{r_t} X_{s_h}` (four times). -/
def nTerm (sig : ℤ) (z z' : Bool) (k st t h : ℕ) : ℤ × ℤ :=
  if adjM k st t then z3mul (tripleXT sig z t).1 (tripleXT sig z' h).1 else (0, 0)

/-- The sum of the `qTerm`s. -/
def modelQ (sig : ℤ) (z z' : Bool) (k0 k1 k2 : ℕ) : ℤ × ℤ :=
  (qTerm sig z z' k0 0 0 + (qTerm sig z z' k1 0 1 + qTerm sig z z' k2 0 2)) +
    ((qTerm sig z z' k0 1 0 + (qTerm sig z z' k1 1 1 + qTerm sig z z' k2 1 2)) +
      (qTerm sig z z' k0 2 0 + (qTerm sig z z' k1 2 1 + qTerm sig z z' k2 2 2)))

/-- The sum of the `nTerm`s. -/
def modelN (sig : ℤ) (z z' : Bool) (k0 k1 k2 st0 st1 st2 : ℕ) : ℤ × ℤ :=
  (nTerm sig z z' k0 st0 0 0 + (nTerm sig z z' k1 st1 0 1 + nTerm sig z z' k2 st2 0 2)) +
    ((nTerm sig z z' k0 st0 1 0 + (nTerm sig z z' k1 st1 1 1 + nTerm sig z z' k2 st2 1 2)) +
      (nTerm sig z z' k0 st0 2 0 + (nTerm sig z z' k1 st1 2 1 + nTerm sig z z' k2 st2 2 2)))

/-- `12 Φ` on a test flex, as an element of `ℤ[√3]`. -/
def modelVal (sig : ℤ) (z z' : Bool) (k0 k1 k2 st0 st1 st2 : ℕ) : ℤ × ℤ :=
  z3mul (0, 1) (modelQ sig z z' k0 k1 k2) +
    (2 * sig * (modelN sig z z' k0 k1 k2 st0 st1 st2).1,
      2 * sig * (modelN sig z z' k0 k1 k2 st0 st1 st2).2)

theorem z3val_modelVal (sig : ℤ) (z z' : Bool) (k0 k1 k2 st0 st1 st2 : ℕ) :
    z3val (modelVal sig z z' k0 k1 k2 st0 st1 st2) =
      Real.sqrt 3 * z3val (modelQ sig z z' k0 k1 k2) +
        2 * (sig : ℝ) * z3val (modelN sig z z' k0 k1 k2 st0 st1 st2) := by
  rw [modelVal, z3val_add, z3val_mul]
  simp only [z3val]
  push_cast
  ring

/-- The partner index of an adjacent `s_h`. -/
def partner (k st : ℕ) : ℕ := k + st - 2


/-- The admissibility of a pattern: `k` is monotone, the adjacency states fit `k`, and different
positions of `O'` have different adjacent partners in `O`. -/
abbrev validP (k0 k1 k2 st0 st1 st2 : ℕ) : Prop :=
  k0 ≤ k1 ∧ k1 ≤ k2 ∧ (st0 = 1 → 1 ≤ k0) ∧ (st1 = 1 → 1 ≤ k1) ∧ (st2 = 1 → 1 ≤ k2) ∧
    (st0 = 2 → k0 ≤ 2) ∧ (st1 = 2 → k1 ≤ 2) ∧ (st2 = 2 → k2 ≤ 2) ∧
    (st0 ≠ 0 → st1 ≠ 0 → partner k0 st0 ≠ partner k1 st1) ∧
    (st0 ≠ 0 → st2 ≠ 0 → partner k0 st0 ≠ partner k2 st2) ∧
    (st1 ≠ 0 → st2 ≠ 0 → partner k1 st1 ≠ partner k2 st2)

/-- The triples interleave (in terms of `k`) or are adjacent. -/
abbrev condP (k0 k1 k2 st0 st1 st2 : ℕ) : Prop :=
  (¬ ((k0 = 0 ∨ k0 = 3) ∧ (k1 = 0 ∨ k1 = 3) ∧ (k2 = 0 ∨ k2 = 3)) ∧
      ¬ (k0 = 1 ∧ k1 = 1 ∧ k2 = 1) ∧ ¬ (k0 = 2 ∧ k1 = 2 ∧ k2 = 2)) ∨
    (st0 ≠ 0 ∨ st1 ≠ 0 ∨ st2 ≠ 0)

/-- Some test flex gives a non-zero value. -/
def nzB (sig : ℤ) (k0 k1 k2 st0 st1 st2 : ℕ) : Bool :=
  modelVal sig false false k0 k1 k2 st0 st1 st2 != (0, 0) ||
    modelVal sig false true k0 k1 k2 st0 st1 st2 != (0, 0) ||
    modelVal sig true false k0 k1 k2 st0 st1 st2 != (0, 0) ||
    modelVal sig true true k0 k1 k2 st0 st1 st2 != (0, 0)

/-- One case of the finite check. -/
def caseOK (sig : ℤ) (k0 k1 k2 st0 st1 st2 : ℕ) : Bool :=
  !decide (validP k0 k1 k2 st0 st1 st2) || !decide (condP k0 k1 k2 st0 st1 st2) ||
    nzB sig k0 k1 k2 st0 st1 st2

/-- All cases of the finite check. -/
def checkAll : Bool :=
  [1, -1].all fun sig => (List.range 4).all fun k0 => (List.range 4).all fun k1 =>
    (List.range 4).all fun k2 => (List.range 3).all fun st0 => (List.range 3).all fun st1 =>
      (List.range 3).all fun st2 => caseOK sig k0 k1 k2 st0 st1 st2

theorem checkAll_eq : checkAll = true := by decide +kernel

/-- **The finite check.** For both signs, every admissible pattern of two forward triples that
interleave or are adjacent gives a non-zero value on some test flex. -/
theorem modelClaim {sig : ℤ} (hsig : sig = 1 ∨ sig = -1) {k0 k1 k2 st0 st1 st2 : ℕ}
    (hk0 : k0 < 4) (hk1 : k1 < 4) (hk2 : k2 < 4) (hs0 : st0 < 3) (hs1 : st1 < 3)
    (hs2 : st2 < 3) (hv : validP k0 k1 k2 st0 st1 st2) (hc : condP k0 k1 k2 st0 st1 st2) :
    ∃ z z' : Bool, modelVal sig z z' k0 k1 k2 st0 st1 st2 ≠ (0, 0) := by
  have h := checkAll_eq
  simp only [checkAll, List.all_eq_true, List.mem_range] at h
  have h1 := h sig (by rcases hsig with rfl | rfl <;> simp) k0 hk0 k1 hk1 k2 hk2 st0 hs0 st1 hs1
    st2 hs2
  simp only [caseOK, decide_eq_true hv, decide_eq_true hc, Bool.not_true, Bool.false_or] at h1
  simp only [nzB, Bool.or_eq_true, bne_iff_ne, ne_eq] at h1
  rcases h1 with ((h1 | h1) | h1) | h1
  · exact ⟨false, false, h1⟩
  · exact ⟨false, true, h1⟩
  · exact ⟨true, false, h1⟩
  · exact ⟨true, true, h1⟩

/-! ### The combinatorial data of two triples -/

/-- `k`: the number of positions of the triple `r₁ < r₂ < r₃` below `s`. -/
def kpos (r₁ r₂ r₃ s : ℕ) : ℕ :=
  if s < r₁ then 0 else if s < r₂ then 1 else if s < r₃ then 2 else 3

/-- The adjacency state of `s`: `1` if `s - 1` lies in the triple, `2` if `s + 1` does. -/
def stpos (r₁ r₂ r₃ s : ℕ) : ℕ :=
  if s = r₁ + 1 ∨ s = r₂ + 1 ∨ s = r₃ + 1 then 1
  else if s + 1 = r₁ ∨ s + 1 = r₂ ∨ s + 1 = r₃ then 2 else 0

theorem kpos_spec (r₁ r₂ r₃ s : ℕ) :
    (kpos r₁ r₂ r₃ s = 0 ∧ s < r₁) ∨ (kpos r₁ r₂ r₃ s = 1 ∧ r₁ ≤ s ∧ s < r₂) ∨
      (kpos r₁ r₂ r₃ s = 2 ∧ r₂ ≤ s ∧ s < r₃) ∨ (kpos r₁ r₂ r₃ s = 3 ∧ r₃ ≤ s) := by
  unfold kpos; split_ifs <;> omega

theorem kpos_lt {r₁ r₂ r₃ : ℕ} (h12 : r₁ < r₂) (h23 : r₂ < r₃) {s : ℕ} :
    (0 < kpos r₁ r₂ r₃ s ↔ r₁ ≤ s) ∧ (1 < kpos r₁ r₂ r₃ s ↔ r₂ ≤ s) ∧
      (2 < kpos r₁ r₂ r₃ s ↔ r₃ ≤ s) := by
  unfold kpos; split_ifs <;> omega

theorem kpos_mono {r₁ r₂ r₃ : ℕ} {s s' : ℕ} (h : s ≤ s') :
    kpos r₁ r₂ r₃ s ≤ kpos r₁ r₂ r₃ s' := by
  unfold kpos; split_ifs <;> omega

theorem stpos_lt (r₁ r₂ r₃ s : ℕ) : stpos r₁ r₂ r₃ s < 3 := by
  unfold stpos; split_ifs <;> omega

theorem kpos_lt_four (r₁ r₂ r₃ s : ℕ) : kpos r₁ r₂ r₃ s < 4 := by
  unfold kpos; split_ifs <;> omega

theorem stpos_ne_zero {r₁ r₂ r₃ s : ℕ}
    (h : s = r₁ + 1 ∨ s = r₂ + 1 ∨ s = r₃ + 1 ∨ s + 1 = r₁ ∨ s + 1 = r₂ ∨ s + 1 = r₃) :
    stpos r₁ r₂ r₃ s ≠ 0 := by
  unfold stpos; split_ifs <;> omega

/-- The triple `r₁ < r₂ < r₃` and the positions `s` of the other anchor, with gaps of at least
three inside each triple and no common positions. -/
structure TwoTriples (r₁ r₂ r₃ s₁ s₂ s₃ : ℕ) : Prop where
  r12 : r₁ + 3 ≤ r₂
  r23 : r₂ + 3 ≤ r₃
  s12 : s₁ + 3 ≤ s₂
  s23 : s₂ + 3 ≤ s₃
  ne : ∀ s, (s = s₁ ∨ s = s₂ ∨ s = s₃) → s ≠ r₁ ∧ s ≠ r₂ ∧ s ≠ r₃

theorem TwoTriples.adj {r₁ r₂ r₃ s₁ s₂ s₃ : ℕ} (hT : TwoTriples r₁ r₂ r₃ s₁ s₂ s₃) {s : ℕ}
    (hs : s = s₁ ∨ s = s₂ ∨ s = s₃) :
    (adjM (kpos r₁ r₂ r₃ s) (stpos r₁ r₂ r₃ s) 0 = true ↔ (r₁ + 1 = s ∨ s + 1 = r₁)) ∧
      (adjM (kpos r₁ r₂ r₃ s) (stpos r₁ r₂ r₃ s) 1 = true ↔ (r₂ + 1 = s ∨ s + 1 = r₂)) ∧
      (adjM (kpos r₁ r₂ r₃ s) (stpos r₁ r₂ r₃ s) 2 = true ↔ (r₃ + 1 = s ∨ s + 1 = r₃)) := by
  have h1 := hT.r12
  have h2 := hT.r23
  have h3 := hT.ne s hs
  unfold adjM kpos stpos
  refine ⟨?_, ?_, ?_⟩ <;> split_ifs <;> simp <;> omega

theorem TwoTriples.partner_ne {r₁ r₂ r₃ s₁ s₂ s₃ : ℕ} (hT : TwoTriples r₁ r₂ r₃ s₁ s₂ s₃)
    {s s' : ℕ} (hs : s = s₁ ∨ s = s₂ ∨ s = s₃) (hs' : s' = s₁ ∨ s' = s₂ ∨ s' = s₃)
    (hss' : s + 3 ≤ s') (h0 : stpos r₁ r₂ r₃ s ≠ 0) (h0' : stpos r₁ r₂ r₃ s' ≠ 0) :
    partner (kpos r₁ r₂ r₃ s) (stpos r₁ r₂ r₃ s) ≠
      partner (kpos r₁ r₂ r₃ s') (stpos r₁ r₂ r₃ s') := by
  have h1 := hT.r12
  have h2 := hT.r23
  have h3 := hT.ne s hs
  have h4 := hT.ne s' hs'
  unfold partner at *
  unfold kpos stpos at *
  split_ifs at * <;> omega

theorem TwoTriples.valid {r₁ r₂ r₃ s₁ s₂ s₃ : ℕ} (hT : TwoTriples r₁ r₂ r₃ s₁ s₂ s₃) :
    validP (kpos r₁ r₂ r₃ s₁) (kpos r₁ r₂ r₃ s₂) (kpos r₁ r₂ r₃ s₃)
      (stpos r₁ r₂ r₃ s₁) (stpos r₁ r₂ r₃ s₂) (stpos r₁ r₂ r₃ s₃) := by
  have h1 := hT.r12
  have h2 := hT.r23
  have st1 : ∀ s, stpos r₁ r₂ r₃ s = 1 → 1 ≤ kpos r₁ r₂ r₃ s := by
    intro s; unfold stpos kpos; split_ifs <;> intro hs <;> first | omega | exact hs.elim
  have st2 : ∀ s, stpos r₁ r₂ r₃ s = 2 → kpos r₁ r₂ r₃ s ≤ 2 := by
    intro s; unfold stpos kpos; split_ifs <;> intro hs <;> first | omega | exact hs.elim
  refine ⟨kpos_mono (by have := hT.s12; omega), kpos_mono (by have := hT.s23; omega),
    st1 _, st1 _, st1 _, st2 _, st2 _, st2 _,
    hT.partner_ne (Or.inl rfl) (Or.inr (Or.inl rfl)) hT.s12,
    hT.partner_ne (Or.inl rfl) (Or.inr (Or.inr rfl)) (by have := hT.s12; have := hT.s23; omega),
    hT.partner_ne (Or.inr (Or.inl rfl)) (Or.inr (Or.inr rfl)) hT.s23⟩

theorem TwoTriples.cond_inter {r₁ r₂ r₃ s₁ s₂ s₃ : ℕ} (hT : TwoTriples r₁ r₂ r₃ s₁ s₂ s₃)
    (n1 : ¬ ((s₁ < r₁ ∨ r₃ < s₁) ∧ (s₂ < r₁ ∨ r₃ < s₂) ∧ (s₃ < r₁ ∨ r₃ < s₃)))
    (n2 : ¬ ((r₁ < s₁ ∧ s₁ < r₂) ∧ (r₁ < s₂ ∧ s₂ < r₂) ∧ (r₁ < s₃ ∧ s₃ < r₂)))
    (n3 : ¬ ((r₂ < s₁ ∧ s₁ < r₃) ∧ (r₂ < s₂ ∧ s₂ < r₃) ∧ (r₂ < s₃ ∧ s₃ < r₃))) :
    condP (kpos r₁ r₂ r₃ s₁) (kpos r₁ r₂ r₃ s₂) (kpos r₁ r₂ r₃ s₃)
      (stpos r₁ r₂ r₃ s₁) (stpos r₁ r₂ r₃ s₂) (stpos r₁ r₂ r₃ s₃) := by
  have a1 := hT.ne s₁ (Or.inl rfl)
  have a2 := hT.ne s₂ (Or.inr (Or.inl rfl))
  have a3 := hT.ne s₃ (Or.inr (Or.inr rfl))
  have k1 := kpos_spec r₁ r₂ r₃ s₁
  have k2 := kpos_spec r₁ r₂ r₃ s₂
  have k3 := kpos_spec r₁ r₂ r₃ s₃
  left
  refine ⟨fun hk => n1 ?_, fun hk => n2 ?_, fun hk => n3 ?_⟩ <;> omega

theorem TwoTriples.cond_adj {r₁ r₂ r₃ s₁ s₂ s₃ : ℕ} {s r : ℕ}
    (hs : s = s₁ ∨ s = s₂ ∨ s = s₃) (hr : r = r₁ ∨ r = r₂ ∨ r = r₃)
    (hsr : r = s + 1 ∨ s = r + 1) :
    condP (kpos r₁ r₂ r₃ s₁) (kpos r₁ r₂ r₃ s₂) (kpos r₁ r₂ r₃ s₃)
      (stpos r₁ r₂ r₃ s₁) (stpos r₁ r₂ r₃ s₂) (stpos r₁ r₂ r₃ s₃) := by
  right
  rcases hs with rfl | rfl | rfl
  · exact Or.inl (stpos_ne_zero (by omega))
  · exact Or.inr (Or.inl (stpos_ne_zero (by omega)))
  · exact Or.inr (Or.inr (stpos_ne_zero (by omega)))

/-- A `qTerm` in terms of the real values. -/
theorem qTerm_val {sig : ℤ} {z z' : Bool} {k t h : ℕ} {P : Prop} [Decidable P]
    (hP : t < k ↔ P) {xr tr xs ts : ℝ}
    (hxr : xr = z3val (tripleXT sig z t).1 / 2) (htr : tr = z3val (tripleXT sig z t).2 / 2)
    (hxs : xs = z3val (tripleXT sig z' h).1 / 2) (hts : ts = z3val (tripleXT sig z' h).2 / 2) :
    z3val (qTerm sig z z' k t h) = 4 * (if P then xr * ts else xs * tr) := by
  unfold qTerm
  by_cases hp : P
  · rw [ite_eq_left (hP.2 hp), ite_eq_left hp, z3val_mul, hxr, hts]; ring
  · rw [ite_eq_right (fun h => hp (hP.1 h)), ite_eq_right hp, z3val_mul, hxs, htr]; ring

/-- An `nTerm` in terms of the real values. -/
theorem nTerm_val {sig : ℤ} {z z' : Bool} {k st t h r s : ℕ}
    (hA : adjM k st t = true ↔ (r + 1 = s ∨ s + 1 = r)) {xr xs : ℝ}
    (hxr : xr = z3val (tripleXT sig z t).1 / 2) (hxs : xs = z3val (tripleXT sig z' h).1 / 2) :
    z3val (nTerm sig z z' k st t h) =
      4 * ((if r + 1 = s then xr * xs else 0) + (if s + 1 = r then xr * xs else 0)) := by
  unfold nTerm
  by_cases c : adjM k st t = true
  · rw [ite_eq_left c, z3val_mul, hxr, hxs]
    rcases hA.1 c with e | e
    · rw [ite_eq_left e, ite_eq_right (by omega)]; ring
    · rw [ite_eq_right (by omega), ite_eq_left e]; ring
  · have e1 : ¬ r + 1 = s := fun e => c (hA.2 (Or.inl e))
    have e2 : ¬ s + 1 = r := fun e => c (hA.2 (Or.inr e))
    rw [ite_eq_right c, ite_eq_right e1, ite_eq_right e2, z3val_zero]; ring

end OppAux

end FaithfulUnitDistance
