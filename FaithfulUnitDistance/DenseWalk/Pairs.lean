module

public import FaithfulUnitDistance.DenseWalk.SpanCriterion
public import FaithfulUnitDistance.DenseWalk.PairsAux

@[expose] public section

/-!
# Pairs of positions at distance zero or one (Section 6.2)

* `IsCoincident i j` (`u_i = u_j`), `IsUnitPair i j` (`|u_i - u_j| = 1`), the sign `τ` and the
  number `κ` (`1` for unit pairs, `0` for coincident pairs).
* `weight κ τ i j l`: the weights (25), written uniformly: `c_i = κ/2 - τσ_i/2`,
  `c_j = κ/2 - τσ_{j-1}/2`, `c_l = -τ(σ_{l-1} + σ_l)/2` for `i < l < j`. For a unit pair
  (`κ = 1`) this is `½(1 - τσ)`, for a coincident pair (`κ = 0`, `τ = 1`) it is `-½σ`.
* `pairLoad i j`: the load (26) at phase `0`; `Participates`, `partSet`.
* `pair_identity` (29), Lemma 6.3 (`firstOrder_unit`, `firstOrder_coincident`).
* Uniform pairs, pairs across the turn, the types of Lemma 6.4 and the lemma itself.
* Definition 6.5 (`IsDegenerate`), antipodal pairs and triples (the paragraph after Definition 6.5).

Lean route. The paper's proof of Lemma 6.4 computes the rotation angle from `u_i` to `u_j`. Here
every direction is `u_l = base · ω^{e_l}` with an exponent `e_l ∈ ℕ` (`walkExp`, a step with sign
`+1` adds `1`, a step with sign `-1` adds `5`), so `u_j = u_i ω^r` with `r = e_j - e_i` (`rr`).
The kind of the pair, `τ` and `κ` depend only on `r mod 6` (`isCoincident_iff`, `isUnitPair_iff`,
`τ_eq`, `κ_eq`, from `norm_one_sub_ω_pow_cases`). For the dense walk `regime'` gives `r` as an
explicit linear expression: `r = (j - i)·k(σ_i)` for uniform pairs and `r = k(ε) + (j - 1)·k(-ε)`
for pairs across the turn (`k(1) = 1`, `k(-1) = 5`), so every congruence of the table is decided by
`omega`, and the weights follow from `c_uniform` and `c_turn`. No normalisation `ε = 1` is made:
both orientations are treated, and the table is stated through `pairSign` (`σ = -1` in the
orientation of Definition 6.1 for pairs across the turn). The identity (29) is the telescoping
identity `telescope` for arbitrary real sequences, combined with `E_eq` (27) and, for unit pairs,
with the edge identities of Lemma 3.5 (`edge_identity_ω`, `edge_identity_conj`). Three unit vectors
with sum zero are handled in coordinates (`unit_triple`).
-/

namespace FaithfulUnitDistance

namespace DenseSetting

open SimpleGraph Finset Complex
open scoped InnerProductSpace ComplexConjugate

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
  {ι : Type*} [Fintype ι] (S : DenseSetting G ι)

/-- A coincident pair: `u_i = u_j`. -/
def IsCoincident (i j : ℕ) : Prop := S.u0 i = S.u0 j

/-- A unit pair: `|u_i - u_j| = 1`. -/
def IsUnitPair (i j : ℕ) : Prop := ‖S.u0 i - S.u0 j‖ = 1

noncomputable instance (i j : ℕ) : Decidable (S.IsCoincident i j) := Classical.dec _

noncomputable instance (i j : ℕ) : Decidable (S.IsUnitPair i j) := Classical.dec _

instance (y : V) : DecidablePred (S.Occupies y) := fun l =>
  inferInstanceAs (Decidable (l ≤ S.m ∧ y ∈ N G S.A (S.s l)))

open Classical in
/-- The sign `τ` of a unit pair (`u_j = Rot(τ 60°) u_i`); `τ = 1` for a coincident pair. -/
noncomputable def τ (i j : ℕ) : ℝ := if S.u0 j = S.u0 i * conj ω then -1 else 1

open Classical in
/-- `κ = 1` for a unit pair and `κ = 0` for a coincident pair. -/
noncomputable def κ (i j : ℕ) : ℝ := if S.u0 i = S.u0 j then 0 else 1

/-- The sign `σ` of a pair (Section 6.2): the common sign of a uniform pair, and `-σ₀` (that is,
`σ = -1` in the orientation of Definition 6.1) for a pair across the turn. In both cases it is the
sign of the last step. -/
noncomputable def pairSign (_i j : ℕ) : ℝ := S.σ (j - 1)

/-- The weights (25), written uniformly in `κ` and `τ`. -/
noncomputable def weight (κ τ : ℝ) (i j l : ℕ) : ℝ :=
  if l = i then κ / 2 - τ * S.σ i / 2
  else if l = j then κ / 2 - τ * S.σ (j - 1) / 2
  else if i < l ∧ l < j then -(τ / 2) * (S.σ (l - 1) + S.σ l)
  else 0

/-- **(25)** The weights `c_l` of the pair `i < j`. -/
noncomputable def c (i j l : ℕ) : ℝ := S.weight (S.κ i j) (S.τ i j) i j l

/-- **(26)** The load `W = Σ_{l=i}^{j} c_l u_l[a_l]` of the pair, at phase `0`. -/
noncomputable def pairLoad (i j : ℕ) : V → ℂ :=
  ∑ l ∈ Icc i j, S.c i j l • single (S.anc l) (S.u0 l)

/-- A position `l ∈ [i, j]` participates if `c_l ≠ 0`. -/
def Participates (i j l : ℕ) : Prop := i ≤ l ∧ l ≤ j ∧ S.c i j l ≠ 0

open Classical in
/-- The set of participating positions of the pair. -/
noncomputable def partSet (i j : ℕ) : Finset ℕ := (Icc i j).filter (fun l => S.c i j l ≠ 0)

open Classical in
/-- The positions of `O` occupied by the anchor `y`. -/
noncomputable def occIn (O : Finset ℕ) (y : V) : Finset ℕ := O.filter (fun l => S.Occupies y l)

/-! ### Normal form of pairs -/

theorem isCoincident_iff {i j : ℕ} (h : i ≤ j) : S.IsCoincident i j ↔ S.rr i j % 6 = 0 :=
  S.u0_eq_iff h

theorem isUnitPair_iff {i j : ℕ} (h : i ≤ j) :
    S.IsUnitPair i j ↔ S.rr i j % 6 = 1 ∨ S.rr i j % 6 = 5 :=
  S.norm_sub_u0_eq_one_iff h

theorem κ_eq {i j : ℕ} (h : i ≤ j) : S.κ i j = if S.rr i j % 6 = 0 then 0 else 1 := by
  have key := S.u0_eq_iff h
  unfold κ
  rcases em (S.rr i j % 6 = 0) with hc | hc
  · rw [if_pos (key.2 hc), if_pos hc]
  · rw [if_neg (mt key.1 hc), if_neg hc]

theorem τ_eq {i j : ℕ} (h : i ≤ j) : S.τ i j = if S.rr i j % 6 = 5 then -1 else 1 := by
  have key := S.u0_eq_mul_conj_iff h
  unfold τ
  rcases em (S.rr i j % 6 = 5) with hc | hc
  · rw [if_pos (key.2 hc), if_pos hc]
  · rw [if_neg (mt key.1 hc), if_neg hc]

theorem τ_cases {i j : ℕ} (h : i ≤ j) : S.τ i j = 1 ∨ S.τ i j = -1 := by
  rw [S.τ_eq h]
  split_ifs <;> simp

/-- A unit pair is `u_j = u_i ω` with `τ = 1` or `u_j = u_i conj ω` with `τ = -1`. -/
theorem unit_cases {i j : ℕ} (h : i ≤ j) (hu : S.IsUnitPair i j) :
    (S.u0 j = S.u0 i * ω ∧ S.τ i j = 1) ∨ (S.u0 j = S.u0 i * conj ω ∧ S.τ i j = -1) := by
  rcases S.u0_unit_cases h hu with ⟨h1, h1'⟩ | ⟨h5, h5'⟩
  · exact Or.inl ⟨h1, by rw [S.τ_eq h, if_neg (by omega)]⟩
  · exact Or.inr ⟨h5, by rw [S.τ_eq h, if_pos h5']⟩

theorem not_coincident_of_unit {i j : ℕ} (hu : S.IsUnitPair i j) : ¬ S.IsCoincident i j := by
  intro hc
  unfold IsUnitPair at hu
  unfold IsCoincident at hc
  rw [hc, sub_self, norm_zero] at hu
  exact zero_ne_one hu

theorem κ_of_coincident {i j : ℕ} (hc : S.IsCoincident i j) : S.κ i j = 0 := by
  unfold κ; rw [if_pos (show S.u0 i = S.u0 j from hc)]

theorem τ_of_coincident {i j : ℕ} (hc : S.IsCoincident i j) : S.τ i j = 1 := by
  unfold τ
  rw [if_neg]
  intro h
  unfold IsCoincident at hc
  rw [← hc] at h
  have h' : conj ω = 1 :=
    mul_left_cancel₀ (S.u0_ne_zero i) (h.symm.trans (mul_one _).symm)
  have h'' := congrArg Complex.im h'
  rw [Complex.conj_im, ω_im, Complex.one_im] at h''
  have := sqrt3_pos
  linarith

theorem κ_of_unit {i j : ℕ} (hu : S.IsUnitPair i j) : S.κ i j = 1 := by
  unfold κ; rw [if_neg (show ¬ S.u0 i = S.u0 j from S.not_coincident_of_unit hu)]

theorem c_left (i j : ℕ) : S.c i j i = S.κ i j / 2 - S.τ i j * S.σ i / 2 := by
  unfold c weight; rw [if_pos rfl]

theorem c_right {i j : ℕ} (h : i ≠ j) :
    S.c i j j = S.κ i j / 2 - S.τ i j * S.σ (j - 1) / 2 := by
  unfold c weight; rw [if_neg (Ne.symm h), if_pos rfl]

theorem c_mid {i j l : ℕ} (h1 : i < l) (h2 : l < j) :
    S.c i j l = -(S.τ i j / 2) * (S.σ (l - 1) + S.σ l) := by
  unfold c weight
  rw [if_neg (by omega), if_neg (by omega), if_pos ⟨h1, h2⟩]

/-- `Σ c_l X_l = W · U` for a flex (end of the proof of Lemma 6.3). -/
theorem sum_cX_eq_pairing {i j : ℕ} (hj : j ≤ S.m) (x : ι → ℝ) {q : V → ℂ}
    (hq : q ∈ flexSpace G (S.p0 x)) :
    ∑ l ∈ Icc i j, S.c i j l * S.X x q l = pairing S.Ao (S.rotLoad x (S.pairLoad i j)) q := by
  unfold rotLoad pairLoad
  rw [pairing_rot_sum _ _ _ _ _ _ (fun l hl => S.anc_mem_Ao (by
    rw [Finset.mem_Icc] at hl; omega))]
  refine Finset.sum_congr rfl (fun l hl => ?_)
  rw [Finset.mem_Icc] at hl
  rw [S.X_eq_anc x hq (l := l) (by omega)]
  rfl

theorem sum_E_flex {i j : ℕ} (hj : j ≤ S.m) (x : ι → ℝ) {q : V → ℂ}
    (hq : q ∈ flexSpace G (S.p0 x)) : ∑ l ∈ Ico i j, S.σ l * S.E x q l = 0 :=
  Finset.sum_eq_zero (fun l hl => by
    rw [Finset.mem_Ico] at hl
    rw [S.E_flex x hq (l := l) (by omega), mul_zero])

/-- **(29)** For every velocity vector `q` (not only for flexes): for a unit pair the sum equals
`(u_i - u_j) · (q_{s_i} - q_{s_j})`, for a coincident pair it equals `-(√3/2)(Y_i - Y_j)`. -/
theorem pair_identity {i j : ℕ} (hij : i + 2 ≤ j) (hj : j ≤ S.m)
    (hk : S.IsUnitPair i j ∨ S.IsCoincident i j) (x : ι → ℝ) (q : V → ℂ) :
    S.τ i j * ∑ l ∈ Ico i j, S.σ l * S.E x q l + ∑ l ∈ Icc i j, S.c i j l * S.X x q l =
      if S.IsCoincident i j then -(Real.sqrt 3 / 2) * (S.Y x q i - S.Y x q j)
      else ⟪S.u x i - S.u x j, q (S.s i) - q (S.s j)⟫_ℝ := by
  have hle : i ≤ j := by omega
  simp only [S.E_eq x q]
  rw [← Finset.insert_right_Ico hle, Finset.sum_insert Finset.right_notMem_Ico]
  have hcongr : ∑ l ∈ Ico i j, S.c i j l * S.X x q l = ∑ l ∈ Ico i j,
      (if l = i then S.κ i j / 2 - S.τ i j * S.σ i / 2 else
        -(S.τ i j / 2) * (S.σ (l - 1) + S.σ l)) * S.X x q l := by
    refine Finset.sum_congr rfl (fun l hl => ?_)
    rw [Finset.mem_Ico] at hl
    by_cases h : l = i
    · rw [if_pos h, h, S.c_left]
    · rw [if_neg h, S.c_mid (i := i) (j := j) (l := l) (by omega) hl.2]
  rw [hcongr, S.c_right (i := i) (j := j) (by omega)]
  have ht := telescope S.σ (S.X x q) (S.Y x q) S.σ_sq (S.κ i j) (S.τ i j) i (j - i) (by omega)
  rw [show i + (j - i) = j by omega] at ht
  split_ifs with hc
  · have hκ := S.κ_of_coincident hc
    have hτ := S.τ_of_coincident hc
    linear_combination ht + (S.X x q i + S.X x q j) / 2 * hκ -
      (Real.sqrt 3 / 2) * (S.Y x q i - S.Y x q j) * hτ
  · have hu : S.IsUnitPair i j := hk.resolve_right hc
    have hκ := S.κ_of_unit hu
    have hinner : ⟪S.u x i - S.u x j, q (S.s i) - q (S.s j)⟫_ℝ =
        1 / 2 * (S.X x q i + S.X x q j) -
          S.τ i j * (Real.sqrt 3 / 2) * (S.Y x q i - S.Y x q j) := by
      rcases S.unit_cases hle hu with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · have hux : S.u x j = S.u x i * ω := by unfold u; rw [h1]; ring
        unfold X Y
        rw [hux, edge_identity_ω, h2]
        ring
      · have hux : S.u x j = S.u x i * conj ω := by unfold u; rw [h1]; ring
        unfold X Y
        rw [hux, edge_identity_conj, h2]
        ring
    linear_combination ht - hinner + (S.X x q i + S.X x q j) / 2 * hκ

/-- **Lemma 6.3**, unit pairs. -/
theorem firstOrder_unit {i j : ℕ} (hij : i + 2 ≤ j) (hj : j ≤ S.m) (h : S.IsUnitPair i j)
    (x : ι → ℝ) {q : V → ℂ} (hq : q ∈ flexSpace G (S.p0 x)) :
    ⟪S.u x i - S.u x j, q (S.s i) - q (S.s j)⟫_ℝ = ∑ l ∈ Icc i j, S.c i j l * S.X x q l ∧
      ∑ l ∈ Icc i j, S.c i j l * S.X x q l = pairing S.Ao (S.rotLoad x (S.pairLoad i j)) q := by
  have hid := S.pair_identity hij hj (Or.inl h) x q
  rw [if_neg (S.not_coincident_of_unit h), S.sum_E_flex hj x hq, mul_zero, zero_add] at hid
  exact ⟨hid.symm, S.sum_cX_eq_pairing hj x hq⟩

/-- **Lemma 6.3**, coincident pairs. -/
theorem firstOrder_coincident {i j : ℕ} (hij : i + 2 ≤ j) (hj : j ≤ S.m)
    (h : S.IsCoincident i j) (x : ι → ℝ) {q : V → ℂ} (hq : q ∈ flexSpace G (S.p0 x)) :
    q (S.s i) - q (S.s j) =
        (S.X x q i - S.X x q j) • S.u x i + (S.Y x q i - S.Y x q j) • (Complex.I * S.u x i) ∧
      S.X x q i - S.X x q j =
        pairing S.Ao (S.rotLoad x (termRow (S.u0 i) (S.anc i) (S.anc j))) q ∧
      -(Real.sqrt 3 / 2) * (S.Y x q i - S.Y x q j) = ∑ l ∈ Icc i j, S.c i j l * S.X x q l ∧
      ∑ l ∈ Icc i j, S.c i j l * S.X x q l = pairing S.Ao (S.rotLoad x (S.pairLoad i j)) q := by
  have hux : S.u x j = S.u x i := by unfold u; rw [h]
  have hid := S.pair_identity hij hj (Or.inr h) x q
  rw [if_pos h, S.sum_E_flex hj x hq, mul_zero, zero_add] at hid
  refine ⟨?_, ?_, hid.symm, S.sum_cX_eq_pairing hj x hq⟩
  · have di := decomp_unit (S.norm_u x i) (q (S.s i))
    have dj := decomp_unit (S.norm_u x i) (q (S.s j))
    have hd : q (S.s i) - q (S.s j) =
        (⟪S.u x i, q (S.s i)⟫_ℝ • S.u x i + ⟪Complex.I * S.u x i, q (S.s i)⟫_ℝ •
          (Complex.I * S.u x i)) -
        (⟪S.u x i, q (S.s j)⟫_ℝ • S.u x i + ⟪Complex.I * S.u x i, q (S.s j)⟫_ℝ •
          (Complex.I * S.u x i)) := by
      rw [← di, ← dj]
    unfold X Y
    rw [hux, hd, sub_smul, sub_smul]
    abel
  · unfold rotLoad
    rw [pairing_mul_termRow _ _ (S.anc_mem_Ao (l := i) (by omega)) (S.anc_mem_Ao hj),
      S.X_eq_anc x hq (l := i) (by omega), S.X_eq_anc x hq hj, hux, inner_sub_right]
    rfl

/-! ### The list of pairs (Lemma 6.4) -/

/-- A pair `i < j` is uniform if `σ_i = ⋯ = σ_{j-1}`. -/
def IsUniform (i j : ℕ) : Prop := ∀ k, i ≤ k → k < j → S.σ k = S.σ i

noncomputable instance (i j : ℕ) : Decidable (S.IsUniform i j) := Classical.dec _

theorem isUniform_of_const {i j : ℕ} (h : ∀ k, i ≤ k → S.σ k = S.σ i) : S.IsUniform i j :=
  fun k hk _ => h k hk

theorem not_isUniform_of_turn {i j : ℕ} (hij : i + 2 ≤ j) (h0 : i = 0) (hσ0 : S.σ 0 = S.ε)
    (h1 : ∀ k, 1 ≤ k → S.σ k = -S.ε) : ¬ S.IsUniform i j := by
  intro hu
  subst h0
  have := hu 1 (by omega) (by omega)
  rw [h1 1 le_rfl, hσ0] at this
  exact S.ε_ne_zero (by linarith)

/-- **Normal form of a pair** (`regime` together with uniformity). -/
theorem regime' {i j : ℕ} (hij : i + 2 ≤ j) :
    (S.IsUniform i j ∧ (∀ k, i ≤ k → S.σ k = S.σ i) ∧ S.rr i j = (j - i) * kk (S.σ i)) ∨
    (¬ S.IsUniform i j ∧ 3 ∣ S.m ∧ i = 0 ∧ S.σ 0 = S.ε ∧ (∀ k, 1 ≤ k → S.σ k = -S.ε) ∧
      S.rr i j = kk S.ε + (j - 1) * kk (-S.ε)) := by
  rcases S.regime hij with ⟨h1, h2⟩ | ⟨h1, h2, h3, h4, h5⟩
  · exact Or.inl ⟨S.isUniform_of_const h1, h1, h2⟩
  · exact Or.inr ⟨S.not_isUniform_of_turn hij h2 h3 h4, h1, h2, h3, h4, h5⟩

/-- The weights of a pair all of whose steps have the sign `σ_i`. -/
theorem c_uniform {i j : ℕ} (hij : i + 2 ≤ j) (hσ : ∀ k, i ≤ k → S.σ k = S.σ i) {l : ℕ}
    (hl1 : i ≤ l) (hl2 : l ≤ j) :
    S.c i j l = if l = i ∨ l = j then S.κ i j / 2 - S.τ i j * S.σ i / 2
      else -(S.τ i j * S.σ i) := by
  by_cases h1 : l = i
  · rw [if_pos (Or.inl h1), h1, S.c_left]
  by_cases h2 : l = j
  · rw [if_pos (Or.inr h2), h2, S.c_right (i := i) (j := j) (by omega), hσ (j - 1) (by omega)]
  rw [if_neg (not_or.2 ⟨h1, h2⟩), S.c_mid (i := i) (j := j) (l := l) (by omega) (by omega),
    hσ (l - 1) (by omega), hσ l (by omega)]
  ring

/-- The weights of a pair across the turn. -/
theorem c_turn {j : ℕ} (hj : 2 ≤ j) (hσ0 : S.σ 0 = S.ε) (hσ : ∀ k, 1 ≤ k → S.σ k = -S.ε) :
    S.c 0 j 0 = S.κ 0 j / 2 - S.τ 0 j * S.ε / 2 ∧ S.c 0 j 1 = 0 ∧
      (∀ l, 2 ≤ l → l < j → S.c 0 j l = S.τ 0 j * S.ε) ∧
      S.c 0 j j = S.κ 0 j / 2 + S.τ 0 j * S.ε / 2 := by
  refine ⟨by rw [S.c_left, hσ0], ?_, fun l h1 h2 => ?_, ?_⟩
  · rw [S.c_mid (i := 0) (j := j) (l := 1) (by omega) (by omega), show 1 - 1 = 0 from rfl, hσ0,
      hσ 1 le_rfl]
    ring
  · rw [S.c_mid (i := 0) (j := j) (l := l) (by omega) h2, hσ (l - 1) (by omega), hσ l (by omega)]
    ring
  · rw [S.c_right (i := 0) (j := j) (by omega), hσ (j - 1) (by omega)]
    ring

theorem ε_sq : S.ε * S.ε = 1 := by
  rcases S.ε_cases with h | h <;> rw [h] <;> norm_num

/-- The types of Lemma 6.4. -/
inductive PairType
  | U0 | U1 | U5 | T1 | T2 | T3
  deriving DecidableEq

/-- The conditions of the table of Lemma 6.4 (congruences modulo `6`); "turn" means a pair that is
not uniform, that is, a pair `0 < j` across the turn of the walk with a turn. -/
def HasType (i j : ℕ) : PairType → Prop
  | .U0 => S.IsUniform i j ∧ (j - i) % 6 = 0
  | .U1 => S.IsUniform i j ∧ (j - i) % 6 = 1 ∧ 7 ≤ j - i
  | .U5 => S.IsUniform i j ∧ (j - i) % 6 = 5
  | .T1 => ¬ S.IsUniform i j ∧ j % 6 = 1 ∧ 7 ≤ j
  | .T2 => ¬ S.IsUniform i j ∧ j % 6 = 2
  | .T3 => ¬ S.IsUniform i j ∧ j % 6 = 3

/-- In the walk with a turn, a pair that is not uniform has `i = 0` and `j ≥ 2`. -/
theorem not_isUniform {i j : ℕ} (hij : i + 2 ≤ j) (hj : j ≤ S.m) (h : ¬ S.IsUniform i j) :
    3 ∣ S.m ∧ i = 0 ∧ (∀ k, 1 ≤ k → k < S.m → S.σ k = S.pairSign i j) ∧
      S.σ 0 = -S.pairSign i j := by
  rcases S.regime' hij with ⟨hu, -⟩ | ⟨-, h3, rfl, h0, h1, -⟩
  · exact absurd hu h
  · have hps : S.pairSign 0 j = -S.ε := h1 (j - 1) (by omega)
    exact ⟨h3, rfl, fun k hk _ => by rw [hps, h1 k hk], by rw [hps, h0, neg_neg]⟩

/-- **Lemma 6.4**: the coincident and unit pairs are exactly the pairs of the six types. -/
theorem pairList_iff {i j : ℕ} (hij : i + 2 ≤ j) (hj : j ≤ S.m) :
    (S.IsCoincident i j ∨ S.IsUnitPair i j) ↔ ∃ T, S.HasType i j T := by
  have hle : i ≤ j := by omega
  rw [S.isCoincident_iff hle, S.isUnitPair_iff hle]
  have hT : (∃ T, S.HasType i j T) ↔
      (S.IsUniform i j ∧ ((j - i) % 6 = 0 ∨ ((j - i) % 6 = 1 ∧ 7 ≤ j - i) ∨ (j - i) % 6 = 5)) ∨
        (¬ S.IsUniform i j ∧ ((j % 6 = 1 ∧ 7 ≤ j) ∨ j % 6 = 2 ∨ j % 6 = 3)) := by
    constructor
    · rintro ⟨T, hT⟩
      cases T
      · exact Or.inl ⟨hT.1, Or.inl hT.2⟩
      · exact Or.inl ⟨hT.1, Or.inr (Or.inl hT.2)⟩
      · exact Or.inl ⟨hT.1, Or.inr (Or.inr hT.2)⟩
      · exact Or.inr ⟨hT.1, Or.inl hT.2⟩
      · exact Or.inr ⟨hT.1, Or.inr (Or.inl hT.2)⟩
      · exact Or.inr ⟨hT.1, Or.inr (Or.inr hT.2)⟩
    · rintro (⟨hu, h | h | h⟩ | ⟨hu, h | h | h⟩)
      · exact ⟨.U0, hu, h⟩
      · exact ⟨.U1, hu, h⟩
      · exact ⟨.U5, hu, h⟩
      · exact ⟨.T1, hu, h⟩
      · exact ⟨.T2, hu, h⟩
      · exact ⟨.T3, hu, h⟩
  rw [hT]
  rcases S.regime' hij with ⟨hu, -, hr⟩ | ⟨hu, -, rfl, -, -, hr⟩
  · simp only [hu, true_and, not_true_eq_false, false_and, or_false]
    rcases S.σ_cases i with hs | hs <;> rw [hs] at hr <;> simp only [kk_one, kk_neg_one] at hr <;>
      constructor <;> intro hx <;> omega
  · simp only [hu, false_and, not_false_eq_true, true_and, false_or]
    rcases S.ε_cases with he | he <;> rw [he] at hr <;>
      simp only [kk_one, kk_neg_one, neg_neg] at hr <;> constructor <;> intro hx <;> omega

/-- **Lemma 6.4**: all other pairs have distance `√3` or `2`. -/
theorem pairList_other {i j : ℕ} (hij : i + 2 ≤ j) (hj : j ≤ S.m)
    (h : ¬ (S.IsCoincident i j ∨ S.IsUnitPair i j)) :
    ‖S.u0 i - S.u0 j‖ = Real.sqrt 3 ∨ ‖S.u0 i - S.u0 j‖ = 2 := by
  have hle : i ≤ j := by omega
  rw [S.isCoincident_iff hle, S.isUnitPair_iff hle] at h
  push_neg at h
  exact S.norm_sub_u0_other hle h.1 h.2.1 h.2.2

/-- **Lemma 6.4**, type (U0). -/
theorem pairList_U0 {i j : ℕ} (hij : i + 2 ≤ j) (hj : j ≤ S.m) (h : S.HasType i j .U0) :
    S.IsCoincident i j ∧ S.c i j i = -S.pairSign i j / 2 ∧ S.c i j j = -S.pairSign i j / 2 ∧
      ∀ l, i < l → l < j → S.c i j l = -S.pairSign i j := by
  obtain ⟨hu, hd⟩ := h
  have hle : i ≤ j := by omega
  obtain ⟨-, hσ, hr⟩ := (S.regime' hij).resolve_right (fun h' => h'.1 hu)
  have hps : S.pairSign i j = S.σ i := hσ (j - 1) (by omega)
  have hr6 : S.rr i j % 6 = 0 := by
    rcases S.σ_cases i with hs | hs <;> rw [hs] at hr <;>
      simp only [kk_one, kk_neg_one] at hr <;> omega
  have hκ : S.κ i j = 0 := by rw [S.κ_eq hle, if_pos hr6]
  have hτ : S.τ i j = 1 := by rw [S.τ_eq hle, if_neg (by omega)]
  refine ⟨(S.isCoincident_iff hle).2 hr6, ?_, ?_, fun l h1 h2 => ?_⟩
  · rw [S.c_uniform hij hσ le_rfl hle, if_pos (Or.inl rfl), hκ, hτ, hps]; ring
  · rw [S.c_uniform hij hσ hle le_rfl, if_pos (Or.inr rfl), hκ, hτ, hps]; ring
  · rw [S.c_uniform hij hσ h1.le h2.le, if_neg (by omega), hτ, hps]; ring

/-- **Lemma 6.4**, type (U1). -/
theorem pairList_U1 {i j : ℕ} (hij : i + 2 ≤ j) (hj : j ≤ S.m) (h : S.HasType i j .U1) :
    S.IsUnitPair i j ∧ ¬ S.IsCoincident i j ∧ S.τ i j = S.pairSign i j ∧ S.c i j i = 0 ∧
      S.c i j j = 0 ∧ ∀ l, i < l → l < j → S.c i j l = -1 := by
  obtain ⟨hu, hd, h7⟩ := h
  have hle : i ≤ j := by omega
  obtain ⟨-, hσ, hr⟩ := (S.regime' hij).resolve_right (fun h' => h'.1 hu)
  have hps : S.pairSign i j = S.σ i := hσ (j - 1) (by omega)
  have hτσ : S.τ i j = S.σ i ∧ (S.rr i j % 6 = 1 ∨ S.rr i j % 6 = 5) := by
    rcases S.σ_cases i with hs | hs <;> rw [hs] at hr ⊢ <;> simp only [kk_one, kk_neg_one] at hr
    · exact ⟨by rw [S.τ_eq hle, if_neg (by omega)], Or.inl (by omega)⟩
    · exact ⟨by rw [S.τ_eq hle, if_pos (by omega)], Or.inr (by omega)⟩
  have hunit : S.IsUnitPair i j := (S.isUnitPair_iff hle).2 hτσ.2
  have hκ : S.κ i j = 1 := S.κ_of_unit hunit
  have hσ2 := S.σ_sq i
  refine ⟨hunit, S.not_coincident_of_unit hunit, by rw [hps]; exact hτσ.1, ?_, ?_,
    fun l h1 h2 => ?_⟩
  · rw [S.c_uniform hij hσ le_rfl hle, if_pos (Or.inl rfl), hκ, hτσ.1]
    linear_combination (-1 / 2 : ℝ) * hσ2
  · rw [S.c_uniform hij hσ hle le_rfl, if_pos (Or.inr rfl), hκ, hτσ.1]
    linear_combination (-1 / 2 : ℝ) * hσ2
  · rw [S.c_uniform hij hσ h1.le h2.le, if_neg (by omega), hτσ.1]
    linear_combination (-1 : ℝ) * hσ2

/-- **Lemma 6.4**, type (U5). -/
theorem pairList_U5 {i j : ℕ} (hij : i + 2 ≤ j) (hj : j ≤ S.m) (h : S.HasType i j .U5) :
    S.IsUnitPair i j ∧ ¬ S.IsCoincident i j ∧ S.τ i j = -S.pairSign i j ∧
      ∀ l, i ≤ l → l ≤ j → S.c i j l = 1 := by
  obtain ⟨hu, hd⟩ := h
  have hle : i ≤ j := by omega
  obtain ⟨-, hσ, hr⟩ := (S.regime' hij).resolve_right (fun h' => h'.1 hu)
  have hps : S.pairSign i j = S.σ i := hσ (j - 1) (by omega)
  have hτσ : S.τ i j = -S.σ i ∧ (S.rr i j % 6 = 1 ∨ S.rr i j % 6 = 5) := by
    rcases S.σ_cases i with hs | hs <;> rw [hs] at hr ⊢ <;> simp only [kk_one, kk_neg_one] at hr
    · exact ⟨by rw [S.τ_eq hle, if_pos (by omega)], Or.inr (by omega)⟩
    · exact ⟨by rw [S.τ_eq hle, if_neg (by omega), neg_neg], Or.inl (by omega)⟩
  have hunit : S.IsUnitPair i j := (S.isUnitPair_iff hle).2 hτσ.2
  have hκ : S.κ i j = 1 := S.κ_of_unit hunit
  have hσ2 := S.σ_sq i
  refine ⟨hunit, S.not_coincident_of_unit hunit, by rw [hps]; exact hτσ.1, fun l h1 h2 => ?_⟩
  rw [S.c_uniform hij hσ h1 h2]
  split_ifs
  · rw [hκ, hτσ.1]; linear_combination (1 / 2 : ℝ) * hσ2
  · rw [hτσ.1]; linear_combination hσ2

/-- **Lemma 6.4**, type (T1) (in the orientation of Definition 6.1, `τ = 1` and `σ = -1`). -/
theorem pairList_T1 {i j : ℕ} (hij : i + 2 ≤ j) (hj : j ≤ S.m) (h : S.HasType i j .T1) :
    i = 0 ∧ S.IsUnitPair i j ∧ ¬ S.IsCoincident i j ∧ S.τ i j = -S.pairSign i j ∧
      S.c i j 0 = 0 ∧ S.c i j 1 = 0 ∧ ∀ l, 2 ≤ l → l ≤ j → S.c i j l = 1 := by
  obtain ⟨hu, hd, h7⟩ := h
  obtain ⟨-, -, rfl, h0, h1, hr⟩ := (S.regime' hij).resolve_left (fun h' => hu h'.1)
  have hle : 0 ≤ j := Nat.zero_le _
  have hps : S.pairSign 0 j = -S.ε := h1 (j - 1) (by omega)
  have hτ : S.τ 0 j = S.ε ∧ (S.rr 0 j % 6 = 1 ∨ S.rr 0 j % 6 = 5) := by
    rcases S.ε_cases with he | he <;> rw [he] at hr ⊢ <;>
      simp only [kk_one, kk_neg_one, neg_neg] at hr
    · exact ⟨by rw [S.τ_eq hle, if_neg (by omega)], Or.inl (by omega)⟩
    · exact ⟨by rw [S.τ_eq hle, if_pos (by omega)], Or.inr (by omega)⟩
  have hunit := (S.isUnitPair_iff hle).2 hτ.2
  have hκ := S.κ_of_unit hunit
  obtain ⟨c0, c1, cmid, cj⟩ := S.c_turn (by omega) h0 h1
  have hε2 := S.ε_sq
  refine ⟨rfl, hunit, S.not_coincident_of_unit hunit, by rw [hps, hτ.1, neg_neg], ?_, c1,
    fun l hl2 hlj => ?_⟩
  · rw [c0, hκ, hτ.1]; linear_combination (-1 / 2 : ℝ) * hε2
  · rcases lt_or_eq_of_le hlj with hlt | heq
    · rw [cmid l hl2 hlt, hτ.1]; exact hε2
    · rw [heq, cj, hκ, hτ.1]; linear_combination (1 / 2 : ℝ) * hε2

/-- **Lemma 6.4**, type (T2) (in the orientation of Definition 6.1, `σ = -1`). -/
theorem pairList_T2 {i j : ℕ} (hij : i + 2 ≤ j) (hj : j ≤ S.m) (h : S.HasType i j .T2) :
    i = 0 ∧ S.IsCoincident i j ∧ S.c i j 0 = S.pairSign i j / 2 ∧ S.c i j 1 = 0 ∧
      (∀ l, 2 ≤ l → l < j → S.c i j l = -S.pairSign i j) ∧ S.c i j j = -S.pairSign i j / 2 := by
  obtain ⟨hu, hd⟩ := h
  obtain ⟨-, -, rfl, h0, h1, hr⟩ := (S.regime' hij).resolve_left (fun h' => hu h'.1)
  have hps : S.pairSign 0 j = -S.ε := h1 (j - 1) (by omega)
  have hr6 : S.rr 0 j % 6 = 0 := by
    rcases S.ε_cases with he | he <;> rw [he] at hr <;>
      simp only [kk_one, kk_neg_one, neg_neg] at hr <;> omega
  have hc := (S.isCoincident_iff (Nat.zero_le j)).2 hr6
  have hκ := S.κ_of_coincident hc
  have hτ := S.τ_of_coincident hc
  obtain ⟨c0, c1, cmid, cj⟩ := S.c_turn (by omega) h0 h1
  refine ⟨rfl, hc, by rw [c0, hκ, hτ, hps]; ring, c1,
    fun l h2 h3 => by rw [cmid l h2 h3, hτ, hps]; ring, by rw [cj, hκ, hτ, hps]; ring⟩

/-- **Lemma 6.4**, type (T3) (in the orientation of Definition 6.1, `τ = σ = -1`). -/
theorem pairList_T3 {i j : ℕ} (hij : i + 2 ≤ j) (hj : j ≤ S.m) (h : S.HasType i j .T3) :
    i = 0 ∧ S.IsUnitPair i j ∧ ¬ S.IsCoincident i j ∧ S.τ i j = S.pairSign i j ∧
      S.c i j 0 = 1 ∧ S.c i j 1 = 0 ∧ (∀ l, 2 ≤ l → l < j → S.c i j l = -1) ∧
      S.c i j j = 0 := by
  obtain ⟨hu, hd⟩ := h
  obtain ⟨-, -, rfl, h0, h1, hr⟩ := (S.regime' hij).resolve_left (fun h' => hu h'.1)
  have hle : 0 ≤ j := Nat.zero_le _
  have hps : S.pairSign 0 j = -S.ε := h1 (j - 1) (by omega)
  have hτ : S.τ 0 j = -S.ε ∧ (S.rr 0 j % 6 = 1 ∨ S.rr 0 j % 6 = 5) := by
    rcases S.ε_cases with he | he <;> rw [he] at hr ⊢ <;>
      simp only [kk_one, kk_neg_one, neg_neg] at hr
    · exact ⟨by rw [S.τ_eq hle, if_pos (by omega)], Or.inr (by omega)⟩
    · exact ⟨by rw [S.τ_eq hle, if_neg (by omega), neg_neg], Or.inl (by omega)⟩
  have hunit := (S.isUnitPair_iff hle).2 hτ.2
  have hκ := S.κ_of_unit hunit
  obtain ⟨c0, c1, cmid, cj⟩ := S.c_turn (by omega) h0 h1
  have hε2 := S.ε_sq
  refine ⟨rfl, hunit, S.not_coincident_of_unit hunit, by rw [hps]; exact hτ.1, ?_, c1,
    fun l h2 h3 => ?_, ?_⟩
  · rw [c0, hκ, hτ.1]; linear_combination (1 / 2 : ℝ) * hε2
  · rw [cmid l h2 h3, hτ.1]; linear_combination (-1 : ℝ) * hε2
  · rw [cj, hκ, hτ.1]; linear_combination (-1 / 2 : ℝ) * hε2

/-- **Lemma 6.4**, last sentence: a participating position `l ≠ 0` has `c_l = -τσ`, except the
ends of a coincident pair, where `c_l = -½τσ`. -/
theorem pairList_weight {i j : ℕ} (hij : i + 2 ≤ j) (hj : j ≤ S.m)
    (hk : S.IsCoincident i j ∨ S.IsUnitPair i j) {l : ℕ} (hl : S.Participates i j l)
    (hl0 : l ≠ 0) :
    (S.IsCoincident i j ∧ (l = i ∨ l = j) ∧ S.c i j l = -(S.τ i j * S.pairSign i j) / 2) ∨
      (¬ (S.IsCoincident i j ∧ (l = i ∨ l = j)) ∧ S.c i j l = -(S.τ i j * S.pairSign i j)) := by
  obtain ⟨hil, hlj, hcl⟩ := hl
  have hle : i ≤ j := by omega
  rcases S.regime' hij with ⟨-, hσ, -⟩ | ⟨-, -, rfl, h0, h1, -⟩
  · have hps : S.pairSign i j = S.σ i := hσ (j - 1) (by omega)
    rw [hps]
    have hcl' := S.c_uniform hij hσ hil hlj
    rcases hk with hc | hu
    · have hκ := S.κ_of_coincident hc
      have hτ := S.τ_of_coincident hc
      by_cases hend : l = i ∨ l = j
      · left
        refine ⟨hc, hend, ?_⟩
        rw [hcl', if_pos hend, hκ, hτ]; ring
      · right
        refine ⟨fun h' => hend h'.2, ?_⟩
        rw [hcl', if_neg hend]
    · right
      have hκ := S.κ_of_unit hu
      refine ⟨fun h' => S.not_coincident_of_unit hu h'.1, ?_⟩
      by_cases hend : l = i ∨ l = j
      · rw [hcl', if_pos hend, hκ] at hcl ⊢
        rcases S.τ_cases hle with ht | ht <;> rcases S.σ_cases i with hs | hs <;>
          rw [ht, hs] at hcl ⊢ <;> norm_num at hcl <;> norm_num
      · rw [hcl', if_neg hend]
  · have hps : S.pairSign 0 j = -S.ε := h1 (j - 1) (by omega)
    rw [hps]
    obtain ⟨c0, c1, cmid, cj⟩ := S.c_turn (by omega) h0 h1
    have hl1 : l ≠ 1 := fun h' => hcl (by rw [h', c1])
    rcases lt_or_eq_of_le hlj with hlt | heq
    · right
      refine ⟨fun h' => by rcases h'.2 with h'' | h'' <;> omega, ?_⟩
      rw [cmid l (by omega) hlt]; ring
    · rw [heq] at hcl ⊢
      rcases hk with hc | hu
      · left
        refine ⟨hc, Or.inr rfl, ?_⟩
        rw [cj, S.κ_of_coincident hc, S.τ_of_coincident hc]; ring
      · right
        refine ⟨fun h' => S.not_coincident_of_unit hu h'.1, ?_⟩
        rw [cj, S.κ_of_unit hu] at hcl ⊢
        rcases S.τ_cases (Nat.zero_le j) with ht | ht <;> rcases S.ε_cases with he | he <;>
          rw [ht, he] at hcl ⊢ <;> norm_num at hcl <;> norm_num

/-! ### Degenerate pairs (Definition 6.5) -/

/-- **Definition 6.5.** A unit pair is degenerate if its load lies in `span(ρ₀, ρₘ)`; a coincident
pair is degenerate if its load and `u_i[a_i] - u_i[a_j]` both lie in `span(ρ₀, ρₘ)`. -/
def IsDegenerate (i j : ℕ) : Prop :=
  (S.IsUnitPair i j ∧ S.pairLoad i j ∈ S.rowSpan) ∨
    (S.IsCoincident i j ∧ S.pairLoad i j ∈ S.rowSpan ∧
      termRow (S.u0 i) (S.anc i) (S.anc j) ∈ S.rowSpan)

/-- A degenerate pair `i < j`, `j - i ≥ 2`, of positions of `P`, together with the coefficients
`α, β` of its load in `span(ρ₀, ρₘ)` (the hypotheses of Proposition 6.7 and of the later
statements). -/
structure DegenPair (i j : ℕ) (α β : ℝ) : Prop where
  two_le : i + 2 ≤ j
  le_m : j ≤ S.m
  kind : S.IsUnitPair i j ∨ S.IsCoincident i j
  load : S.pairLoad i j = α • S.row0 + β • S.rowm
  coinc_row : S.IsCoincident i j → termRow (S.u0 i) (S.anc i) (S.anc j) ∈ S.rowSpan

/-- A degenerate pair has coefficients. -/
theorem IsDegenerate.exists_degenPair {i j : ℕ} (hij : i + 2 ≤ j) (hj : j ≤ S.m)
    (h : S.IsDegenerate i j) : ∃ α β, S.DegenPair i j α β := by
  rcases h with ⟨hu, hW⟩ | ⟨hc, hW, hr⟩
  · obtain ⟨α, β, hab⟩ := (S.mem_rowSpan_iff _).1 hW
    exact ⟨α, β, hij, hj, Or.inl hu, hab.symm,
      fun hc => absurd hc (S.not_coincident_of_unit hu)⟩
  · obtain ⟨α, β, hab⟩ := (S.mem_rowSpan_iff _).1 hW
    exact ⟨α, β, hij, hj, Or.inr hc, hab.symm, fun _ => hr⟩

/-! ### Antipodal pairs and triples (the paragraph after Definition 6.5) -/

/-- The positions of `O` form an antipodal pair: two positions with opposite vectors. -/
def FormsAntipodal (O : Finset ℕ) : Prop :=
  ∃ l l', l < l' ∧ O = {l, l'} ∧ S.u0 l' = -S.u0 l

/-- The positions of `O` form a triple with orientation `e = ±1`: `l₁ < l₂ < l₃` with
`u_{l₂} = Rot(e 120°) u_{l₁}` and `u_{l₃} = Rot(e 120°) u_{l₂}`. -/
def FormsTriple (O : Finset ℕ) (e : ℝ) : Prop :=
  ∃ l₁ l₂ l₃, l₁ < l₂ ∧ l₂ < l₃ ∧ O = {l₁, l₂, l₃} ∧
    S.u0 l₂ = rot (e * (2 * Real.pi / 3)) * S.u0 l₁ ∧
    S.u0 l₃ = rot (e * (2 * Real.pi / 3)) * S.u0 l₂

/-- Unit vectors with sum zero, at most three of them: an antipodal pair or a triple. -/
theorem antipodal_or_triple_of_sum_eq_zero (O : Finset ℕ) (hO : O.Nonempty) (h3 : O.card ≤ 3)
    (hsum : ∑ l ∈ O, S.u0 l = 0) :
    S.FormsAntipodal O ∨ S.FormsTriple O 1 ∨ S.FormsTriple O (-1) := by
  have hc : O.card = 1 ∨ O.card = 2 ∨ O.card = 3 := by
    have := hO.card_pos
    omega
  rcases hc with h1 | h2 | h3'
  · obtain ⟨l, rfl⟩ := Finset.card_eq_one.1 h1
    rw [Finset.sum_singleton] at hsum
    exact absurd hsum (S.u0_ne_zero l)
  · obtain ⟨x, y, hxy, rfl⟩ := Finset.card_eq_two.1 h2
    rw [Finset.sum_pair hxy] at hsum
    left
    rcases lt_or_gt_of_ne hxy with hlt | hlt
    · exact ⟨x, y, hlt, rfl, by linear_combination hsum⟩
    · exact ⟨y, x, hlt, Finset.pair_comm x y, by linear_combination hsum⟩
  · obtain ⟨l₁, l₂, l₃, h12, h23, rfl⟩ := exists_sorted_three h3'
    have hn : l₁ ∉ ({l₂, l₃} : Finset ℕ) := by
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
      omega
    rw [Finset.sum_insert hn, Finset.sum_pair (by omega)] at hsum
    rcases unit_triple (S.norm_u0 l₁) (S.norm_u0 l₂) (S.norm_u0 l₃)
        (by linear_combination hsum) with ⟨k1, k2⟩ | ⟨k1, k2⟩
    · right; left
      exact ⟨l₁, l₂, l₃, h12, h23, rfl, by rw [rot_two_thirds]; exact k1,
        by rw [rot_two_thirds]; exact k2⟩
    · right; right
      exact ⟨l₁, l₂, l₃, h12, h23, rfl, by rw [rot_neg_two_thirds]; exact k1,
        by rw [rot_neg_two_thirds]; exact k2⟩

/-- After Definition 6.5: if all steps between `l₁` and `l₃` have the sign `σ`, consecutive elements
of a forward triple (`e = σ`) differ by `2` modulo `6`, and by at least `8` if they are occupied by
the same anchor; for a reverse triple (`e = -σ`) they differ by `4` modulo `6`. -/
theorem triple_gaps {O : Finset ℕ} {e : ℝ} (he : e = 1 ∨ e = -1) {l₁ l₂ l₃ : ℕ} (h12 : l₁ < l₂)
    (h23 : l₂ < l₃) (hO : O = {l₁, l₂, l₃}) (hT : S.FormsTriple O e) (hl₃ : l₃ ≤ S.m)
    (hunif : ∀ k, l₁ ≤ k → k < l₃ → S.σ k = S.σ l₁) :
    (e = S.σ l₁ → (l₂ - l₁) % 6 = 2 ∧ (l₃ - l₂) % 6 = 2) ∧
      (e = -S.σ l₁ → (l₂ - l₁) % 6 = 4 ∧ (l₃ - l₂) % 6 = 4) ∧
      (∀ y, S.Occupies y l₁ → S.Occupies y l₂ → S.Occupies y l₃ → e = S.σ l₁ →
        8 ≤ l₂ - l₁ ∧ 8 ≤ l₃ - l₂) := by
  obtain ⟨m₁, m₂, m₃, g12, g23, hOm, hr1, hr2⟩ := hT
  obtain ⟨e1, e2, e3⟩ := sorted_three_unique h12 h23 g12 g23 (hO.symm.trans hOm)
  rw [← e1, ← e2] at hr1
  rw [← e2, ← e3] at hr2
  have r1 := S.rr_of_const h12.le (s := S.σ l₁) (fun k hk1 hk2 => hunif k hk1 (by omega))
  have r2 := S.rr_of_const h23.le (s := S.σ l₁) (fun k hk1 hk2 => hunif k (by omega) hk2)
  have g : ∀ y, S.Occupies y l₁ → S.Occupies y l₂ → S.Occupies y l₃ →
      l₁ + 3 ≤ l₂ ∧ l₂ + 3 ≤ l₃ :=
    fun y o1 o2 o3 => ⟨S.gap_three o1 o2 h12, S.gap_three o2 o3 h23⟩
  rcases he with rfl | rfl
  · rw [rot_two_thirds] at hr1 hr2
    have q1 := S.rr_mod_of_eq h12.le hr1
    have q2 := S.rr_mod_of_eq h23.le hr2
    rcases S.σ_cases l₁ with hs | hs <;> rw [hs] at r1 r2 ⊢ <;>
      simp only [kk_one, kk_neg_one] at r1 r2
    · refine ⟨fun _ => ⟨by omega, by omega⟩, fun h => by norm_num at h,
        fun y o1 o2 o3 _ => ?_⟩
      have := g y o1 o2 o3
      omega
    · exact ⟨fun h => by norm_num at h, fun _ => ⟨by omega, by omega⟩,
        fun y _ _ _ h => by norm_num at h⟩
  · rw [rot_neg_two_thirds] at hr1 hr2
    have q1 := S.rr_mod_of_eq h12.le hr1
    have q2 := S.rr_mod_of_eq h23.le hr2
    rcases S.σ_cases l₁ with hs | hs <;> rw [hs] at r1 r2 ⊢ <;>
      simp only [kk_one, kk_neg_one] at r1 r2
    · exact ⟨fun h => by norm_num at h, fun _ => ⟨by omega, by omega⟩,
        fun y _ _ _ h => by norm_num at h⟩
    · refine ⟨fun _ => ⟨by omega, by omega⟩, fun h => by norm_num at h,
        fun y o1 o2 o3 _ => ?_⟩
      have := g y o1 o2 o3
      omega

end DenseSetting

end FaithfulUnitDistance
