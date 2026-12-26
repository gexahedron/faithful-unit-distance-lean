module

public import FaithfulUnitDistance.DenseWalk.SpanCriterion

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
* Definition 6.5 (`IsDegenerate`), antipodal pairs and triples (lines 2388–2402).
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

/-- **(29)** For every velocity vector `q` (not only for flexes): for a unit pair the sum equals
`(u_i - u_j) · (q_{s_i} - q_{s_j})`, for a coincident pair it equals `-(√3/2)(Y_i - Y_j)`. -/
theorem pair_identity {i j : ℕ} (hij : i + 2 ≤ j) (hj : j ≤ S.m)
    (hk : S.IsUnitPair i j ∨ S.IsCoincident i j) (x : ι → ℝ) (q : V → ℂ) :
    S.τ i j * ∑ l ∈ Ico i j, S.σ l * S.E x q l + ∑ l ∈ Icc i j, S.c i j l * S.X x q l =
      if S.IsCoincident i j then -(Real.sqrt 3 / 2) * (S.Y x q i - S.Y x q j)
      else ⟪S.u x i - S.u x j, q (S.s i) - q (S.s j)⟫_ℝ := by
  sorry

/-- **Lemma 6.3**, unit pairs. -/
theorem firstOrder_unit {i j : ℕ} (hij : i + 2 ≤ j) (hj : j ≤ S.m) (h : S.IsUnitPair i j)
    (x : ι → ℝ) {q : V → ℂ} (hq : q ∈ flexSpace G (S.p0 x)) :
    ⟪S.u x i - S.u x j, q (S.s i) - q (S.s j)⟫_ℝ = ∑ l ∈ Icc i j, S.c i j l * S.X x q l ∧
      ∑ l ∈ Icc i j, S.c i j l * S.X x q l = pairing S.Ao (S.rotLoad x (S.pairLoad i j)) q := by
  sorry

/-- **Lemma 6.3**, coincident pairs. -/
theorem firstOrder_coincident {i j : ℕ} (hij : i + 2 ≤ j) (hj : j ≤ S.m)
    (h : S.IsCoincident i j) (x : ι → ℝ) {q : V → ℂ} (hq : q ∈ flexSpace G (S.p0 x)) :
    q (S.s i) - q (S.s j) =
        (S.X x q i - S.X x q j) • S.u x i + (S.Y x q i - S.Y x q j) • (Complex.I * S.u x i) ∧
      S.X x q i - S.X x q j =
        pairing S.Ao (S.rotLoad x (termRow (S.u0 i) (S.anc i) (S.anc j))) q ∧
      -(Real.sqrt 3 / 2) * (S.Y x q i - S.Y x q j) = ∑ l ∈ Icc i j, S.c i j l * S.X x q l ∧
      ∑ l ∈ Icc i j, S.c i j l * S.X x q l = pairing S.Ao (S.rotLoad x (S.pairLoad i j)) q := by
  sorry

/-! ### The list of pairs (Lemma 6.4) -/

/-- A pair `i < j` is uniform if `σ_i = ⋯ = σ_{j-1}`. -/
def IsUniform (i j : ℕ) : Prop := ∀ k, i ≤ k → k < j → S.σ k = S.σ i

noncomputable instance (i j : ℕ) : Decidable (S.IsUniform i j) := Classical.dec _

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
  sorry

/-- **Lemma 6.4**: the coincident and unit pairs are exactly the pairs of the six types. -/
theorem pairList_iff {i j : ℕ} (hij : i + 2 ≤ j) (hj : j ≤ S.m) :
    (S.IsCoincident i j ∨ S.IsUnitPair i j) ↔ ∃ T, S.HasType i j T := by
  sorry

/-- **Lemma 6.4**: all other pairs have distance `√3` or `2`. -/
theorem pairList_other {i j : ℕ} (hij : i + 2 ≤ j) (hj : j ≤ S.m)
    (h : ¬ (S.IsCoincident i j ∨ S.IsUnitPair i j)) :
    ‖S.u0 i - S.u0 j‖ = Real.sqrt 3 ∨ ‖S.u0 i - S.u0 j‖ = 2 := by
  sorry

/-- **Lemma 6.4**, type (U0). -/
theorem pairList_U0 {i j : ℕ} (hij : i + 2 ≤ j) (hj : j ≤ S.m) (h : S.HasType i j .U0) :
    S.IsCoincident i j ∧ S.c i j i = -S.pairSign i j / 2 ∧ S.c i j j = -S.pairSign i j / 2 ∧
      ∀ l, i < l → l < j → S.c i j l = -S.pairSign i j := by
  sorry

/-- **Lemma 6.4**, type (U1). -/
theorem pairList_U1 {i j : ℕ} (hij : i + 2 ≤ j) (hj : j ≤ S.m) (h : S.HasType i j .U1) :
    S.IsUnitPair i j ∧ ¬ S.IsCoincident i j ∧ S.τ i j = S.pairSign i j ∧ S.c i j i = 0 ∧
      S.c i j j = 0 ∧ ∀ l, i < l → l < j → S.c i j l = -1 := by
  sorry

/-- **Lemma 6.4**, type (U5). -/
theorem pairList_U5 {i j : ℕ} (hij : i + 2 ≤ j) (hj : j ≤ S.m) (h : S.HasType i j .U5) :
    S.IsUnitPair i j ∧ ¬ S.IsCoincident i j ∧ S.τ i j = -S.pairSign i j ∧
      ∀ l, i ≤ l → l ≤ j → S.c i j l = 1 := by
  sorry

/-- **Lemma 6.4**, type (T1) (in the orientation of Definition 6.1, `τ = 1` and `σ = -1`). -/
theorem pairList_T1 {i j : ℕ} (hij : i + 2 ≤ j) (hj : j ≤ S.m) (h : S.HasType i j .T1) :
    i = 0 ∧ S.IsUnitPair i j ∧ ¬ S.IsCoincident i j ∧ S.τ i j = -S.pairSign i j ∧
      S.c i j 0 = 0 ∧ S.c i j 1 = 0 ∧ ∀ l, 2 ≤ l → l ≤ j → S.c i j l = 1 := by
  sorry

/-- **Lemma 6.4**, type (T2) (in the orientation of Definition 6.1, `σ = -1`). -/
theorem pairList_T2 {i j : ℕ} (hij : i + 2 ≤ j) (hj : j ≤ S.m) (h : S.HasType i j .T2) :
    i = 0 ∧ S.IsCoincident i j ∧ S.c i j 0 = S.pairSign i j / 2 ∧ S.c i j 1 = 0 ∧
      (∀ l, 2 ≤ l → l < j → S.c i j l = -S.pairSign i j) ∧ S.c i j j = -S.pairSign i j / 2 := by
  sorry

/-- **Lemma 6.4**, type (T3) (in the orientation of Definition 6.1, `τ = σ = -1`). -/
theorem pairList_T3 {i j : ℕ} (hij : i + 2 ≤ j) (hj : j ≤ S.m) (h : S.HasType i j .T3) :
    i = 0 ∧ S.IsUnitPair i j ∧ ¬ S.IsCoincident i j ∧ S.τ i j = S.pairSign i j ∧
      S.c i j 0 = 1 ∧ S.c i j 1 = 0 ∧ (∀ l, 2 ≤ l → l < j → S.c i j l = -1) ∧
      S.c i j j = 0 := by
  sorry

/-- **Lemma 6.4**, last sentence: a participating position `l ≠ 0` has `c_l = -τσ`, except the
ends of a coincident pair, where `c_l = -½τσ`. -/
theorem pairList_weight {i j : ℕ} (hij : i + 2 ≤ j) (hj : j ≤ S.m)
    (hk : S.IsCoincident i j ∨ S.IsUnitPair i j) {l : ℕ} (hl : S.Participates i j l)
    (hl0 : l ≠ 0) :
    (S.IsCoincident i j ∧ (l = i ∨ l = j) ∧ S.c i j l = -(S.τ i j * S.pairSign i j) / 2) ∨
      (¬ (S.IsCoincident i j ∧ (l = i ∨ l = j)) ∧ S.c i j l = -(S.τ i j * S.pairSign i j)) := by
  sorry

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
  sorry

/-! ### Antipodal pairs and triples (lines 2388–2402) -/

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
  sorry

/-- Lines 2399–2402: if all steps between `l₁` and `l₃` have the sign `σ`, consecutive elements
of a forward triple (`e = σ`) differ by `2` modulo `6`, and by at least `8` if they are occupied by
the same anchor; for a reverse triple (`e = -σ`) they differ by `4` modulo `6`. -/
theorem triple_gaps {O : Finset ℕ} {e : ℝ} (he : e = 1 ∨ e = -1) {l₁ l₂ l₃ : ℕ} (h12 : l₁ < l₂)
    (h23 : l₂ < l₃) (hO : O = {l₁, l₂, l₃}) (hT : S.FormsTriple O e) (hl₃ : l₃ ≤ S.m)
    (hunif : ∀ k, l₁ ≤ k → k < l₃ → S.σ k = S.σ l₁) :
    (e = S.σ l₁ → (l₂ - l₁) % 6 = 2 ∧ (l₃ - l₂) % 6 = 2) ∧
      (e = -S.σ l₁ → (l₂ - l₁) % 6 = 4 ∧ (l₃ - l₂) % 6 = 4) ∧
      (∀ y, S.Occupies y l₁ → S.Occupies y l₂ → S.Occupies y l₃ → e = S.σ l₁ →
        8 ≤ l₂ - l₁ ∧ 8 ≤ l₃ - l₂) := by
  sorry

end DenseSetting

end FaithfulUnitDistance
