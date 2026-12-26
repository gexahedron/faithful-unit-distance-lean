module

public import FaithfulUnitDistance.DenseWalk.TwoAnchors

@[expose] public section

/-!
# Opposite pairs and the interval `I` (Sections 7.1–7.2: (40)–(43), Lemma 7.3)

An opposite pair is `(i, j) = (0, l)` or `(l, m)` with `0 < l < m` and `u_l = -u_t`, where `t` is
the terminal `s₀` (position `0`) or `sₘ` (position `m`), with anchors `x, x'` (`oppX`, `oppX'`).
Its weights are those of (25) for coincident pairs (`weight 0 1`), and only `i < k < j` can
participate.
-/

namespace FaithfulUnitDistance

namespace DenseSetting

open SimpleGraph Finset Complex Filter Topology
open scoped InnerProductSpace ComplexConjugate

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
  {ι : Type*} [Fintype ι] (S : DenseSetting G ι)

/-- The inner position `l` of an opposite pair. -/
def oppInner (i j : ℕ) : ℕ := if i = 0 then j else i

/-- The position of the terminal `t` of an opposite pair. -/
def oppTerm (i _j : ℕ) : ℕ := if i = 0 then 0 else S.m

/-- The first anchor `x` of the terminal of an opposite pair. -/
def oppX (i : ℕ) : V := if i = 0 then S.a else S.b

/-- The second anchor `x'` of the terminal of an opposite pair. -/
def oppX' (i : ℕ) : V := if i = 0 then S.a' else S.b'

/-- An opposite pair (Section 7.2). -/
structure OppPair (i j : ℕ) : Prop where
  lt : i < j
  le_m : j ≤ S.m
  shape : (i = 0 ∧ j < S.m) ∨ (0 < i ∧ j = S.m)
  opp : S.u0 j = -S.u0 i

/-- **(40)** The functional `ℓ(q) = -(√3/2) J u_i · (q_{s_i} + q_{s_j} - q_x - q_{x'})`. -/
noncomputable def oppFunctional (x : ι → ℝ) (i j : ℕ) (q : V → ℂ) : ℝ :=
  -(Real.sqrt 3 / 2) *
    ⟪Complex.I * S.u x i, q (S.s i) + q (S.s j) - q (S.oppX i) - q (S.oppX' i)⟫_ℝ

/-- **(42)** The load `Z = Σ_{k=i}^{j} c_k u_k[a_k] + (√3/2)(J u_i[x] + J u_i[x'])`, at phase
`0`, with the weights of coincident pairs. -/
noncomputable def oppLoad (i j : ℕ) : V → ℂ :=
  (∑ k ∈ Icc i j, S.weight 0 1 i j k • single (S.anc k) (S.u0 k)) +
    (Real.sqrt 3 / 2) • (single (S.oppX i) (Complex.I * S.u0 i) +
      single (S.oppX' i) (Complex.I * S.u0 i))

open Classical in
/-- The participating positions of an opposite pair: `i < k < j` with `c_k ≠ 0`. -/
noncomputable def oppPartSet (i j : ℕ) : Finset ℕ :=
  (Ioo i j).filter (fun k => S.weight 0 1 i j k ≠ 0)

/-- A degenerate opposite pair, with the coefficients of `Z` in `span(ρ₀, ρₘ)`. -/
structure DegenOpp (i j : ℕ) (α β : ℝ) : Prop where
  lt : i < j
  le_m : j ≤ S.m
  shape : (i = 0 ∧ j < S.m) ∨ (0 < i ∧ j = S.m)
  opp : S.u0 j = -S.u0 i
  adj : G.Adj (S.s (oppInner i j)) (S.oppX i) ∨ G.Adj (S.s (oppInner i j)) (S.oppX' i)
  load : S.oppLoad i j = α • S.row0 + β • S.rowm

theorem DegenOpp.oppPair {i j : ℕ} {α β : ℝ} (h : S.DegenOpp i j α β) : S.OppPair i j :=
  ⟨h.lt, h.le_m, h.shape, h.opp⟩

/-- The second-order form of a degenerate opposite pair (Lemma 7.3). -/
noncomputable def PhiOpp (i j : ℕ) (x : ι → ℝ) (q : V → ℂ) : ℝ := S.PhiGen 0 1 0 0 i j x q

/-- Section 7.2: the opposite pairs and their weights. They are the uniform pairs with
`j - i ≡ 3 (mod 6)`, with `c_k = -σ` for `i < k < j`, and the pairs `(0, j)` across the turn with
`j ≡ 5 (mod 6)`, with `c₁ = 0` and `c_k = -σ` for `1 < k < j`. -/
theorem oppList {i j : ℕ} (h : S.OppPair i j) :
    (S.IsUniform i j ∧ (j - i) % 6 = 3 ∧
        ∀ k, i < k → k < j → S.weight 0 1 i j k = -S.pairSign i j) ∨
      (¬ S.IsUniform i j ∧ i = 0 ∧ j % 6 = 5 ∧ S.weight 0 1 i j 1 = 0 ∧
        ∀ k, 1 < k → k < j → S.weight 0 1 i j k = -S.pairSign i j) := by
  sorry

/-- A degenerate opposite pair has both positions own (line 2842). -/
theorem DegenOpp.isOwn {i j : ℕ} {α β : ℝ} (h : S.DegenOpp i j α β) :
    S.IsOwn i ∧ S.IsOwn j := by
  sorry

/-- **(41)** For every velocity vector `q`. -/
theorem oppFunctional_eq {i j : ℕ} (h : S.OppPair i j) (x : ι → ℝ) (q : V → ℂ) :
    S.oppFunctional x i j q =
      ∑ k ∈ Ico i j, S.σ k * S.E x q k + ∑ k ∈ Icc i j, S.weight 0 1 i j k * S.X x q k +
        Real.sqrt 3 / 2 * ⟪Complex.I * S.u x i, q (S.oppX i) + q (S.oppX' i)⟫_ℝ := by
  sorry

/-- On flexes, `ℓ` is given by the load `Z` (after (41)). -/
theorem oppFunctional_flex {i j : ℕ} (h : S.OppPair i j) (x : ι → ℝ) {q : V → ℂ}
    (hq : q ∈ flexSpace G (S.p0 x)) :
    S.oppFunctional x i j q = pairing S.Ao (S.rotLoad x (S.oppLoad i j)) q := by
  sorry

/-- **Lemma 7.3**, the formula: along a `C²` curve in `M` whose velocity vanishes on `A_P`,
`(ℓ ∘ γ)''(0) = Φ_ij(γ'(0))`. -/
theorem oppForm {i j : ℕ} {α β : ℝ} (h : S.DegenOpp i j α β) (x : ι → ℝ) {γ : ℝ → V → ℂ}
    (hγ : ContDiffAt ℝ 2 γ 0) (hγ0 : γ 0 = S.p0 x) (hγM : ∀ᶠ t in 𝓝 0, γ t ∈ unitSet G)
    (hAP : ∀ y ∈ S.AP, deriv γ 0 y = 0) :
    deriv (deriv (fun t => S.oppFunctional x i j (γ t))) 0 = S.PhiOpp i j x (deriv γ 0) := by
  sorry

/-- **Lemma 7.3**, the conclusions of Lemma 6.8 (shape) for opposite pairs. -/
theorem opp_oneAnchor_shape {i j : ℕ} {α β : ℝ} (h : S.DegenOpp i j α β) {y : V}
    (hy : y ∉ S.AP) (hocc : (S.occIn (S.oppPartSet i j) y).Nonempty) :
    (∀ k ∈ S.occIn (S.oppPartSet i j) y, S.weight 0 1 i j k = -S.pairSign i j) ∧
      (S.FormsAntipodal (S.occIn (S.oppPartSet i j) y) ∨
        S.FormsTriple (S.occIn (S.oppPartSet i j) y) (S.pairSign i j) ∨
        S.FormsTriple (S.occIn (S.oppPartSet i j) y) (-S.pairSign i j)) := by
  sorry

/-- **Lemma 7.3**, the conclusion of Lemma 6.8 (iii) for opposite pairs. -/
theorem opp_oneAnchor_forward {i j : ℕ} {α β : ℝ} (h : S.DegenOpp i j α β) {y : V}
    (hy : y ∉ S.AP) (hT : S.FormsTriple (S.occIn (S.oppPartSet i j) y) (S.pairSign i j))
    (x : ι → ℝ) {v : ℂ} {q : V → ℂ} (hq : S.IsMotion x y v q) : S.PhiOpp i j x q = 0 := by
  sorry

/-- **Lemma 7.3**, the last assertion of Lemma 6.8 for opposite pairs. -/
theorem opp_oneAnchor_nonzero {i j : ℕ} {α β : ℝ} (h : S.DegenOpp i j α β) {y : V}
    (hy : y ∉ S.AP)
    (hAR : S.FormsAntipodal (S.occIn (S.oppPartSet i j) y) ∨
      S.FormsTriple (S.occIn (S.oppPartSet i j) y) (-S.pairSign i j)) :
    Generic (fun x => ∃ q, S.IsMotion x y (q y) q ∧ S.PhiOpp i j x q ≠ 0) := by
  sorry

/-- **Lemma 7.3**, the first assertion of Lemma 6.10 for opposite pairs. -/
theorem opp_twoAnchors_nonzero {i j : ℕ} {α β : ℝ} (h : S.DegenOpp i j α β) {y y' : V}
    (hne : y ≠ y') (hy : y ∉ S.AP) (hy' : y' ∉ S.AP)
    (hO : S.FormsTriple (S.occIn (S.oppPartSet i j) y) (S.pairSign i j))
    (hO' : S.FormsTriple (S.occIn (S.oppPartSet i j) y') (S.pairSign i j))
    (hIA : Interleave (S.occIn (S.oppPartSet i j) y) (S.occIn (S.oppPartSet i j) y') ∨
      AreAdjacent (S.occIn (S.oppPartSet i j) y) (S.occIn (S.oppPartSet i j) y')) :
    Generic (fun x => ∃ q ∈ flexSpace G (S.p0 x), S.PhiOpp i j x q ≠ 0 ∧
      ∀ z ∈ S.Ao, z ≠ y → z ≠ y' → q z = 0) := by
  sorry

/-- **Lemma 7.3**, the second assertion of Lemma 6.10 for opposite pairs. -/
theorem opp_twoAnchors_zero {i j : ℕ} {α β : ℝ} (h : S.DegenOpp i j α β) {y y' : V}
    (hne : y ≠ y') (hy : y ∉ S.AP) (hy' : y' ∉ S.AP)
    (hO : S.FormsTriple (S.occIn (S.oppPartSet i j) y) (S.pairSign i j))
    (hO' : S.FormsTriple (S.occIn (S.oppPartSet i j) y') (S.pairSign i j))
    (hn : ¬ Interleave (S.occIn (S.oppPartSet i j) y) (S.occIn (S.oppPartSet i j) y') ∧
      ¬ AreAdjacent (S.occIn (S.oppPartSet i j) y) (S.occIn (S.oppPartSet i j) y'))
    (x : ι → ℝ) {q : V → ℂ} (hq : q ∈ flexSpace G (S.p0 x))
    (hrest : ∀ z ∈ S.Ao, z ≠ y → z ≠ y' → q z = 0) : S.PhiOpp i j x q = 0 := by
  sorry

/-! ### The interval `I` (43) -/

/-- **(43)** The interval `I` of a pair of type `T`. -/
def intervalI (T : PairType) (i j : ℕ) : Finset ℕ :=
  match T with
  | .U0 => Icc i j
  | .U5 => Icc i j
  | .U1 => Icc (i + 1) (j - 1)
  | .T1 => Icc 2 j
  | .T2 => Icc 2 j
  | .T3 => Icc 2 (j - 1)

open Classical in
/-- **(43)** The interval `I` of an opposite pair. -/
noncomputable def oppIntervalI (i j : ℕ) : Finset ℕ :=
  if S.IsUniform i j then Icc (i + 1) (j - 1) else Icc 2 (j - 1)

/-- After (43): all elements of `I` participate, all steps between elements of `I` have sign
`σ`, and the only possible participating position outside `I` is `0`. -/
theorem intervalI_spec {i j : ℕ} (hij : i + 2 ≤ j) (hj : j ≤ S.m) {T : PairType}
    (hT : S.HasType i j T) :
    (∀ l ∈ intervalI T i j, l ∈ S.partSet i j) ∧
      (∀ l ∈ intervalI T i j, ∀ l' ∈ intervalI T i j, ∀ k, l ≤ k → k < l' →
        S.σ k = S.pairSign i j) ∧
      ∀ l ∈ S.partSet i j, l ∉ intervalI T i j → l = 0 := by
  sorry

/-- After (43), for opposite pairs (here no position outside `I` participates). -/
theorem oppIntervalI_spec {i j : ℕ} (h : S.OppPair i j) :
    (∀ l ∈ S.oppIntervalI i j, l ∈ S.oppPartSet i j) ∧
      (∀ l ∈ S.oppIntervalI i j, ∀ l' ∈ S.oppIntervalI i j, ∀ k, l ≤ k → k < l' →
        S.σ k = S.pairSign i j) ∧
      ∀ l ∈ S.oppPartSet i j, l ∈ S.oppIntervalI i j := by
  sorry

end DenseSetting

end FaithfulUnitDistance
