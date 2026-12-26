module

public import FaithfulUnitDistance.DenseWalk.SecondOrder

@[expose] public section

/-!
# Moving one anchor (Section 6.4: Lemmas 6.8 and 6.9)

For a degenerate pair `i < j` and an anchor `y ∉ A_P`, `O = occIn (partSet i j) y` is the set of
participating positions occupied by `y`; `c = -τσ` is their common weight.
-/

namespace FaithfulUnitDistance

namespace DenseSetting

open SimpleGraph Finset Complex Filter Topology
open scoped InnerProductSpace ComplexConjugate

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
  {ι : Type*} [Fintype ι] (S : DenseSetting G ι)

/-- **Lemma 6.8**, first assertion: the participating positions occupied by `y` all have the
weight `c = -τσ`, and they form an antipodal pair or a triple. -/
theorem oneAnchor_shape {i j : ℕ} {α β : ℝ} (h : S.DegenPair i j α β) {y : V} (hy : y ∉ S.AP)
    (hocc : (S.occIn (S.partSet i j) y).Nonempty)
    (hc : S.IsCoincident i j → ¬ S.Occupies y i ∧ ¬ S.Occupies y j) :
    (∀ l ∈ S.occIn (S.partSet i j) y, S.c i j l = -(S.τ i j * S.pairSign i j)) ∧
      (S.FormsAntipodal (S.occIn (S.partSet i j) y) ∨
        S.FormsTriple (S.occIn (S.partSet i j) y) (S.pairSign i j) ∨
        S.FormsTriple (S.occIn (S.partSet i j) y) (-S.pairSign i j)) := by
  sorry

/-- **Lemma 6.8 (i)**: an antipodal pair; `l` is either of its two positions. -/
theorem oneAnchor_antipodal {i j : ℕ} {α β : ℝ} (h : S.DegenPair i j α β) {y : V}
    (hy : y ∉ S.AP) (hc : S.IsCoincident i j → ¬ S.Occupies y i ∧ ¬ S.Occupies y j)
    (hA : S.FormsAntipodal (S.occIn (S.partSet i j) y)) (x : ι → ℝ) {v : ℂ} {q : V → ℂ}
    (hq : S.IsMotion x y v q) {l : ℕ} (hl : l ∈ S.occIn (S.partSet i j) y) :
    S.Phi i j α β x q = 2 / 3 * (-(S.τ i j * S.pairSign i j)) *
      (⟪S.u x l, v⟫_ℝ ^ 2 - 3 * ⟪Complex.I * S.u x l, v⟫_ℝ ^ 2) := by
  sorry

/-- **Lemma 6.8 (ii)**: a reverse triple. -/
theorem oneAnchor_reverse {i j : ℕ} {α β : ℝ} (h : S.DegenPair i j α β) {y : V}
    (hy : y ∉ S.AP) (hc : S.IsCoincident i j → ¬ S.Occupies y i ∧ ¬ S.Occupies y j)
    (hT : S.FormsTriple (S.occIn (S.partSet i j) y) (-S.pairSign i j)) (x : ι → ℝ) {v : ℂ}
    {q : V → ℂ} (hq : S.IsMotion x y v q) :
    S.Phi i j α β x q = -2 * (-(S.τ i j * S.pairSign i j)) * ‖v‖ ^ 2 := by
  sorry

/-- **Lemma 6.8 (iii)**: a forward triple. -/
theorem oneAnchor_forward {i j : ℕ} {α β : ℝ} (h : S.DegenPair i j α β) {y : V}
    (hy : y ∉ S.AP) (hc : S.IsCoincident i j → ¬ S.Occupies y i ∧ ¬ S.Occupies y j)
    (hT : S.FormsTriple (S.occIn (S.partSet i j) y) (S.pairSign i j)) (x : ι → ℝ) {v : ℂ}
    {q : V → ℂ} (hq : S.IsMotion x y v q) : S.Phi i j α β x q = 0 := by
  sorry

/-- **Lemma 6.8**, last assertion: for generic parameters `Φ_ij` is not identically zero on the
flexes if `y` forms an antipodal pair or a reverse triple. -/
theorem oneAnchor_nonzero {i j : ℕ} {α β : ℝ} (h : S.DegenPair i j α β) {y : V}
    (hy : y ∉ S.AP) (hc : S.IsCoincident i j → ¬ S.Occupies y i ∧ ¬ S.Occupies y j)
    (hAR : S.FormsAntipodal (S.occIn (S.partSet i j) y) ∨
      S.FormsTriple (S.occIn (S.partSet i j) y) (-S.pairSign i j)) :
    Generic (fun x => ∃ q, S.IsMotion x y (q y) q ∧ S.Phi i j α β x q ≠ 0) := by
  sorry

/-- **Lemma 6.9**, first assertion: a uniform coincident pair with `a_i = a_j = y ∉ A_P` and
`W_y ≠ 0` is separated to first order: for generic parameters some flex has
`q_{s_i} ≠ q_{s_j}`. -/
theorem sameAnchor_ne {i j : ℕ} (hij : i + 2 ≤ j) (hj : j ≤ S.m) (hU0 : S.HasType i j .U0)
    {y : V} (hy : y ∉ S.AP) (hi : S.anc i = y) (hj' : S.anc j = y) (hW : S.pairLoad i j y ≠ 0) :
    Generic (fun x => ∃ q ∈ flexSpace G (S.p0 x), q (S.s i) ≠ q (S.s j)) := by
  sorry

/-- **Lemma 6.9**, second assertion: if `W_y = 0`, then `y` occupies a third position `l`,
`i < l < j`, with `u_l = -u_i`, and `y` is free. -/
theorem sameAnchor_third {i j : ℕ} (hij : i + 2 ≤ j) (hj : j ≤ S.m) (hU0 : S.HasType i j .U0)
    {y : V} (hy : y ∉ S.AP) (hi : S.anc i = y) (hj' : S.anc j = y) (hW : S.pairLoad i j y = 0) :
    (∃ l, i < l ∧ l < j ∧ S.anc l = y ∧ S.u0 l = -S.u0 i) ∧ S.IsFree y := by
  sorry

/-- **Lemma 6.9**, the second-order form: if `W_y = 0` and the pair is degenerate, then
`Φ_ij(q) = -⅔σ((u_i · v)² - 3(J u_i · v)²)` for every motion `q` of `y` with velocity `v`. -/
theorem sameAnchor_Phi {i j : ℕ} {α β : ℝ} (h : S.DegenPair i j α β) (hU0 : S.HasType i j .U0)
    {y : V} (hy : y ∉ S.AP) (hi : S.anc i = y) (hj' : S.anc j = y) (hW : S.pairLoad i j y = 0)
    (x : ι → ℝ) {v : ℂ} {q : V → ℂ} (hq : S.IsMotion x y v q) :
    S.Phi i j α β x q = -(2 / 3) * S.pairSign i j *
      (⟪S.u x i, v⟫_ℝ ^ 2 - 3 * ⟪Complex.I * S.u x i, v⟫_ℝ ^ 2) := by
  sorry

/-- **Lemma 6.9**, last assertion: in that case `Φ_ij` is not identically zero on the flexes, for
generic parameters. -/
theorem sameAnchor_nonzero {i j : ℕ} {α β : ℝ} (h : S.DegenPair i j α β)
    (hU0 : S.HasType i j .U0) {y : V} (hy : y ∉ S.AP) (hi : S.anc i = y) (hj' : S.anc j = y)
    (hW : S.pairLoad i j y = 0) :
    Generic (fun x => ∃ q ∈ flexSpace G (S.p0 x), S.Phi i j α β x q ≠ 0) := by
  sorry

end DenseSetting

end FaithfulUnitDistance
