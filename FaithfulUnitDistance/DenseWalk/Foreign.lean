module

public import FaithfulUnitDistance.DenseWalk.Opposite

@[expose] public section

/-!
# Participating anchors outside `A_P` (Section 7.2: Proposition 7.4 and the count (44))
-/

namespace FaithfulUnitDistance

namespace DenseSetting

open SimpleGraph Finset Complex Filter Topology
open scoped InnerProductSpace ComplexConjugate

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
  {ι : Type*} [Fintype ι] (S : DenseSetting G ι)

/-- **(44)** The counting argument: let `I` be an interval of integers containing a union `N'` of
`n' ≥ 1` disjoint sets of three integers, each of span at least `16`, and suppose that `N'`
contains no two consecutive integers. With `r = |I ∖ N'|` one gets `15 - r ≤ n' ≤ (r + 1)/3`,
hence `r ≥ 11` (the case `r = 11` forces `n' = 4` and `|I| = 23`, as used for type (U5)). -/
theorem count_eleven {I : Finset ℕ} (hI : ∃ p p', I = Icc p p') {n' : ℕ} (hn' : 1 ≤ n')
    (O : Fin n' → Finset ℕ) (hOI : ∀ k, O k ⊆ I) (hcard : ∀ k, (O k).card = 3)
    (hdisj : ∀ k k', k ≠ k' → Disjoint (O k) (O k'))
    (hspan : ∀ k, ∃ l₁ ∈ O k, ∃ l₃ ∈ O k, l₁ + 16 ≤ l₃)
    (hnc : ∀ l ∈ Finset.univ.biUnion O, l + 1 ∉ Finset.univ.biUnion O) :
    15 ≤ n' + (I \ Finset.univ.biUnion O).card ∧
      3 * n' ≤ (I \ Finset.univ.biUnion O).card + 1 ∧
      I.card = 3 * n' + (I \ Finset.univ.biUnion O).card ∧
      11 ≤ (I \ Finset.univ.biUnion O).card := by
  sorry

/-- **Proposition 7.4**, for unit and coincident pairs. Let `i < j` be a degenerate pair, with
`i, j` own if it is coincident. If some participating position is not own, then for generic
parameters there is a flex `q` with `Φ_ij(q) ≠ 0` and `U_y = 0` for all `y ∈ A_P`. -/
theorem foreign {i j : ℕ} {α β : ℝ} (h : S.DegenPair i j α β)
    (hown : S.IsCoincident i j → S.IsOwn i ∧ S.IsOwn j)
    (hN : ∃ l ∈ S.partSet i j, ¬ S.IsOwn l) :
    Generic (fun x => ∃ q ∈ flexSpace G (S.p0 x), S.Phi i j α β x q ≠ 0 ∧
      ∀ y ∈ S.AP, q y = 0) := by
  sorry

/-- **Proposition 7.4**, for degenerate opposite pairs. -/
theorem foreign_opp {i j : ℕ} {α β : ℝ} (h : S.DegenOpp i j α β)
    (hN : ∃ l ∈ S.oppPartSet i j, ¬ S.IsOwn l) :
    Generic (fun x => ∃ q ∈ flexSpace G (S.p0 x), S.PhiOpp i j x q ≠ 0 ∧
      ∀ y ∈ S.AP, q y = 0) := by
  sorry

end DenseSetting

end FaithfulUnitDistance
