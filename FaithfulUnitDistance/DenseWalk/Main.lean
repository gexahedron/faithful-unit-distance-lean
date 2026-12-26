module

public import FaithfulUnitDistance.DenseWalk.Analytic

@[expose] public section

/-!
# Path components: all pairs (Theorem 7.1)
-/

namespace FaithfulUnitDistance

namespace DenseSetting

open SimpleGraph Finset Complex Filter Topology
open scoped InnerProductSpace ComplexConjugate

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
  {ι : Type*} [Fintype ι] (S : DenseSetting G ι)

/-- **Theorem 7.1**, coincident pairs of sites of `P`. -/
theorem separated_coincident {i j : ℕ} (hij : i + 2 ≤ j) (hj : j ≤ S.m)
    (hc : S.IsCoincident i j) :
    Generic (fun x => Separated G (S.p0 x) (S.s i) (S.s j)) := by
  sorry

/-- **Theorem 7.1**, unit pairs of sites of `P`. -/
theorem separated_unit {i j : ℕ} (hij : i + 2 ≤ j) (hj : j ≤ S.m) (hu : S.IsUnitPair i j) :
    Generic (fun x => Separated G (S.p0 x) (S.s i) (S.s j)) := by
  sorry

/-- **Theorem 7.1**, a site of `P` against an anchor of `A°` not adjacent to it. -/
theorem separated_site_anchor {l : ℕ} (hl : l ≤ S.m) {y : V} (hy : y ∈ S.Ao)
    (hny : ¬ G.Adj (S.s l) y) :
    Generic (fun x => Separated G (S.p0 x) (S.s l) y) := by
  sorry

/-- **Theorem 7.1.** For generic parameters every non-adjacent pair that consists of two sites of
`P`, or of a site of `P` and an anchor in `A°`, is separated at `p₀`. -/
theorem main :
    Generic (fun x => ∀ v w : V, v ≠ w → ¬ G.Adj v w →
      ((S.IsSite v ∧ S.IsSite w) ∨ (S.IsSite v ∧ w ∈ S.Ao)) →
        Separated G (S.p0 x) v w) := by
  sorry

end DenseSetting

end FaithfulUnitDistance
