module

public import FaithfulUnitDistance.DenseWalk.Own

@[expose] public section

/-!
# Opposite pairs, and sites against anchors (Section 7.4: Lemma 7.7, (49))
-/

namespace FaithfulUnitDistance

namespace DenseSetting

open SimpleGraph Finset Complex Filter Topology
open scoped InnerProductSpace ComplexConjugate

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
  {ι : Type*} [Fintype ι] (S : DenseSetting G ι)

/-- **(49)** In the proof of Lemma 7.7: if all participating positions of a degenerate opposite
pair are own, an anchor `w` of `t` that is not adjacent to the other terminal of `P` occupies a
participating position `k`, `i < k < j`. -/
theorem opp_needs {i j : ℕ} {α β : ℝ} (h : S.DegenOpp i j α β)
    (hown : ∀ k ∈ S.oppPartSet i j, S.IsOwn k) {w : V}
    (hw : w = S.oppX i ∨ w = S.oppX' i)
    (hw' : ¬ S.Occupies w (if i = 0 then S.m else 0)) :
    ∃ k ∈ S.oppPartSet i j, S.Occupies w k := by
  sorry

/-- **Lemma 7.7.** Let `s_l` be an inner site and `t ∈ {s₀, sₘ}` a terminal with anchors `x, x'`
such that `u_l = -u_t` and `s_l` is adjacent to `x` or `x'` (that is, `(i, j)` is an opposite pair
with `s_l` adjacent to an anchor of `t`). For generic parameters the function
`p ↦ J u_t · (p(s_l) + p(t) - p(x) - p(x'))` is not constant on any neighbourhood of `p₀` in `M`
(its value at `p₀` is `0`). -/
theorem opposite {i j : ℕ} (h : S.OppPair i j)
    (hadj : G.Adj (S.s (oppInner i j)) (S.oppX i) ∨ G.Adj (S.s (oppInner i j)) (S.oppX' i)) :
    Generic (fun x => ¬ ∀ᶠ p in 𝓝[unitSet G] (S.p0 x),
      ⟪Complex.I * S.u x (S.oppTerm i j),
        p (S.s i) + p (S.s j) - p (S.oppX i) - p (S.oppX' i)⟫_ℝ = 0) := by
  sorry

end DenseSetting

end FaithfulUnitDistance
