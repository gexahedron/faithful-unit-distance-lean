module

public import FaithfulUnitDistance.DenseWalk.Six

@[expose] public section

/-!
# Moving the own anchors (Section 7.3: Proposition 7.6, (46)–(48))
-/

namespace FaithfulUnitDistance

namespace DenseSetting

open SimpleGraph Finset Complex Filter Topology
open scoped InnerProductSpace ComplexConjugate

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
  {ι : Type*} [Fintype ι] (S : DenseSetting G ι)

/-- The velocities of saturated anchors (lines 3071–3074): a velocity vector supported on
saturated anchors of `A_P` belongs to `K` as soon as the rows `ρ₀`, `ρₘ` vanish on it, because
all neighbours of a saturated anchor are in `P`. (From `extend_load`.) -/
theorem mem_K_of_saturated {x : ι → ℝ} (hx : S.LoadExtAt x) {ξ : V → ℂ}
    (hξ : ∀ v, ξ v ≠ 0 → v ∈ S.AP ∧ S.IsSaturated v)
    (h0 : ⟪S.u x 0, ξ S.a - ξ S.a'⟫_ℝ = 0) (hm : ⟪S.u x S.m, ξ S.b - ξ S.b'⟫_ℝ = 0) :
    ξ ∈ S.K x := by
  sorry

/-- **Proposition 7.6.** In the situation of Lemma 7.5 the form `Φ_ij` is not identically zero on
the flexes, for all parameters at which (C1) and (C5) hold (in the paper: for which `p₀` is
regular). -/
theorem own {i j : ℕ} {α β : ℝ} (h : S.DegenPair i j α β)
    (hown : ∀ l ∈ S.partSet i j, S.IsOwn l)
    (hij : S.IsCoincident i j → S.IsOwn i ∧ S.IsOwn j) {x : ι → ℝ} (hx : S.ExtendsAt x)
    (hx' : S.LoadExtAt x) :
    ∃ q ∈ flexSpace G (S.p0 x), S.Phi i j α β x q ≠ 0 := by
  sorry

end DenseSetting

end FaithfulUnitDistance
