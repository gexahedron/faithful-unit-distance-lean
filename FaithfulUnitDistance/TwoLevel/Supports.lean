module

public import FaithfulUnitDistance.DenseWalk.Instance
public import FaithfulUnitDistance.Anchors.Defs

@[expose] public section

/-!
# The two-level configuration supports Sections 6–7

For a minimum set without terminal packets and compatible walks, the two-level configuration of
Definition 5.1 gives, on every path component carrying the dense walk or its reflection, a
`DenseSetting` (Theorem 5.8 in the form used by Sections 6–7).
-/

namespace FaithfulUnitDistance

open SimpleGraph Finset Complex
open scoped InnerProductSpace ComplexConjugate

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]

/-- **The instance (target of the Section 5 lane).** For a minimum set without terminal packets
and compatible walks, the two-level configuration supports Sections 6–7 on every path component
that carries the dense walk or its reflection. -/
theorem twoLevel_supportsDense (hG : IsCubicGirthFive G) {A : Finset V} (hA : IsMinimumSet G A)
    (hnt : ∀ Q, ¬ IsTerminalPacket G A Q) (W : HexWalk G A) (hW : W.Compatible) :
    ∃ D : TwoLevelData G A, D.IsTwoLevel W ∧ D.SupportsDense W := by
  sorry

end FaithfulUnitDistance
