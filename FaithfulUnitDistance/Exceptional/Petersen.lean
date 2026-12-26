module

public import FaithfulUnitDistance.Basic.Chart
public import FaithfulUnitDistance.Graphs.Named

@[expose] public section

/-!
# The Petersen graph (Proposition 9.1 of the paper)
-/

namespace FaithfulUnitDistance

/-- **Proposition 9.1** (existence form). -/
theorem petersen_faithful_regular :
    ∃ p : PetersenVertex → ℂ, p ∈ unitSet petersenGraph ∧ IsFaithfulC petersenGraph p ∧
      IsRegular petersenGraph p := by
  sorry

end FaithfulUnitDistance
