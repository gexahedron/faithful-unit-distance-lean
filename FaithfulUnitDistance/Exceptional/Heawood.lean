module

public import FaithfulUnitDistance.Basic.Chart
public import FaithfulUnitDistance.Graphs.Named

@[expose] public section

/-!
# The Heawood graph (Proposition 9.2 of the paper)
-/

namespace FaithfulUnitDistance

/-- **Proposition 9.2** (existence form). -/
theorem heawood_faithful_regular :
    ∃ p : Fin 14 → ℂ, p ∈ unitSet heawoodGraph ∧ IsFaithfulC heawoodGraph p ∧
      IsRegular heawoodGraph p := by
  sorry

end FaithfulUnitDistance
