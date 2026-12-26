module

public import FaithfulUnitDistance.General.Main
public import FaithfulUnitDistance.Exceptional.Petersen
public import FaithfulUnitDistance.Exceptional.Heawood
public import FaithfulUnitDistance.Basic.Plane

@[expose] public section

/-!
# Connected cubic graphs of girth at least five
-/

namespace FaithfulUnitDistance

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]

/-- Every connected cubic graph of girth at least five has a faithful unit-distance placement that
is regular. -/
theorem cubic_faithful_regular (hG : IsCubicGirthFive G) :
    ∃ p : V → ℂ, p ∈ unitSet G ∧ IsFaithfulC G p ∧ IsRegular G p := by
  sorry

end FaithfulUnitDistance
