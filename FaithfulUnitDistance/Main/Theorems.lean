module

public import FaithfulUnitDistance.Main.Cubic

@[expose] public section

/-!
# The theorems of Section 1 of the paper

Lemma 2.1 (reduction to connected cubic graphs) and the proofs of the statements in
`FaithfulUnitDistance.Statement`.
-/

namespace FaithfulUnitDistance

/-- **Theorem 1.1.** -/
theorem mainTheorem : MainTheorem := by
  sorry

/-- **Theorem 1.2.** -/
theorem regularDrawingTheorem : RegularDrawingTheorem := by
  sorry

/-- **Corollary 1.3.** -/
theorem edgeLengthsCorollary : EdgeLengthsCorollary := by
  sorry

/-- Cubic graphs of girth at least five. -/
theorem cubicCorollary : CubicCorollary := by
  sorry

/-- **Corollary 1.5.** -/
theorem properSnarkCorollary : ProperSnarkCorollary := by
  sorry

end FaithfulUnitDistance
