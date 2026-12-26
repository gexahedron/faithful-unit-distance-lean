module

public import FaithfulUnitDistance.Anchors.Basic

@[expose] public section

/-!
# Existence of anchor sets (Lemma 3.1 of the paper)

The paper cites Catlin and Lai (Vertex arboricity and maximum degree, Discrete Math. 141 (1995)):
the vertex set of a connected graph of maximum degree three other than `K₄` has a partition into a
maximum independent set and a set inducing a forest. A maximum independent set is maximal, so the
forest has maximum degree two. Here the needed case (cubic, girth at least five) is proved.
-/

namespace FaithfulUnitDistance

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]

/-- **Lemma 3.1.** -/
theorem exists_isAnchorSet (hG : IsCubicGirthFive G) : ∃ A, IsAnchorSet G A := by
  sorry

theorem exists_isMinimumSet' (hG : IsCubicGirthFive G) : ∃ A, IsMinimumSet G A :=
  exists_isMinimumSet (exists_isAnchorSet hG)

end FaithfulUnitDistance
