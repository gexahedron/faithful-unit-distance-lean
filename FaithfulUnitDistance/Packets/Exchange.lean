module

public import FaithfulUnitDistance.Packets.Defs
public import FaithfulUnitDistance.Graphs.Named

@[expose] public section

/-!
# Removing the terminal packets (Lemma 4.1 and Theorem 4.2 of the paper)
-/

namespace FaithfulUnitDistance

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]

/-- **Theorem 4.2.** A connected cubic graph of girth at least five that is neither the Petersen
graph nor the Heawood graph has a minimum set without terminal packets. -/
theorem exists_minimumSet_noTerminalPacket (hG : IsCubicGirthFive G) (hP : ¬ IsPetersen G)
    (hH : ¬ IsHeawood G) : ∃ A, IsMinimumSet G A ∧ ∀ Q, ¬ IsTerminalPacket G A Q := by
  sorry

end FaithfulUnitDistance
