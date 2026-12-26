module

public import FaithfulUnitDistance.Anchors.PacketStructure

@[expose] public section

/-!
# Terminal and isolate packets (Section 4 of the paper)
-/

namespace FaithfulUnitDistance

variable {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
  (A : Finset V)

/-- A packet whose sites are terminals. -/
def IsTerminalPacket (Q : Finset V) : Prop :=
  IsPacket G A Q ∧ ∀ a ∈ Q, ∀ b ∈ Q, a ≠ b → ∀ t, G.Adj a t → G.Adj b t → IsTerminal G A t

/-- A packet whose sites are isolates. -/
def IsIsolatePacket (Q : Finset V) : Prop :=
  IsPacket G A Q ∧ ∀ a ∈ Q, ∀ b ∈ Q, a ≠ b → ∀ t, G.Adj a t → G.Adj b t → IsIsolate G A t

end FaithfulUnitDistance
