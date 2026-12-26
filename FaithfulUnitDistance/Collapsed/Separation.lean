module

public import FaithfulUnitDistance.Collapsed.Regular
public import FaithfulUnitDistance.Anchors.PacketStructure

@[expose] public section

/-!
# The velocities of two anchors (Theorem 3.11 of the paper)
-/

namespace FaithfulUnitDistance

open scoped InnerProductSpace

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
  {A : Finset V}

/-- **Theorem 3.11**, first assertion. -/
theorem separation_of_packet (hG : IsCubicGirthFive G) (hA : IsMinimumSet G A) (W : HexWalk G A)
    (hW : W.Nonparallel) {T' : Finset V} (hT' : T' ⊆ Tset G A) {Q : Finset V}
    (hQ : IsPacket G A Q) (hQT : ContainsPacket G T' Q) {x y : V} (hx : x ∈ Q) (hy : y ∈ Q) :
    Generic (fun φ : Phase G A => ∀ U ∈ Kspace G A (W.dir φ) T', U x = U y) := by
  sorry

/-- **Theorem 3.11**, second assertion. -/
theorem separation (hG : IsCubicGirthFive G) (hA : IsMinimumSet G A) (W : HexWalk G A)
    (hW : W.Nonparallel) {T' : Finset V} (hT' : T' ⊆ Tset G A) {x y : V} (hx : x ∈ A)
    (hy : y ∈ A) (hxy : x ≠ y)
    (h : ¬ ∃ Q, IsPacket G A Q ∧ ContainsPacket G T' Q ∧ x ∈ Q ∧ y ∈ Q) :
    Generic (fun φ : Phase G A => ∃ U ∈ Kspace G A (W.dir φ) T', U x ≠ U y) := by
  sorry

end FaithfulUnitDistance
