module

public import FaithfulUnitDistance.Collapsed.Regular
public import FaithfulUnitDistance.Anchors.PacketStructure
public import FaithfulUnitDistance.Collapsed.SepPacket

@[expose] public section

/-!
# The velocities of two anchors (Theorem 3.10 of the paper)

The proofs are in the files `Collapsed/Sep*.lean` (namespace `FaithfulUnitDistance.Sep`):
the first assertion is `Sep.separation_a` (`SepPacket`), the second `Sep.separation_b`
(`SepWrap`, with the case analysis in `SepCore1`–`SepCore5`). They follow the paper's route; the
deviations are documented in those files:

* the paper's "the solutions form a space of dimension two" in (a) is replaced by its dual, the
  surjectivity of the six rows onto the loads on `Q` (an injective linear map between spaces of
  real dimension six);
* "almost every `n`" in (b) becomes `n = exp(iψ)` with an extra generic phase `ψ`;
* the cycles of the paper are excluded through a forest bound derived once from Lemma 3.6
  (`Sep.CircuitFree.forest_bound`) and counting inequalities.
-/

namespace FaithfulUnitDistance

open scoped InnerProductSpace

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
  {A : Finset V}

/-- **Theorem 3.10**, first assertion. -/
theorem separation_of_packet (hG : IsCubicGirthFive G) (hA : IsMinimumSet G A) (W : HexWalk G A)
    (hW : W.Nonparallel) {T' : Finset V} (hT' : T' ⊆ Tset G A) {Q : Finset V}
    (hQ : IsPacket G A Q) (hQT : ContainsPacket G T' Q) {x y : V} (hx : x ∈ Q) (hy : y ∈ Q) :
    Generic (fun φ : Phase G A => ∀ U ∈ Kspace G A (W.dir φ) T', U x = U y) :=
  Sep.separation_a hG hA W hW hT' hQ hQT hx hy

/-- **Theorem 3.10**, second assertion. -/
theorem separation (hG : IsCubicGirthFive G) (hA : IsMinimumSet G A) (W : HexWalk G A)
    (hW : W.Nonparallel) {T' : Finset V} (hT' : T' ⊆ Tset G A) {x y : V} (hx : x ∈ A)
    (hy : y ∈ A) (hxy : x ≠ y)
    (h : ¬ ∃ Q, IsPacket G A Q ∧ ContainsPacket G T' Q ∧ x ∈ Q ∧ y ∈ Q) :
    Generic (fun φ : Phase G A => ∃ U ∈ Kspace G A (W.dir φ) T', U x ≠ U y) :=
  Sep.separation_b hG hA W hW hT' hx hy hxy h

end FaithfulUnitDistance
