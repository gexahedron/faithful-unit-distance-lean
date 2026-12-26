module

public import FaithfulUnitDistance.Anchors.Exchange

@[expose] public section

/-!
# The structure of a packet (Lemma 3.10 of the paper)
-/

namespace FaithfulUnitDistance

open SimpleGraph Finset

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
  {A : Finset V}

/-- The sites of a packet are in `T`, and the anchors of a packet are rigid. -/
theorem IsPacket.inT_site (hG : IsCubicGirthFive G) (hA : IsMinimumSet G A) {Q : Finset V}
    (hQ : IsPacket G A Q) {a b t : V} (ha : a ∈ Q) (hb : b ∈ Q) (hab : a ≠ b) (hat : G.Adj a t)
    (hbt : G.Adj b t) : InT G A t := by
  sorry

theorem IsPacket.isRigid (hG : IsCubicGirthFive G) (hA : IsMinimumSet G A) {Q : Finset V}
    (hQ : IsPacket G A Q) {a : V} (ha : a ∈ Q) : IsRigid G A a := by
  sorry

/-- **Lemma 3.10.** Either the six sites of a packet are isolates, or they are terminals and
`t_ab`, `t_cd` are mates whenever `Q = {a, b, c, d}`. -/
theorem IsPacket.structure (hG : IsCubicGirthFive G) (hA : IsMinimumSet G A) {Q : Finset V}
    (hQ : IsPacket G A Q) :
    (∀ a ∈ Q, ∀ b ∈ Q, a ≠ b → ∀ t, G.Adj a t → G.Adj b t → IsIsolate G A t) ∨
    ((∀ a ∈ Q, ∀ b ∈ Q, a ≠ b → ∀ t, G.Adj a t → G.Adj b t → IsTerminal G A t) ∧
      ∀ a ∈ Q, ∀ b ∈ Q, ∀ c ∈ Q, ∀ d ∈ Q, a ≠ b → a ≠ c → a ≠ d → b ≠ c → b ≠ d → c ≠ d →
        ∀ t t', G.Adj a t → G.Adj b t → G.Adj c t' → G.Adj d t' → AreMates G A t t') := by
  sorry

end FaithfulUnitDistance
