module

public import FaithfulUnitDistance.Statement
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected

@[expose] public section

/-!
# Anchors and sites (Section 3.1 of the paper)

Throughout, `G` is a finite simple graph. The hypotheses "connected, cubic, girth at least five"
are bundled in `IsCubicGirthFive`.

* `IsAnchorSet G A`: `A` is independent and `G - A` is a linear forest.
* `IsMinimumSet G A`: an anchor set of minimum cardinality.
* `forestGraph G A`: the graph `G - A`, kept on the vertex type `V` (anchors become isolated
  vertices of it).
* Sites are the vertices outside `A`. An isolate is a site without site neighbours, a terminal a
  site with exactly one, an inner site one with two. `InT` is "terminal or isolate".
* `N G A t` is the set of anchor neighbours of `t`.
* `IsRigid`, `IsSource`, `IsRelay`, `IsOutgoing`, `IsEntry` as in the paper.
* `IsPacket G A Q`: a set of four anchors, every two with a common neighbour, the six common
  neighbours distinct (Definition 3.8).
-/

namespace FaithfulUnitDistance

open SimpleGraph Finset

variable {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

/-- Connected, simple, cubic, girth at least five. -/
structure IsCubicGirthFive : Prop where
  connected : G.Connected
  cubic : ∀ v, G.degree v = 3
  noShortCycles : NoShortCycles G

variable (A : Finset V)

/-- The graph `G - A` on the vertex type `V`: only edges between sites are kept. -/
def forestGraph : SimpleGraph V where
  Adj u v := G.Adj u v ∧ u ∉ A ∧ v ∉ A
  symm := ⟨fun _ _ h => ⟨h.1.symm, h.2.2, h.2.1⟩⟩
  loopless := ⟨fun _ h => G.loopless.irrefl _ h.1⟩

instance : DecidableRel (forestGraph G A).Adj :=
  inferInstanceAs (DecidableRel fun u v => G.Adj u v ∧ u ∉ A ∧ v ∉ A)

/-- `A` is independent and `G - A` is a linear forest. -/
def IsAnchorSet : Prop :=
  (∀ a ∈ A, ∀ b ∈ A, ¬ G.Adj a b) ∧ (forestGraph G A).IsAcyclic ∧
    ∀ v, (forestGraph G A).degree v ≤ 2

/-- A minimum set: an anchor set of minimum cardinality. -/
def IsMinimumSet : Prop :=
  IsAnchorSet G A ∧ ∀ B : Finset V, IsAnchorSet G B → A.card ≤ B.card

/-- The anchor neighbours of a vertex. -/
def N (t : V) : Finset V := (G.neighborFinset t).filter (· ∈ A)

/-- An isolate: a site all of whose neighbours are anchors. -/
def IsIsolate (s : V) : Prop := s ∉ A ∧ (forestGraph G A).degree s = 0

/-- A terminal: a site with exactly one site neighbour. -/
def IsTerminal (s : V) : Prop := s ∉ A ∧ (forestGraph G A).degree s = 1

/-- An inner site: a site with two site neighbours. -/
def IsInner (s : V) : Prop := s ∉ A ∧ (forestGraph G A).degree s = 2

/-- The set `T` of terminals and isolates. -/
def InT (s : V) : Prop := s ∉ A ∧ (forestGraph G A).degree s ≤ 1

instance (s : V) : Decidable (InT G A s) := inferInstanceAs (Decidable (_ ∧ _))
instance (s : V) : Decidable (IsIsolate G A s) := inferInstanceAs (Decidable (_ ∧ _))
instance (s : V) : Decidable (IsTerminal G A s) := inferInstanceAs (Decidable (_ ∧ _))
instance (s : V) : Decidable (IsInner G A s) := inferInstanceAs (Decidable (_ ∧ _))

/-- The finite set `T`. -/
def Tset : Finset V := univ.filter (InT G A)

/-- The component of `G - A` containing `v`. -/
def comp (v : V) : (forestGraph G A).ConnectedComponent := (forestGraph G A).connectedComponentMk v

/-- Two distinct terminals of one path component are mates. -/
def AreMates (t t' : V) : Prop :=
  IsTerminal G A t ∧ IsTerminal G A t' ∧ t ≠ t' ∧ comp G A t = comp G A t'

/-- An anchor is rigid if all its neighbours are in `T`. -/
def IsRigid (a : V) : Prop := a ∈ A ∧ ∀ w, G.Adj a w → InT G A w

/-- A source: a rigid anchor exactly one of whose neighbours is an isolate. -/
def IsSource (a : V) : Prop :=
  IsRigid G A a ∧ ((G.neighborFinset a).filter (IsIsolate G A)).card = 1

/-- A relay: a rigid anchor whose neighbours are three terminals, two of which are mates. -/
def IsRelay (a : V) : Prop :=
  IsRigid G A a ∧ (∀ w, G.Adj a w → IsTerminal G A w) ∧
    ∃ t t', G.Adj a t ∧ G.Adj a t' ∧ AreMates G A t t'

/-- A terminal `t` is outgoing at a source or relay `x`: at a source, `t` is one of the two
terminals adjacent to it; at a relay, `t` is one of the two mates adjacent to it. -/
def IsOutgoing (x t : V) : Prop :=
  G.Adj x t ∧ IsTerminal G A t ∧
    (IsSource G A x ∨ (IsRelay G A x ∧ ∃ t', G.Adj x t' ∧ AreMates G A t t'))

/-- The entry of a relay: its terminal neighbour that is not outgoing. -/
def IsEntry (x t : V) : Prop :=
  IsRelay G A x ∧ G.Adj x t ∧ ¬ ∃ t', G.Adj x t' ∧ AreMates G A t t'

/-- A packet: four anchors, every two of which have a common neighbour, the six common
neighbours being distinct. `site` gives the common neighbours. -/
structure IsPacket (Q : Finset V) : Prop where
  subset : Q ⊆ A
  card : Q.card = 4
  site : ∀ a ∈ Q, ∀ b ∈ Q, a ≠ b → ∃ t, G.Adj a t ∧ G.Adj b t
  distinct : ∀ a ∈ Q, ∀ b ∈ Q, ∀ c ∈ Q, ∀ d ∈ Q, ∀ t, a ≠ b → c ≠ d → G.Adj a t → G.Adj b t →
    G.Adj c t → G.Adj d t → ({a, b} : Finset V) = {c, d}

/-- `T' ⊆ T` contains a packet if it contains its six sites. -/
def ContainsPacket (T' : Finset V) (Q : Finset V) : Prop :=
  ∀ a ∈ Q, ∀ b ∈ Q, a ≠ b → ∀ t, G.Adj a t → G.Adj b t → t ∈ T'

/-- `T'` is closed under mates. -/
def ClosedUnderMates (T' : Finset V) : Prop :=
  ∀ t ∈ T', ∀ t', AreMates G A t t' → t' ∈ T'

end FaithfulUnitDistance
