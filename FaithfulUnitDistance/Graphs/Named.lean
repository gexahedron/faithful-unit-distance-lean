module

public import Mathlib.Combinatorics.SimpleGraph.Maps
public import Mathlib.Combinatorics.SimpleGraph.Finite
public import FaithfulUnitDistance.Graphs.HeawoodUnitDistance

@[expose] public section

/-!
# The Petersen graph and the Heawood graph

The Petersen graph is the Kneser graph on the `2`-subsets of a `5`-set, adjacency being
disjointness (this is the identification used in the proof of Theorem 4.2 of the paper). The
Heawood graph is Mathlib's `SimpleGraph.heawoodGraph` on `Fin 14`
(`Counterexamples.HeawoodUnitDistance`, by Jeremy Tan), the incidence graph of the Fano plane.
-/

namespace FaithfulUnitDistance

/-- The vertices of the Petersen graph: the `2`-subsets of `Fin 5`. -/
abbrev PetersenVertex := {s : Finset (Fin 5) // s.card = 2}

/-- The Petersen graph. -/
def petersenGraph : SimpleGraph PetersenVertex where
  Adj s t := Disjoint s.1 t.1
  symm := ⟨fun _ _ h => h.symm⟩
  loopless := ⟨fun s h => by
    have h2 := s.2
    rw [disjoint_self.mp h] at h2
    simp at h2⟩

instance : DecidableRel petersenGraph.Adj :=
  inferInstanceAs (DecidableRel fun s t : PetersenVertex => Disjoint s.1 t.1)

/-- The Heawood graph (Mathlib's labelling by a Hamiltonian cycle and chords). -/
abbrev heawoodGraph : SimpleGraph (Fin 14) := SimpleGraph.heawoodGraph

/-- `G` is isomorphic to the Petersen graph. -/
def IsPetersen {V : Type*} (G : SimpleGraph V) : Prop := Nonempty (G ≃g petersenGraph)

/-- `G` is isomorphic to the Heawood graph. -/
def IsHeawood {V : Type*} (G : SimpleGraph V) : Prop := Nonempty (G ≃g heawoodGraph)

end FaithfulUnitDistance
