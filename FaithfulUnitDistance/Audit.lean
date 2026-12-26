module

public import Mathlib.Combinatorics.SimpleGraph.Girth
public import Mathlib.Combinatorics.SimpleGraph.UnitDistance.Basic
public import FaithfulUnitDistance.Main.Theorems

/-!
# Theorem 1.1 in Mathlib's own terms

The statement below uses only definitions from Mathlib: `SimpleGraph.maxDegree`,
`SimpleGraph.egirth` (the extended girth, `⊤` for a forest) and `SimpleGraph.UnitDistEmbedding`
(an injective placement in which adjacent vertices are at distance one). A reader can check it
without reading `FaithfulUnitDistance.Statement`. It is derived from `mainTheorem`.
-/

@[expose] public section

namespace FaithfulUnitDistance.Audit

open SimpleGraph

/-- **Theorem 1.1**, stated with Mathlib's definitions: a finite simple graph of maximum degree at
most three and girth at least five has a unit-distance embedding into the Euclidean plane in
which two vertices at distance one are adjacent. -/
theorem faithful_unitDistEmbedding {V : Type} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (hdeg : G.maxDegree ≤ 3) (hgirth : 5 ≤ G.egirth) :
    ∃ U : G.UnitDistEmbedding (EuclideanSpace ℝ (Fin 2)),
      ∀ u v, dist (U.p u) (U.p v) = 1 → G.Adj u v := by
  have hcyc : NoShortCycles G := by
    intro v c hc
    have h5 : ((5 : ℕ) : ℕ∞) ≤ c.length := hgirth.trans hc.egirth_le_length
    have : 5 ≤ c.length := by exact_mod_cast h5
    omega
  obtain ⟨p, ⟨hinj, hunit⟩, hfaith⟩ :=
    mainTheorem V G (fun v => (G.degree_le_maxDegree v).trans hdeg) hcyc
  exact ⟨⟨⟨p, hinj⟩, fun h => hunit _ _ h⟩, hfaith⟩

end FaithfulUnitDistance.Audit
