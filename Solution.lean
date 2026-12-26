module

public import FaithfulUnitDistance.Audit

/-!
# Faithful unit-distance drawings in the plane

The first theorem is the Mathlib formulation in the project's audit. We express
the other results in the same graph language and use the original proofs.
-/

@[expose] public section

namespace FaithfulUnitDistance.Palomar

open SimpleGraph

variable {V : Type} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]

omit [Fintype V] [DecidableRel G.Adj] in
private theorem noShortCycles_of_egirth (hgirth : 5 ≤ G.egirth) : NoShortCycles G := by
  intro v c hc
  have h5 : ((5 : ℕ) : ℕ∞) ≤ c.length := hgirth.trans hc.egirth_le_length
  have : 5 ≤ c.length := by exact_mod_cast h5
  omega

omit [Fintype V] [DecidableRel G.Adj] in
private theorem toEmbedding {p : V → Plane} (hf : IsFaithfulDrawing G p) :
    ∃ U : G.UnitDistEmbedding (EuclideanSpace ℝ (Fin 2)),
      ∀ u v, dist (U.p u) (U.p v) = 1 → G.Adj u v :=
  ⟨⟨⟨p, hf.1.1⟩, fun h => hf.1.2 _ _ h⟩, hf.2⟩

/-- **Theorem 1.1.** Every subcubic graph of girth at least five admits a faithful
unit-distance drawing in the plane. Mathlib's `UnitDistEmbedding` includes injectivity
and unit edge lengths. The displayed implication rules out any extra unit distances. -/
theorem theorem_1_1 (hdeg : G.maxDegree ≤ 3) (hgirth : 5 ≤ G.egirth) :
    ∃ U : G.UnitDistEmbedding (EuclideanSpace ℝ (Fin 2)),
      ∀ u v, dist (U.p u) (U.p v) = 1 → G.Adj u v :=
  Audit.faithful_unitDistEmbedding G hdeg hgirth

/-- **Theorem 1.2.** One can choose the drawing to be regular, meaning that the real
Fréchet derivative of the squared-edge-length map at the placement is surjective. -/
theorem theorem_1_2 [DecidableEq V] (hdeg : G.maxDegree ≤ 3) (hgirth : 5 ≤ G.egirth) :
    ∃ U : G.UnitDistEmbedding (EuclideanSpace ℝ (Fin 2)),
      (∀ u v, dist (U.p u) (U.p v) = 1 → G.Adj u v) ∧
      Function.Surjective (fderiv ℝ (squaredEdgeLengths G) U.p) := by
  obtain ⟨p, hf, hr⟩ := regularDrawingTheorem V G
    (fun v => (G.degree_le_maxDegree v).trans hdeg) (noShortCycles_of_egirth G hgirth)
  exact ⟨⟨⟨p, hf.1.1⟩, fun h => hf.1.2 _ _ h⟩, hf.2, hr⟩

/-- **Corollary 1.3.** All assignments of edge lengths in one open interval about one
are realised by injective placements. The same interval excludes every distance
between distinct nonadjacent vertices. -/
theorem corollary_1_3 (hdeg : G.maxDegree ≤ 3) (hgirth : 5 ≤ G.egirth) :
    ∃ ε > 0, ∀ ℓ : G.edgeSet → ℝ, (∀ e, |ℓ e - 1| < ε) →
      ∃ p : V → EuclideanSpace ℝ (Fin 2), Function.Injective p ∧
        (∀ u v (h : G.Adj u v), dist (p u) (p v) = ℓ ⟨s(u, v), h⟩) ∧
        ∀ u v, u ≠ v → ¬ G.Adj u v → ε ≤ |dist (p u) (p v) - 1| :=
  edgeLengthsCorollary V G (fun v => (G.degree_le_maxDegree v).trans hdeg)
    (noShortCycles_of_egirth G hgirth)

/-- **Corollary 1.5.** Every cubic graph of girth at least five has a faithful
unit-distance drawing in the plane. -/
theorem corollary_1_5 (hcubic : ∀ v, G.degree v = 3) (hgirth : 5 ≤ G.egirth) :
    ∃ U : G.UnitDistEmbedding (EuclideanSpace ℝ (Fin 2)),
      ∀ u v, dist (U.p u) (U.p v) = 1 → G.Adj u v := by
  obtain ⟨p, hf⟩ := cubicCorollary V G hcubic (noShortCycles_of_egirth G hgirth)
  exact toEmbedding G hf

/-- **Corollary 1.5, answering Question 1.4.** Every proper snark has such a drawing.
A snark is connected, cubic and admits no proper three-edge-colouring. The additional
requirements are girth at least five and at least four edges across every cut whose
two sides each contain a cycle. -/
theorem corollary_1_5_proper_snark (hconn : G.Connected) (hcubic : ∀ v, G.degree v = 3)
    (hnocol : ¬ ∃ c : G.edgeSet → Fin 3, ∀ e f : G.edgeSet, e ≠ f →
      (∃ v, v ∈ e.1 ∧ v ∈ f.1) → c e ≠ c f)
    (hgirth : 5 ≤ G.egirth)
    (hcut : ∀ S : Set V, ¬ (G.induce S).IsAcyclic → ¬ (G.induce Sᶜ).IsAcyclic →
      4 ≤ {e : Sym2 V | e ∈ G.edgeSet ∧ ∃ u v, e = s(u, v) ∧ u ∈ S ∧ v ∉ S}.ncard) :
    ∃ U : G.UnitDistEmbedding (EuclideanSpace ℝ (Fin 2)),
      ∀ u v, dist (U.p u) (U.p v) = 1 → G.Adj u v := by
  obtain ⟨p, hf⟩ := properSnarkCorollary V G
    ⟨⟨hconn, hcubic, hnocol⟩, noShortCycles_of_egirth G hgirth, hcut⟩
  exact toEmbedding G hf

end FaithfulUnitDistance.Palomar
