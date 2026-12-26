module

public import FaithfulUnitDistance
meta import FaithfulUnitDistance

/-!
# Axiom check

Every result of the paper that is formalized here depends only on the three standard axioms
`propext`, `Classical.choice` and `Quot.sound`. Continuous integration fails if any line below
reports another axiom (in particular `sorryAx`).
-/

open FaithfulUnitDistance

-- Section 1: the main theorem, the regular drawing theorem and the corollaries.
#print axioms mainTheorem
#print axioms regularDrawingTheorem
#print axioms edgeLengthsCorollary
#print axioms cubicCorollary
#print axioms properSnarkCorollary
-- Section 1: the remarks on the hypothesis on short cycles.
#print axioms not_unitDistance_complete
#print axioms not_unitDistance_completeBipartite
#print axioms not_unitDistance_mobiusLadder
#print axioms unitDistance_cubeMinusEdge
#print axioms not_faithful_cubeMinusEdge
-- Section 8: Theorem 8.1.
#print axioms thm_cubic
-- Section 9: the Petersen graph and the Heawood graph.
#print axioms PetersenDrawing.petersen_drawing
#print axioms HeawoodDrawing.heawood_drawing
-- Section 10: isolate packets occur.
#print axioms Examples.packet_example
#print axioms Examples.marker_example
#print axioms Audit.faithful_unitDistEmbedding
