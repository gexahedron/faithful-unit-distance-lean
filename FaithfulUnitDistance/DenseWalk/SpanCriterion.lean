module

public import FaithfulUnitDistance.DenseWalk.Basic

@[expose] public section

/-!
# The span criterion (Lemma 6.2), radial loads (Lemma 7.2), and (C2), (C4) at the terminals

Loads are functions `V → ℂ`; `span(ρ₀, ρₘ)` is taken at phase `0` (`rowSpan`). At the parameters
`x` everything is rotated by `rot (x φ)`, and membership in the span does not depend on `x`
(lines 2227–2228 of the source).
-/

namespace FaithfulUnitDistance

namespace DenseSetting

open SimpleGraph Finset Complex
open scoped InnerProductSpace ComplexConjugate

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
  {ι : Type*} [Fintype ι] (S : DenseSetting G ι)

/-- **Lemma 6.2**, disjoint anchor pairs. -/
theorem span_criterion_disjoint (hd : Disjoint ({S.a, S.a'} : Finset V) {S.b, S.b'})
    (W : V → ℂ) :
    W ∈ S.rowSpan ↔ (∀ v ∉ S.AP, W v = 0) ∧ W S.a + W S.a' = 0 ∧ W S.b + W S.b' = 0 ∧
      (∃ r : ℝ, W S.a = r • S.u0 0) ∧ ∃ r : ℝ, W S.b = r • S.u0 S.m := by
  sorry

/-- **Lemma 6.2**, a common anchor `c` (the paper names the anchors so that `a' = b' = c`; here
`a₁` and `b₁` are the other anchors of `s₀` and `sₘ`). -/
theorem span_criterion_common {c a₁ b₁ : V} (ha : ({S.a, S.a'} : Finset V) = {a₁, c})
    (hb : ({S.b, S.b'} : Finset V) = {b₁, c}) (W : V → ℂ) :
    W ∈ S.rowSpan ↔ (∀ v ∉ S.AP, W v = 0) ∧ W a₁ + W b₁ + W c = 0 ∧
      (∃ r : ℝ, W a₁ = r • S.u0 0) ∧ ∃ r : ℝ, W b₁ = r • S.u0 S.m := by
  sorry

/-- **Lemma 6.2**, last assertion, for the terminal `s₀`: if `y` is an anchor of `s₀` and `z` is
not, then `u₀[y] - u₀[z] ∉ span(ρ₀, ρₘ)`. -/
theorem termRow_not_mem_rowSpan_zero {y z : V} (hy : y ∈ ({S.a, S.a'} : Finset V))
    (hz : z ∉ ({S.a, S.a'} : Finset V)) : termRow (S.u0 0) y z ∉ S.rowSpan := by
  sorry

/-- **Lemma 6.2**, last assertion, for the terminal `sₘ`. -/
theorem termRow_not_mem_rowSpan_last {y z : V} (hy : y ∈ ({S.b, S.b'} : Finset V))
    (hz : z ∉ ({S.b, S.b'} : Finset V)) : termRow (S.u0 S.m) y z ∉ S.rowSpan := by
  sorry

/-- **Lemma 7.2** (radial loads). If `u_l[y] - u_l[z] ∈ span(ρ₀, ρₘ)` for anchors `y ≠ z`, then
`{y, z}` is the anchor pair of a terminal `t ∈ {s₀, sₘ}` and `u_l = ±u_t`. -/
theorem radial (l : ℕ) {y z : V} (hyz : y ≠ z) (h : termRow (S.u0 l) y z ∈ S.rowSpan) :
    (({y, z} : Finset V) = {S.a, S.a'} ∧ (S.u0 l = S.u0 0 ∨ S.u0 l = -S.u0 0)) ∨
      (({y, z} : Finset V) = {S.b, S.b'} ∧ (S.u0 l = S.u0 S.m ∨ S.u0 l = -S.u0 S.m)) := by
  sorry

/-- The span criterion in rotated form: `rot φ · w ∈ span(ρ₀(x), ρₘ(x))` iff `w ∈ rowSpan`. -/
theorem rotLoad_mem_span_iff (x : ι → ℝ) (w : V → ℂ) :
    S.rotLoad x w ∈ Submodule.span ℝ {termRow (S.u x 0) S.a S.a', termRow (S.u x S.m) S.b S.b'} ↔
      w ∈ S.rowSpan := by
  sorry

/-- (C2) for the two anchors of `s₀`, derived from (C3) with the load `J u₀[a] - J u₀[a']`
(used in the proof of Theorem 7.1, sites against anchors). -/
theorem generic_exists_ne_zero : Generic (fun x => ∃ U ∈ S.K x, U S.a ≠ U S.a') := by
  sorry

/-- (C2) for the two anchors of `sₘ`. -/
theorem generic_exists_ne_last : Generic (fun x => ∃ U ∈ S.K x, U S.b ≠ U S.b') := by
  sorry

/-- (C4) for the terminal `s₀`, derived from (C3) and `termRow_not_mem_rowSpan_zero`. -/
theorem generic_C4_zero {y z : V} (hy : y ∈ ({S.a, S.a'} : Finset V)) (hz : z ∈ S.Ao)
    (hz' : z ∉ ({S.a, S.a'} : Finset V)) :
    Generic (fun x => ∃ U ∈ S.K x, ⟪S.u x 0, U y - U z⟫_ℝ ≠ 0) := by
  sorry

/-- (C4) for the terminal `sₘ`. -/
theorem generic_C4_last {y z : V} (hy : y ∈ ({S.b, S.b'} : Finset V)) (hz : z ∈ S.Ao)
    (hz' : z ∉ ({S.b, S.b'} : Finset V)) :
    Generic (fun x => ∃ U ∈ S.K x, ⟪S.u x S.m, U y - U z⟫_ℝ ≠ 0) := by
  sorry

/-- (C3) combined with (C1): a load at phase `0`, supported on `A°` and outside
`span(ρ₀, ρₘ)`, is non-zero on the anchor velocities of some flex, for generic parameters. -/
theorem generic_exists_flex_pairing_ne {w : V → ℂ} (hw : ∀ v, v ∉ S.Ao → w v = 0)
    (hspan : w ∉ S.rowSpan) :
    Generic (fun x => ∃ q ∈ flexSpace G (S.p0 x), pairing S.Ao (S.rotLoad x w) q ≠ 0) := by
  sorry

end DenseSetting

end FaithfulUnitDistance
