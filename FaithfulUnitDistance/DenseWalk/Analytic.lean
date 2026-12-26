module

public import FaithfulUnitDistance.DenseWalk.SitesAnchors

@[expose] public section

/-!
# Zero sets in a chart (lines 919–923 of the source), as used in the proof of Theorem 7.1

"Since `B` is connected, an analytic function on `B` that vanishes on a non-empty open subset
vanishes identically. Hence the zero set of an analytic function that is not identically zero is
closed and nowhere dense in `B`, and so is a finite union of such sets." The last step of the proof
of Theorem 7.1 (sites against anchors, lines 3271–3272) uses this for two or three functions. In
terms of germs at `p₀` in `M_G`: the product of two analytic functions neither of which vanishes
near `p₀` on `M_G` does not vanish near `p₀` on `M_G`.

This statement belongs with Lemma 2.2 (`FaithfulUnitDistance.Basic.Chart`); it is stated here
because Sections 6–7 need it and `Chart.lean` is owned by another lane.

## Lean route

Both statements are proved in `FaithfulUnitDistance.DenseWalk.AnalyticAux`
(`chart_not_eventually_mul_eq_zero`, `curve_not_eventually_eq`). For the first, the analytic chart
`Ψ` of Lemma 2.2 (`exists_chart`) carries a small ball of the flex space onto a neighbourhood of
`p₀` in `M_G`; `f ∘ Ψ` and `g ∘ Ψ` are analytic on a ball and not identically zero on any smaller
ball, so by the identity theorem on the connected ball (`exists_forall_ne_zero`) they have a common
non-zero point arbitrarily close to `0`, contradicting `f g = 0` near `p₀`. The second statement is
the elementary fact that a function constant near `0` has vanishing first and second derivatives
at `0`.
-/

namespace FaithfulUnitDistance

open Filter Topology

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]

/-- At a regular point of `M_G`, the germs of analytic functions on `M_G` have no zero divisors. -/
theorem not_eventually_mul_eq_zero {p₀ : V → ℂ} (hp : p₀ ∈ unitSet G) (hreg : IsRegular G p₀)
    {f g : (V → ℂ) → ℝ} (hf : AnalyticOnNhd ℝ f Set.univ) (hg : AnalyticOnNhd ℝ g Set.univ)
    (hf0 : ¬ ∀ᶠ p in 𝓝[unitSet G] p₀, f p = 0) (hg0 : ¬ ∀ᶠ p in 𝓝[unitSet G] p₀, g p = 0) :
    ¬ ∀ᶠ p in 𝓝[unitSet G] p₀, f p * g p = 0 :=
  chart_not_eventually_mul_eq_zero hp hreg hf hg hf0 hg0

/-- A function on `M_G` is not constant near `p₀` if its composition with some `C²` curve in
`M_G` through `p₀` has a non-zero first or second derivative at `0`. -/
theorem not_eventually_eq_of_deriv {p₀ : V → ℂ} {f : (V → ℂ) → ℝ} {γ : ℝ → V → ℂ}
    (hγ : ContDiffAt ℝ 2 γ 0) (hγ0 : γ 0 = p₀) (hγM : ∀ᶠ t in 𝓝 0, γ t ∈ unitSet G)
    (hd : deriv (fun t => f (γ t)) 0 ≠ 0 ∨ deriv (deriv (fun t => f (γ t))) 0 ≠ 0) :
    ¬ ∀ᶠ p in 𝓝[unitSet G] p₀, f p = f p₀ :=
  curve_not_eventually_eq hγ hγ0 hγM hd

end FaithfulUnitDistance
