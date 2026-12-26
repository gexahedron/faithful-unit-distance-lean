module

public import FaithfulUnitDistance.Statement
public import FaithfulUnitDistance.Basic.Flex
public import FaithfulUnitDistance.Basic.Chart
public import Mathlib.Analysis.InnerProductSpace.TwoDim
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Topology.Algebra.Module.Equiv.Pi
public import Mathlib.Analysis.Calculus.InverseFunctionTheorem.FDeriv
public import Mathlib.Analysis.Calculus.FDeriv.Analytic

@[expose] public section

/-!
# From `ℂ` to the Euclidean plane

The internal placements live in `ℂ`. This file transfers faithfulness and regularity to
`EuclideanSpace ℝ (Fin 2)` along a linear isometry, and along isomorphisms of graphs.

Lean route. A placement `P : V → Plane` corresponds to the placement `fromPlanePi P : V → ℂ`
(apply the inverse isometry at every vertex), and `squaredEdgeLengths G = edgeSqNorm G ∘
fromPlanePi`. Hence the derivative of the squared-edge-length map at `P` is twice the rigidity
map at `fromPlanePi P` composed with `fromPlanePi`, and the two notions of regularity agree.
Corollary 1.3 (`edgeLengths_of_regular_faithful`) follows the paper: the squared-edge-length map
is analytic, so strictly differentiable, and with surjective derivative it maps every
neighbourhood of `p` onto a neighbourhood of `(1, …, 1)`
(`HasStrictFDerivAt.map_nhds_eq_of_surj`). We take the neighbourhood in which the placement is
injective and the distances of non-adjacent pairs differ from `1` by more than `δ`.
-/

namespace FaithfulUnitDistance

open SimpleGraph Filter Topology
open scoped InnerProductSpace

/-- A linear isometry from `ℂ` onto the Euclidean plane. -/
noncomputable def toPlane : ℂ ≃ₗᵢ[ℝ] Plane := Complex.orthonormalBasisOneI.repr

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]

lemma dist_toPlane (z w : ℂ) : dist (toPlane z) (toPlane w) = ‖z - w‖ := by
  rw [dist_eq_norm, ← map_sub, LinearIsometryEquiv.norm_map]

theorem isFaithfulDrawing_of_isFaithfulC {p : V → ℂ} (h : IsFaithfulC G p) :
    IsFaithfulDrawing G (toPlane ∘ p) := by
  refine ⟨⟨toPlane.injective.comp h.1, fun u v huv => ?_⟩, fun u v huv => ?_⟩
  · simp only [Function.comp_apply, dist_toPlane]
    exact (h.2 u v).2 huv
  · simp only [Function.comp_apply, dist_toPlane] at huv
    exact (h.2 u v).1 huv

/-- Placements in the plane as placements in `ℂ`. -/
noncomputable def fromPlanePi : (V → Plane) ≃L[ℝ] (V → ℂ) :=
  ContinuousLinearEquiv.piCongrRight (fun _ : V => toPlane.symm.toContinuousLinearEquiv)

omit [Fintype V] [DecidableEq V] in
lemma fromPlanePi_apply (P : V → Plane) (v : V) : fromPlanePi P v = toPlane.symm (P v) := rfl

omit [Fintype V] [DecidableEq V] in
lemma fromPlanePi_toPlane (p : V → ℂ) : fromPlanePi (toPlane ∘ p) = p := by
  funext v
  simp [fromPlanePi_apply]

omit [Fintype V] [DecidableEq V] [DecidableRel G.Adj] in
variable (G) in
lemma squaredEdgeLengths_eq : squaredEdgeLengths G = edgeSqNorm G ∘ fromPlanePi := by
  funext P e
  obtain ⟨e, he⟩ := e
  induction e using Sym2.ind with
  | _ u v =>
    show ‖P u - P v‖ ^ 2 = ‖toPlane.symm (P u) - toPlane.symm (P v)‖ ^ 2
    rw [← map_sub, LinearIsometryEquiv.norm_map]

lemma hasFDerivAt_squaredEdgeLengths (P : V → Plane) :
    HasFDerivAt (squaredEdgeLengths G)
      (((2 : ℝ) • rigidityCLM (G := G) (fromPlanePi P)).comp
        (fromPlanePi (V := V)).toContinuousLinearMap) P := by
  rw [squaredEdgeLengths_eq]
  exact (hasFDerivAt_edgeSqNorm (fromPlanePi P)).comp P (fromPlanePi (V := V)).hasFDerivAt

lemma analyticAt_squaredEdgeLengths (P : V → Plane) :
    AnalyticAt ℝ (squaredEdgeLengths G) P := by
  rw [squaredEdgeLengths_eq]
  exact (analyticAt_edgeSqNorm (fromPlanePi P)).comp
    ((fromPlanePi (V := V)).toContinuousLinearMap.analyticAt P)

lemma fderiv_squaredEdgeLengths_apply (P Q : V → Plane) :
    fderiv ℝ (squaredEdgeLengths G) P Q =
      (2 : ℝ) • rigidityMap G (fromPlanePi P) (fromPlanePi Q) := by
  rw [(hasFDerivAt_squaredEdgeLengths (G := G) P).fderiv]
  rfl

theorem isRegularPlacement_of_isRegular {p : V → ℂ} (h : IsRegular G p) :
    IsRegularPlacement G (toPlane ∘ p) := by
  intro a
  obtain ⟨q, hq⟩ := h ((1 / 2 : ℝ) • a)
  refine ⟨toPlane ∘ q, ?_⟩
  rw [fderiv_squaredEdgeLengths_apply, fromPlanePi_toPlane, fromPlanePi_toPlane, hq, smul_smul]
  norm_num

theorem isRegular_of_isRegularPlacement {p : V → ℂ} (h : IsRegularPlacement G (toPlane ∘ p)) :
    IsRegular G p := by
  intro a
  obtain ⟨Q, hQ⟩ := h ((2 : ℝ) • a)
  rw [fderiv_squaredEdgeLengths_apply, fromPlanePi_toPlane] at hQ
  exact ⟨fromPlanePi Q, smul_right_injective (G.edgeSet → ℝ) (two_ne_zero : (2 : ℝ) ≠ 0) hQ⟩

variable {W : Type*} [Fintype W] [DecidableEq W] {H : SimpleGraph W} [DecidableRel H.Adj]

/-- Faithful regular placements transfer along graph isomorphisms. -/
theorem IsFaithfulC.comp_iso {p : W → ℂ} (h : IsFaithfulC H p) (e : G ≃g H) :
    IsFaithfulC G (p ∘ e) := by
  refine ⟨h.1.comp e.injective, fun u v => ?_⟩
  simp only [Function.comp_apply]
  rw [h.2, e.map_adj_iff]

theorem IsRegular.comp_iso {p : W → ℂ} (h : IsRegular H p) (e : G ≃g H) :
    IsRegular G (p ∘ e) := by
  intro a
  obtain ⟨q, hq⟩ := h (a ∘ e.mapEdgeSet.symm)
  refine ⟨q ∘ e, ?_⟩
  funext f
  obtain ⟨f, hf⟩ := f
  induction f using Sym2.ind with
  | _ u v =>
    have := congrFun hq (e.mapEdgeSet ⟨s(u, v), hf⟩)
    simp only [Function.comp_apply, Equiv.symm_apply_apply] at this
    rw [← this]
    rfl

/-- **Corollary 1.3** from a regular faithful drawing: the edge lengths can be perturbed
independently. -/
theorem edgeLengths_of_regular_faithful {p : V → Plane} (hf : IsFaithfulDrawing G p)
    (hr : IsRegularPlacement G p) :
    ∃ ε > 0, ∀ ℓ : G.edgeSet → ℝ, (∀ e, |ℓ e - 1| < ε) →
      ∃ p' : V → Plane, Function.Injective p' ∧
        (∀ u v (h : G.Adj u v), dist (p' u) (p' v) = ℓ ⟨s(u, v), h⟩) ∧
        ∀ u v, u ≠ v → ¬ G.Adj u v → ε ≤ |dist (p' u) (p' v) - 1| := by
  classical
  -- a margin `δ` for the non-adjacent pairs
  have hpos : ∀ u v, u ≠ v → ¬ G.Adj u v → 0 < |dist (p u) (p v) - 1| := by
    intro u v _ hadj
    rw [abs_pos, sub_ne_zero]
    exact fun h => hadj (hf.2 u v h)
  obtain ⟨δ, hδ, hδlt⟩ : ∃ δ > 0, ∀ u v, u ≠ v → ¬ G.Adj u v → δ < |dist (p u) (p v) - 1| := by
    have : ∀ᶠ δ in 𝓝[>] (0 : ℝ), ∀ u v, u ≠ v → ¬ G.Adj u v → δ < |dist (p u) (p v) - 1| := by
      rw [Filter.eventually_all]
      intro u
      rw [Filter.eventually_all]
      intro v
      by_cases huv : u ≠ v ∧ ¬ G.Adj u v
      · have h0 : ∀ᶠ δ in 𝓝 (0 : ℝ), δ < |dist (p u) (p v) - 1| :=
          eventually_lt_nhds (hpos u v huv.1 huv.2)
        exact Filter.Eventually.mono (nhdsWithin_le_nhds h0) fun δ hδ _ _ => hδ
      · exact Filter.Eventually.of_forall fun δ h1 h2 => absurd ⟨h1, h2⟩ huv
    obtain ⟨δ, h1, h2⟩ := (this.and eventually_mem_nhdsWithin).exists
    exact ⟨δ, h2, h1⟩
  -- the neighbourhood `N` of `p`
  set N : Set (V → Plane) := {P | Function.Injective P ∧
    ∀ u v, u ≠ v → ¬ G.Adj u v → δ < |dist (P u) (P v) - 1|} with hNdef
  have hN : N ∈ 𝓝 p := by
    have h1 : ∀ᶠ P : V → Plane in 𝓝 p, ∀ u v : V, u ≠ v → P u ≠ P v := by
      rw [Filter.eventually_all]
      intro u
      rw [Filter.eventually_all]
      intro v
      by_cases huv : u = v
      · exact Filter.Eventually.of_forall fun P h => absurd huv h
      · have hc : ContinuousAt (fun P : V → Plane => P u - P v) p :=
          ((continuous_apply u).sub (continuous_apply v)).continuousAt
        exact (hc.eventually_ne (sub_ne_zero.2 (hf.1.1.ne huv))).mono
          fun P hP _ => sub_ne_zero.1 hP
    have h2 : ∀ᶠ P : V → Plane in 𝓝 p, ∀ u v, u ≠ v → ¬ G.Adj u v → δ < |dist (P u) (P v) - 1| := by
      rw [Filter.eventually_all]
      intro u
      rw [Filter.eventually_all]
      intro v
      by_cases huv : u ≠ v ∧ ¬ G.Adj u v
      · have hc : ContinuousAt (fun P : V → Plane => |dist (P u) (P v) - 1|) p :=
          (((continuous_apply u).dist (continuous_apply v)).sub continuous_const).abs.continuousAt
        exact (hc.tendsto.eventually (eventually_gt_nhds (hδlt u v huv.1 huv.2))).mono
          fun P hP _ _ => hP
      · exact Filter.Eventually.of_forall fun P h1 h2 => absurd ⟨h1, h2⟩ huv
    filter_upwards [h1, h2] with P hP1 hP2
    exact ⟨fun u v huv => by_contra fun h => hP1 u v h huv, hP2⟩
  -- the squared-edge-length map is open at `p`
  have hstrict : HasStrictFDerivAt (squaredEdgeLengths G) (fderiv ℝ (squaredEdgeLengths G) p) p :=
    (analyticAt_squaredEdgeLengths (G := G) p).hasStrictFDerivAt
  have hmap := hstrict.map_nhds_eq_of_surj (LinearMap.range_eq_top.2 hr)
  have himg : squaredEdgeLengths G '' N ∈ 𝓝 (squaredEdgeLengths G p) := by
    rw [← hmap]; exact image_mem_map hN
  have hfp : squaredEdgeLengths G p = fun _ => 1 := by
    funext e
    obtain ⟨e, he⟩ := e
    induction e using Sym2.ind with
    | _ u v =>
      show ‖p u - p v‖ ^ 2 = 1
      rw [← dist_eq_norm, hf.1.2 u v he, one_pow]
  rw [hfp] at himg
  obtain ⟨ρ, hρ, hball⟩ := Metric.mem_nhds_iff.1 himg
  refine ⟨min δ (min (ρ / 3) (1 / 2)), lt_min hδ (lt_min (by linarith) (by norm_num)),
    fun ℓ hℓ => ?_⟩
  have hℓ' : ∀ e, |ℓ e - 1| < δ ∧ |ℓ e - 1| < ρ / 3 ∧ |ℓ e - 1| < 1 / 2 := fun e => by
    have := hℓ e
    simp only [lt_min_iff] at this
    exact ⟨this.1, this.2.1, this.2.2⟩
  have hmem : (fun e => ℓ e ^ 2) ∈ Metric.ball (fun _ : G.edgeSet => (1 : ℝ)) ρ := by
    rw [Metric.mem_ball, dist_pi_lt_iff hρ]
    intro e
    rw [Real.dist_eq]
    obtain ⟨-, h2, h3⟩ := hℓ' e
    have hsq : ℓ e ^ 2 - 1 = (ℓ e - 1) * (ℓ e + 1) := by ring
    have hplus : |ℓ e + 1| < 5 / 2 := by
      have : |ℓ e + 1| ≤ |ℓ e - 1| + 2 := by
        calc |ℓ e + 1| = |(ℓ e - 1) + 2| := by ring_nf
          _ ≤ |ℓ e - 1| + |(2 : ℝ)| := abs_add_le _ _
          _ = |ℓ e - 1| + 2 := by norm_num
      linarith
    rw [hsq, abs_mul]
    nlinarith [abs_nonneg (ℓ e - 1), abs_nonneg (ℓ e + 1)]
  obtain ⟨p', ⟨hinj, hfar⟩, hp'⟩ := hball hmem
  refine ⟨p', hinj, fun u v h => ?_, fun u v huv hadj =>
    (min_le_left _ _).trans (hfar u v huv hadj).le⟩
  have h1 : dist (p' u) (p' v) ^ 2 = ℓ ⟨s(u, v), h⟩ ^ 2 := by
    have := congrFun hp' ⟨s(u, v), h⟩
    rw [dist_eq_norm]
    exact this
  have hℓpos : 0 < ℓ ⟨s(u, v), h⟩ := by
    have := (hℓ' ⟨s(u, v), h⟩).2.2
    rw [abs_lt] at this
    linarith
  exact (pow_left_inj₀ dist_nonneg hℓpos.le two_ne_zero).1 h1

end FaithfulUnitDistance
