module

public import FaithfulUnitDistance.Basic.Flex
public import Mathlib.LinearAlgebra.Basis.VectorSpace
public import Mathlib.LinearAlgebra.Pi

@[expose] public section

/-!
# Self-stresses and regularity (Section 9 of the paper)

A *self-stress* of a placement `p` of a graph is a family `(ω_e)` of real numbers on the edges
such that `∑_w ω_{vw} (p_v - p_w) = 0` at every vertex `v`, the sum running over the neighbours `w`
of `v` (equation `(exc:stress)` of the paper). Since
`∑_{uv ∈ E} ω_{uv} (p_u - p_v) · (q_u - q_v) = ∑_v q_v · ∑_w ω_{vw} (p_v - p_w)`, a placement is
regular if and only if its only self-stress is zero. Section 9 uses the direction "only the zero
self-stress ⇒ regular", which is `isRegular_of_selfStress`.

Lean encoding: edge weights are functions `ω : V → V → ℝ` that are symmetric and vanish on
non-adjacent pairs; the stress equation at `v` is written as a sum over all vertices `w`.
`isRegular_of_selfStress_equiv` restates the criterion through a relabelling `W ≃ V` of the
vertices, which is how the explicit drawings of Section 9 are checked.

We also record two elementary formulas for `ℂ`: the norm of `z` is one iff `re² + im² = 1`, and
the real scalar product is `re·re + im·im`.
-/

namespace FaithfulUnitDistance

open SimpleGraph
open scoped InnerProductSpace ComplexConjugate

section Complex

theorem norm_eq_one_iff_re_im (z : ℂ) : ‖z‖ = 1 ↔ z.re * z.re + z.im * z.im = 1 := by
  rw [Complex.norm_def, Real.sqrt_eq_one, Complex.normSq_apply]

theorem norm_eq_zero_iff_re_im (z : ℂ) : ‖z‖ = 0 ↔ z.re * z.re + z.im * z.im = 0 := by
  rw [Complex.norm_def, Real.sqrt_eq_zero (Complex.normSq_nonneg z), Complex.normSq_apply]

theorem real_inner_eq_re_im (w z : ℂ) : ⟪w, z⟫_ℝ = w.re * z.re + w.im * z.im := by
  rw [Complex.inner]
  simp only [Complex.mul_re, Complex.conj_re, Complex.conj_im]
  ring

end Complex

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]

/-- The coordinate vector of the edge `vw` in `ℝ^E`, and `0` if `vw` is not an edge. -/
noncomputable def edgeIndicator (G : SimpleGraph V) [DecidableRel G.Adj] (v w : V) :
    G.edgeSet → ℝ :=
  if h : G.Adj v w then Pi.single (⟨s(v, w), h⟩ : G.edgeSet) 1 else 0

omit [Fintype V] in
theorem edgeIndicator_apply (v w a b : V) (he : s(a, b) ∈ G.edgeSet) :
    edgeIndicator G v w ⟨s(a, b), he⟩ = if s(a, b) = s(v, w) then 1 else 0 := by
  unfold edgeIndicator
  by_cases h1 : G.Adj v w
  · rw [dite_eq_left h1]
    by_cases h2 : s(a, b) = s(v, w)
    · rw [ite_eq_left h2, Pi.single_apply, ite_eq_left (Subtype.ext h2)]
    · rw [ite_eq_right h2, Pi.single_apply, ite_eq_right (fun h => h2 (congrArg Subtype.val h))]
  · rw [dite_eq_right h1]
    by_cases h2 : s(a, b) = s(v, w)
    · exact absurd ((SimpleGraph.mem_edgeSet G).mp (h2 ▸ he)) h1
    · rw [ite_eq_right h2]
      rfl

omit [Fintype V] in
theorem edgeIndicator_symm (v w : V) : edgeIndicator G v w = edgeIndicator G w v := by
  funext ⟨e, he⟩
  induction e using Sym2.ind with
  | _ a b => rw [edgeIndicator_apply, edgeIndicator_apply, Sym2.eq_swap (a := v)]

/-- The rigidity map on a vector supported at one vertex. -/
theorem rigidityMap_single (p : V → ℂ) (v : V) (z : ℂ) :
    rigidityMap G p (Pi.single v z) = ∑ w, ⟪p v - p w, z⟫_ℝ • edgeIndicator G v w := by
  funext ⟨e, he⟩
  induction e using Sym2.ind with
  | _ a b =>
    have hab : a ≠ b := G.ne_of_adj he
    simp only [rigidityMap, edgeRow, LinearMap.coe_mk, AddHom.coe_mk, Sym2.lift_mk,
      Finset.sum_apply, Pi.smul_apply, smul_eq_mul, edgeIndicator_apply]
    by_cases hva : v = a
    · subst hva
      rw [Finset.sum_eq_single b]
      · rw [ite_eq_left rfl, mul_one, Pi.single_eq_same, Pi.single_eq_of_ne hab.symm, sub_zero]
      · intro w _ hwb
        rw [ite_eq_right, mul_zero]
        intro h
        rcases Sym2.eq_iff.mp h with ⟨_, h'⟩ | ⟨_, h'⟩
        · exact hwb h'.symm
        · exact hab h'.symm
      · intro h
        exact absurd (Finset.mem_univ b) h
    · by_cases hvb : v = b
      · subst hvb
        rw [Finset.sum_eq_single a]
        · rw [ite_eq_left Sym2.eq_swap, mul_one, Pi.single_eq_same, Pi.single_eq_of_ne hab,
            zero_sub, inner_neg_right, ← inner_neg_left, neg_sub]
        · intro w _ hwa
          rw [ite_eq_right, mul_zero]
          intro h
          rcases Sym2.eq_iff.mp h with ⟨h', _⟩ | ⟨h', _⟩
          · exact hab h'
          · exact hwa h'.symm
        · intro h
          exact absurd (Finset.mem_univ a) h
      · rw [Pi.single_eq_of_ne (Ne.symm hva), Pi.single_eq_of_ne (Ne.symm hvb), sub_zero,
          inner_zero_right]
        symm
        apply Finset.sum_eq_zero
        intro w _
        rw [ite_eq_right, mul_zero]
        intro h
        rcases Sym2.eq_iff.mp h with ⟨h', _⟩ | ⟨_, h'⟩
        · exact hva h'.symm
        · exact hvb h'.symm

/-- **Self-stresses and regularity** (Section 9 of the paper). If every self-stress of `p`
vanishes, then `p` is a regular placement. -/
theorem isRegular_of_selfStress {p : V → ℂ}
    (h : ∀ ω : V → V → ℝ, (∀ v w, ω v w = ω w v) → (∀ v w, ¬ G.Adj v w → ω v w = 0) →
      (∀ v, ∑ w, (ω v w : ℂ) * (p v - p w) = 0) → ∀ v w, G.Adj v w → ω v w = 0) :
    IsRegular G p := by
  by_contra hns
  have hlt : LinearMap.range (rigidityMap G p) < ⊤ := by
    rw [lt_top_iff_ne_top, Ne, LinearMap.range_eq_top]
    exact hns
  obtain ⟨f, hf0, hf⟩ := (LinearMap.range (rigidityMap G p)).exists_le_ker_of_lt_top hlt
  have hfR : ∀ q, f (rigidityMap G p q) = 0 := fun q => hf ⟨q, rfl⟩
  have hω := h (fun v w => f (edgeIndicator G v w))
    (fun v w => by simp only [edgeIndicator_symm v w])
    (fun v w hvw => by simp only [edgeIndicator, dite_eq_right hvw, map_zero])
    (fun v => by
      have key : ∀ z : ℂ, ∑ w, f (edgeIndicator G v w) * ⟪p v - p w, z⟫_ℝ = 0 := by
        intro z
        have := hfR (Pi.single v z)
        rw [rigidityMap_single, map_sum] at this
        simpa only [map_smul, smul_eq_mul, mul_comm] using this
      apply Complex.ext
      · have := key 1
        simp only [real_inner_eq_re_im, Complex.one_re, Complex.one_im, mul_one, mul_zero,
          add_zero] at this
        simpa only [Complex.re_sum, Complex.re_ofReal_mul, Complex.zero_re] using this
      · have := key Complex.I
        simp only [real_inner_eq_re_im, Complex.I_re, Complex.I_im, mul_one, mul_zero,
          zero_add] at this
        simpa only [Complex.im_sum, Complex.im_ofReal_mul, Complex.zero_im] using this)
  apply hf0
  apply LinearMap.pi_ext
  rintro ⟨e, he⟩ x
  induction e using Sym2.ind with
  | _ a b =>
    have h1 : Pi.single (⟨s(a, b), he⟩ : G.edgeSet) x = x • edgeIndicator G a b := by
      have he' : G.Adj a b := he
      rw [edgeIndicator, dite_eq_left he']
      funext i
      simp only [Pi.single_apply, Pi.smul_apply, smul_eq_mul, mul_ite, mul_one, mul_zero]
    have h2 : f (edgeIndicator G a b) = 0 := hω a b he
    rw [h1, map_smul, h2, smul_zero, LinearMap.zero_apply]

/-- The criterion of `isRegular_of_selfStress`, through a relabelling `e : W ≃ V`. -/
theorem isRegular_of_selfStress_equiv {W : Type*} [Fintype W] (e : W ≃ V) {p : V → ℂ}
    (h : ∀ ω : W → W → ℝ, (∀ i j, ω i j = ω j i) → (∀ i j, ¬ G.Adj (e i) (e j) → ω i j = 0) →
      (∀ i, ∑ j, (ω i j : ℂ) * (p (e i) - p (e j)) = 0) →
        ∀ i j, G.Adj (e i) (e j) → ω i j = 0) :
    IsRegular G p := by
  apply isRegular_of_selfStress
  intro ω hs hn hst v w hvw
  have := h (fun i j => ω (e i) (e j)) (fun i j => hs _ _) (fun i j hij => hn _ _ hij)
    (fun i => by
      have := hst (e i)
      rwa [← e.sum_comp] at this) (e.symm v) (e.symm w) (by simpa using hvw)
  simpa using this

end FaithfulUnitDistance
