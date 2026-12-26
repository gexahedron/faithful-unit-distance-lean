module

public import FaithfulUnitDistance.Collapsed.Defs
public import FaithfulUnitDistance.Anchors.Basic
public import FaithfulUnitDistance.Collapsed.Dependence
public import FaithfulUnitDistance.Collapsed.CoreBasic
public import FaithfulUnitDistance.Collapsed.CoreForest
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
public import Mathlib.Combinatorics.SimpleGraph.DegreeSum

@[expose] public section

/-!
# Flexes of the collapsed configuration (Lemma 3.5 of the paper)

We follow the proof of the paper. The flex equations (3.3), (3.4) are computed from the edge forms
at `p₀`; given `U ∈ K` the values `X_s` are determined, and the values `Y_s` are integrated along
the path components of `G - A` (`IsAcyclic.exists_potential`). The dimension count
`2|V| - |E| = 2|A| - ρ + c` uses `2|E| = 3|V|`, the count `4|A| = |V| + 2c` of Section 3.1 and
`ρ + |V| = 4|A|` (which is the paper's `3|A| = n + ρ`).
-/

namespace FaithfulUnitDistance

open SimpleGraph Finset Complex
open scoped InnerProductSpace ComplexConjugate

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
  {A : Finset V}

/-- The anchor part of a placement velocity. -/
def anchorPart (A : Finset V) (q : V → ℂ) : V → ℂ := fun v => if v ∈ A then q v else 0

theorem mem_N_iff {t a : V} : a ∈ N G A t ↔ G.Adj t a ∧ a ∈ A := by
  simp [N, Finset.mem_filter, SimpleGraph.mem_neighborFinset]

namespace HexWalk

variable (W : HexWalk G A)

theorem dir_step (φ : Phase G A) {s s' : V} (h : (forestGraph G A).Adj s s') :
    (W.u s' = W.u s * ω ∧ W.dir φ s' = W.dir φ s * ω) ∨
      (W.u s' = W.u s * conj ω ∧ W.dir φ s' = W.dir φ s * conj ω) := by
  simp only [HexWalk.dir, comp_eq_of_forest_adj h]
  rcases W.step s s' h with h' | h'
  · left; exact ⟨h', by rw [h']; ring⟩
  · right; exact ⟨h', by rw [h']; ring⟩

theorem sigma_of_ω {s s' : V} (h : W.u s' = W.u s * ω) : W.sigma s s' = 1 := by
  simp [HexWalk.sigma, h]

theorem sigma_of_conj {s s' : V} (hs : s ∉ A) (h : W.u s' = W.u s * conj ω) :
    W.sigma s s' = -1 := by
  simp only [HexWalk.sigma]
  rw [if_neg]
  intro h'
  rw [h] at h'
  exact conj_ω_ne_ω (mul_left_cancel₀ (W.u_ne_zero hs) h')

theorem sigma_sq {s s' : V} : W.sigma s s' * W.sigma s s' = 1 := by
  simp only [HexWalk.sigma]; split_ifs <;> norm_num

theorem sigma_swap {s s' : V} (h : (forestGraph G A).Adj s s') :
    W.sigma s' s = -W.sigma s s' := by
  have hs := h.2.1
  have hs' := h.2.2
  rcases W.step s s' h with h' | h'
  · rw [W.sigma_of_ω h']
    have : W.u s = W.u s' * conj ω := by rw [h', mul_assoc, ω_mul_conj, mul_one]
    rw [W.sigma_of_conj hs' this]
  · rw [W.sigma_of_conj hs h']
    have : W.u s = W.u s' * ω := by
      rw [h', mul_assoc, mul_comm (conj ω), ω_mul_conj, mul_one]
    rw [W.sigma_of_ω this, neg_neg]

end HexWalk

theorem HexWalk.p0_mem_unitSet (hG : IsCubicGirthFive G) (hA : IsAnchorSet G A) (W : HexWalk G A)
    (φ : Phase G A) : W.p0 φ ∈ unitSet G := by
  intro u v huv
  by_cases hu : u ∈ A <;> by_cases hv : v ∈ A
  · exact absurd huv (hA.1 u hu v hv)
  · simp only [HexWalk.p0, if_pos hu, if_neg hv, zero_sub, norm_neg]; exact W.norm_dir φ hv
  · simp only [HexWalk.p0, if_neg hu, if_pos hv, sub_zero]; exact W.norm_dir φ hu
  · simp only [HexWalk.p0, if_neg hu, if_neg hv]
    have hf : (forestGraph G A).Adj u v := ⟨huv, hu, hv⟩
    rcases W.dir_step φ hf with ⟨_, h⟩ | ⟨_, h⟩ <;> rw [h]
    · rw [show W.dir φ u - W.dir φ u * ω = W.dir φ u * (1 - ω) by ring, norm_mul,
        W.norm_dir φ hu, norm_one_sub_ω, one_mul]
    · rw [show W.dir φ u - W.dir φ u * conj ω = W.dir φ u * (1 - conj ω) by ring, norm_mul,
        W.norm_dir φ hu, norm_one_sub_conj_ω, one_mul]

/-- The edge form of a step `+60°`. -/
theorem edge_identity_ω (d q q' : ℂ) :
    ⟪d - d * ω, q - q'⟫_ℝ = (1 / 2) * (⟪d, q⟫_ℝ + ⟪d * ω, q'⟫_ℝ) -
      (Real.sqrt 3 / 2) * (⟪Complex.I * d, q⟫_ℝ - ⟪Complex.I * (d * ω), q'⟫_ℝ) := by
  simp only [Complex.inner, Complex.mul_re, Complex.mul_im, Complex.sub_re, Complex.sub_im,
    Complex.conj_re, Complex.conj_im, Complex.I_re, Complex.I_im, ω_re, ω_im, map_sub, map_mul,
    Complex.conj_I, Complex.neg_re, Complex.neg_im]
  linear_combination ((q'.re * d.re + q'.im * d.im) / 4) * sqrt3_sq

/-- The edge form of a step `-60°`. -/
theorem edge_identity_conj (d q q' : ℂ) :
    ⟪d - d * conj ω, q - q'⟫_ℝ = (1 / 2) * (⟪d, q⟫_ℝ + ⟪d * conj ω, q'⟫_ℝ) +
      (Real.sqrt 3 / 2) * (⟪Complex.I * d, q⟫_ℝ - ⟪Complex.I * (d * conj ω), q'⟫_ℝ) := by
  simp only [Complex.inner, Complex.mul_re, Complex.mul_im, Complex.sub_re, Complex.sub_im,
    Complex.conj_re, Complex.conj_im, Complex.I_re, Complex.I_im, ω_re, ω_im, map_sub, map_mul,
    Complex.conj_I, Complex.neg_re, Complex.neg_im, Complex.conj_conj]
  linear_combination ((q'.re * d.re + q'.im * d.im) / 4) * sqrt3_sq

/-- The edge form of a forest edge in terms of `X` and `Y`. -/
theorem HexWalk.edge_form (W : HexWalk G A) (φ : Phase G A) {s s' : V}
    (h : (forestGraph G A).Adj s s') (q : V → ℂ) :
    ⟪W.dir φ s - W.dir φ s', q s - q s'⟫_ℝ =
      (1 / 2) * (⟪W.dir φ s, q s⟫_ℝ + ⟪W.dir φ s', q s'⟫_ℝ) -
        W.sigma s s' * (Real.sqrt 3 / 2) *
          (⟪Complex.I * W.dir φ s, q s⟫_ℝ - ⟪Complex.I * W.dir φ s', q s'⟫_ℝ) := by
  rcases W.dir_step φ h with ⟨hu, hd⟩ | ⟨hu, hd⟩
  · rw [hd, W.sigma_of_ω hu, edge_identity_ω]; ring
  · rw [hd, W.sigma_of_conj h.2.1 hu, edge_identity_conj]; ring

/-- **Lemma 3.5**, equations (3.3) and (3.4): with `X_s = u_s · q_s`, `Y_s = J u_s · q_s`,
`q` is a flex iff `X_s = u_s · U_a` for every edge `sa` and
`X_s + X_{s'} = σ √3 (Y_s - Y_{s'})` for consecutive sites. -/
theorem HexWalk.mem_flexSpace_iff (hG : IsCubicGirthFive G) (hA : IsAnchorSet G A)
    (W : HexWalk G A) (φ : Phase G A) (q : V → ℂ) :
    q ∈ flexSpace G (W.p0 φ) ↔
      (∀ s a, s ∉ A → a ∈ A → G.Adj s a → ⟪W.dir φ s, q s⟫_ℝ = ⟪W.dir φ s, q a⟫_ℝ) ∧
      ∀ s s', (forestGraph G A).Adj s s' →
        ⟪W.dir φ s, q s⟫_ℝ + ⟪W.dir φ s', q s'⟫_ℝ =
          W.sigma s s' * Real.sqrt 3 *
            (⟪Complex.I * W.dir φ s, q s⟫_ℝ - ⟪Complex.I * W.dir φ s', q s'⟫_ℝ) := by
  constructor
  · intro hq
    refine ⟨fun s a hs ha hsa => ?_, fun s s' h => ?_⟩
    · have := hq s a hsa
      simp only [HexWalk.p0, if_neg hs, if_pos ha, sub_zero, inner_sub_right] at this
      linarith
    · have := hq s s' h.1
      simp only [HexWalk.p0, if_neg h.2.1, if_neg h.2.2] at this
      rw [W.edge_form φ h] at this
      linarith
  · rintro ⟨hs, hp⟩ u v huv
    by_cases hu : u ∈ A <;> by_cases hv : v ∈ A
    · exact absurd huv (hA.1 u hu v hv)
    · simp only [HexWalk.p0, if_pos hu, if_neg hv, zero_sub, inner_neg_left, inner_sub_right]
      have := hs v u hv hu huv.symm
      linarith
    · simp only [HexWalk.p0, if_neg hu, if_pos hv, sub_zero, inner_sub_right]
      have := hs u v hu hv huv
      linarith
    · have hf : (forestGraph G A).Adj u v := ⟨huv, hu, hv⟩
      simp only [HexWalk.p0, if_neg hu, if_neg hv]
      rw [W.edge_form φ hf, hp u v hf]
      ring

/-- **Lemma 3.5**: the anchor velocities of a flex form an element of `K`. -/
theorem HexWalk.anchorPart_mem_Kspace (hG : IsCubicGirthFive G) (hA : IsAnchorSet G A)
    (W : HexWalk G A) (φ : Phase G A) {q : V → ℂ} (hq : q ∈ flexSpace G (W.p0 φ)) :
    anchorPart A q ∈ Kspace G A (W.dir φ) (Tset G A) := by
  have hs := ((W.mem_flexSpace_iff hG hA φ q).1 hq).1
  refine ⟨fun v hv => by simp [anchorPart, hv], fun t ht a ha b hb => ?_⟩
  have htA : t ∉ A := (Finset.mem_filter.1 ht).2.1
  rw [mem_N_iff] at ha hb
  simp only [anchorPart, if_pos ha.2, if_pos hb.2, inner_sub_right]
  rw [← hs t a htA ha.2 ha.1, ← hs t b htA hb.2 hb.1, sub_self]

theorem re_sq_add_im_sq {d : ℂ} (hd : ‖d‖ = 1) : d.re ^ 2 + d.im ^ 2 = 1 := by
  have := Complex.sq_norm d
  rw [hd, Complex.normSq_apply] at this; nlinarith

/-- Decomposition of a vector along an orthonormal frame `d, J d`. -/
theorem frame_decomp {d : ℂ} (hd : ‖d‖ = 1) (z : ℂ) :
    z = (⟪d, z⟫_ℝ : ℂ) * d + (⟪Complex.I * d, z⟫_ℝ : ℂ) * (Complex.I * d) := by
  have h2 := re_sq_add_im_sq hd
  apply Complex.ext
  · simp only [Complex.inner, Complex.mul_re, Complex.mul_im, Complex.conj_re, Complex.conj_im,
      Complex.I_re, Complex.I_im, Complex.ofReal_re, Complex.ofReal_im, Complex.add_re,
      map_mul, Complex.conj_I, Complex.neg_re, Complex.neg_im]
    linear_combination (-z.re) * h2
  · simp only [Complex.inner, Complex.mul_re, Complex.mul_im, Complex.conj_re, Complex.conj_im,
      Complex.I_re, Complex.I_im, Complex.ofReal_re, Complex.ofReal_im, Complex.add_im,
      map_mul, Complex.conj_I, Complex.neg_re, Complex.neg_im]
    linear_combination (-z.im) * h2

theorem inner_frame_d {d : ℂ} (hd : ‖d‖ = 1) (x y : ℝ) :
    ⟪d, (x : ℂ) * d + (y : ℂ) * (Complex.I * d)⟫_ℝ = x := by
  have h2 := re_sq_add_im_sq hd
  simp only [Complex.inner, Complex.mul_re, Complex.mul_im, Complex.conj_re, Complex.conj_im,
    Complex.I_re, Complex.I_im, Complex.ofReal_re, Complex.ofReal_im, Complex.add_re,
    Complex.add_im]
  linear_combination x * h2

theorem inner_frame_Id {d : ℂ} (hd : ‖d‖ = 1) (x y : ℝ) :
    ⟪Complex.I * d, (x : ℂ) * d + (y : ℂ) * (Complex.I * d)⟫_ℝ = y := by
  have h2 := re_sq_add_im_sq hd
  simp only [Complex.inner, Complex.mul_re, Complex.mul_im, Complex.conj_re, Complex.conj_im,
    Complex.I_re, Complex.I_im, Complex.ofReal_re, Complex.ofReal_im, Complex.add_re,
    Complex.add_im, map_mul, Complex.conj_I, Complex.neg_re, Complex.neg_im]
  linear_combination y * h2

/-- For a site, the value `u_s · U_a` does not depend on the anchor neighbour `a`. -/
theorem inner_U_eq_base (hG : IsCubicGirthFive G) (hA : IsAnchorSet G A) (u : V → ℂ)
    {U : V → ℂ} (hU : U ∈ Kspace G A u (Tset G A)) {s a : V} (hs : s ∉ A) (ha : a ∈ N G A s) :
    ⟪u s, U a⟫_ℝ = ⟪u s, U (baseAnchor G A s)⟫_ℝ := by
  have hne : (N G A s).Nonempty := ⟨a, ha⟩
  by_cases hT : InT G A s
  · have := hU.2 s (Finset.mem_filter.2 ⟨Finset.mem_univ _, hT⟩) a ha _ (baseAnchor_mem hne)
    rw [inner_sub_right, sub_eq_zero] at this
    exact this
  · have hd : (forestGraph G A).degree s = 2 := by
      have := hA.2.2 s
      have : ¬ (forestGraph G A).degree s ≤ 1 := fun h => hT ⟨hs, h⟩
      omega
    have hc := card_N_add_degree (A := A) hG hs
    rw [hd] at hc
    obtain ⟨b, hb⟩ := Finset.card_eq_one.1 (by omega : (N G A s).card = 1)
    have h1 : a = b := by rw [hb] at ha; exact Finset.mem_singleton.1 ha
    have h2 : baseAnchor G A s = b := by
      have := baseAnchor_mem hne; rw [hb] at this; exact Finset.mem_singleton.1 this
    rw [h1, h2]

/-- **Lemma 3.5**: every `U ∈ K` together with one tangential velocity `Y` per component
(prescribed at a site `r C` of each component `C` containing a site) is realised by a unique
flex. -/
theorem HexWalk.existsUnique_flex (hG : IsCubicGirthFive G) (hA : IsAnchorSet G A)
    (W : HexWalk G A) (φ : Phase G A) {U : V → ℂ}
    (hU : U ∈ Kspace G A (W.dir φ) (Tset G A))
    (r : (forestGraph G A).ConnectedComponent → V)
    (hr : ∀ C, (∃ s, s ∉ A ∧ comp G A s = C) → r C ∉ A ∧ comp G A (r C) = C)
    (Y : (forestGraph G A).ConnectedComponent → ℝ) :
    ∃! q, q ∈ flexSpace G (W.p0 φ) ∧ anchorPart A q = U ∧
      ∀ C, (∃ s, s ∉ A ∧ comp G A s = C) → ⟪Complex.I * W.dir φ (r C), q (r C)⟫_ℝ = Y C := by
  classical
  have hdn : ∀ s, s ∉ A → ‖W.dir φ s‖ = 1 := fun s hs => W.norm_dir φ hs
  -- the normal components
  let X : V → ℝ := fun s => ⟪W.dir φ s, U (baseAnchor G A s)⟫_ℝ
  have hX : ∀ s a, s ∉ A → a ∈ N G A s → ⟪W.dir φ s, U a⟫_ℝ = X s :=
    fun s a hs ha => inner_U_eq_base hG hA (W.dir φ) hU hs ha
  -- the increments of the tangential components
  let f : V → V → ℝ := fun s s' => -(W.sigma s s') * (X s + X s') / Real.sqrt 3
  have hf : ∀ a b, (forestGraph G A).Adj a b → f b a = -f a b := by
    intro a b h
    simp only [f, W.sigma_swap h]; ring
  have hpot : ∀ C : (forestGraph G A).ConnectedComponent, ∃ P : V → ℝ, P (r C) = 0 ∧
      ∀ a b, (forestGraph G A).Reachable (r C) a → (forestGraph G A).Adj a b →
        P b = P a + f a b :=
    fun C => IsAcyclic.exists_potential hA.2.1 f hf (r C)
  choose P hP0 hP using hpot
  let Yv : V → ℝ := fun s => Y (comp G A s) + P (comp G A s) s
  let q : V → ℂ := fun v =>
    if v ∈ A then U v else (X v : ℂ) * W.dir φ v + (Yv v : ℂ) * (Complex.I * W.dir φ v)
  have hqX : ∀ s, s ∉ A → ⟪W.dir φ s, q s⟫_ℝ = X s := by
    intro s hs; simp only [q, if_neg hs]; exact inner_frame_d (hdn s hs) _ _
  have hqY : ∀ s, s ∉ A → ⟪Complex.I * W.dir φ s, q s⟫_ℝ = Yv s := by
    intro s hs; simp only [q, if_neg hs]; exact inner_frame_Id (hdn s hs) _ _
  have hsqrt : Real.sqrt 3 ≠ 0 := ne_of_gt sqrt3_pos
  have hflex : q ∈ flexSpace G (W.p0 φ) := by
    rw [W.mem_flexSpace_iff hG hA φ q]
    refine ⟨fun s a hs ha hsa => ?_, fun s s' h => ?_⟩
    · rw [hqX s hs]
      simp only [q, if_pos ha]
      exact (hX s a hs (mem_N_iff.2 ⟨hsa, ha⟩)).symm
    · rw [hqX s h.2.1, hqX s' h.2.2, hqY s h.2.1, hqY s' h.2.2]
      have hc : comp G A s' = comp G A s := comp_eq_of_forest_adj h
      have hreach : (forestGraph G A).Reachable (r (comp G A s)) s := by
        have := (hr (comp G A s) ⟨s, h.2.1, rfl⟩).2
        exact reachable_of_comp_eq this
      have hPs := hP (comp G A s) s s' hreach h
      simp only [Yv, hc, hPs, f]
      have hσ := W.sigma_sq (s := s) (s' := s')
      field_simp
      linear_combination (-(X s + X s')) * hσ
  refine ⟨q, ⟨hflex, ?_, ?_⟩, ?_⟩
  · funext v
    by_cases hv : v ∈ A
    · simp [anchorPart, q, hv]
    · simp [anchorPart, hv, hU.1 v hv]
  · intro C hC
    obtain ⟨hrA, hrc⟩ := hr C hC
    rw [hqY _ hrA]
    simp only [Yv, hrc, hP0, add_zero]
  · -- uniqueness
    rintro q' ⟨hq', hU', hY'⟩
    have hδ : q' - q ∈ flexSpace G (W.p0 φ) := Submodule.sub_mem _ hq' hflex
    have hδ' := (W.mem_flexSpace_iff hG hA φ (q' - q)).1 hδ
    have hanch : ∀ a, a ∈ A → (q' - q) a = 0 := by
      intro a ha
      have h1 := congrFun hU' a
      simp only [anchorPart, if_pos ha] at h1
      simp [q, ha, h1]
    have hXδ : ∀ s, s ∉ A → ⟪W.dir φ s, (q' - q) s⟫_ℝ = 0 := by
      intro s hs
      obtain ⟨a, ha⟩ := IsAnchorSet.N_nonempty hG hA hs
      rw [mem_N_iff] at ha
      rw [hδ'.1 s a hs ha.2 ha.1, hanch a ha.2, inner_zero_right]
    have hYadj : ∀ s s', (forestGraph G A).Adj s s' →
        ⟪Complex.I * W.dir φ s, (q' - q) s⟫_ℝ = ⟪Complex.I * W.dir φ s', (q' - q) s'⟫_ℝ := by
      intro s s' h
      have h1 := hδ'.2 s s' h
      rw [hXδ s h.2.1, hXδ s' h.2.2, add_zero] at h1
      have hσ : W.sigma s s' * Real.sqrt 3 ≠ 0 := by
        apply mul_ne_zero _ hsqrt
        intro h0; have := W.sigma_sq (s := s) (s' := s'); rw [h0] at this; norm_num at this
      have := (mul_eq_zero.1 h1.symm).resolve_left hσ
      linarith
    have hYconst : ∀ s s', (forestGraph G A).Reachable s s' →
        ⟪Complex.I * W.dir φ s, (q' - q) s⟫_ℝ = ⟪Complex.I * W.dir φ s', (q' - q) s'⟫_ℝ := by
      intro s s' ⟨p⟩
      induction p with
      | nil => rfl
      | cons h _ ih => exact (hYadj _ _ h).trans ih
    funext v
    by_cases hv : v ∈ A
    · exact sub_eq_zero.1 (hanch v hv)
    · have hC := hr (comp G A v) ⟨v, hv, rfl⟩
      have hreach : (forestGraph G A).Reachable v (r (comp G A v)) :=
        reachable_of_comp_eq hC.2.symm
      have hYv : ⟪Complex.I * W.dir φ v, (q' - q) v⟫_ℝ = 0 := by
        rw [hYconst v _ hreach]
        have h1 := hY' (comp G A v) ⟨v, hv, rfl⟩
        rw [Pi.sub_apply, inner_sub_right, h1, hqY _ hC.1]
        simp only [Yv, hC.2, hP0, add_zero, sub_self]
      have := frame_decomp (hdn v hv) ((q' - q) v)
      rw [hXδ v hv, hYv] at this
      simp only [Complex.ofReal_zero, zero_mul, add_zero] at this
      exact sub_eq_zero.1 this

/-! ## The dimension count -/

theorem ker_rigidityMap (p : V → ℂ) : LinearMap.ker (rigidityMap G p) = flexSpace G p := by
  ext q
  rw [LinearMap.mem_ker]
  constructor
  · intro h u v huv
    have := congrFun h ⟨s(u, v), huv⟩
    simpa [rigidityMap, edgeRow] using this
  · intro h
    funext ⟨e, he⟩
    induction e using Sym2.ind with
    | _ u v => simpa [rigidityMap, edgeRow] using h u v he

theorem finrank_fun_complex : Module.finrank ℝ (V → ℂ) = 2 * Fintype.card V := by
  rw [Module.finrank_pi_fintype]
  simp only [Complex.finrank_real_complex, Finset.sum_const, Finset.card_univ, smul_eq_mul]
  ring

theorem isRegular_iff_finrank (p : V → ℂ) :
    IsRegular G p ↔ Module.finrank ℝ (flexSpace G p) + Fintype.card G.edgeSet =
      2 * Fintype.card V := by
  have h := LinearMap.finrank_range_add_finrank_ker (rigidityMap G p)
  rw [ker_rigidityMap, finrank_fun_complex] at h
  have hcod : Module.finrank ℝ (G.edgeSet → ℝ) = Fintype.card G.edgeSet :=
    Module.finrank_fintype_fun_eq_card ℝ
  constructor
  · intro hs
    have : LinearMap.range (rigidityMap G p) = ⊤ := LinearMap.range_eq_top.2 hs
    rw [this, finrank_top, hcod] at h
    omega
  · intro hd
    apply LinearMap.range_eq_top.1
    apply Submodule.eq_top_of_finrank_eq
    rw [hcod]; omega

/-- `2|E| = 3|V|`. -/
theorem two_card_edges (hG : IsCubicGirthFive G) :
    2 * Fintype.card G.edgeSet = 3 * Fintype.card V := by
  have := G.sum_degrees_eq_twice_card_edges
  rw [SimpleGraph.edgeFinset_card] at this
  simp only [hG.cubic, Finset.sum_const, Finset.card_univ, smul_eq_mul] at this
  omega

/-- The number of terminal rows: `ρ + |V| = 4|A|`. -/
theorem numRows_add_card (hG : IsCubicGirthFive G) (hA : IsAnchorSet G A) :
    numRows G A (Tset G A) + Fintype.card V = 4 * A.card := by
  classical
  -- `Σ_{s ∉ A} |N_s| = 3 |A|`
  have hsum : ∑ s ∈ Aᶜ, (N G A s).card = 3 * A.card := by
    have h1 : ∀ s, (N G A s).card = ∑ a ∈ A, if G.Adj s a then 1 else 0 := by
      intro s
      rw [← Finset.card_filter]
      congr 1
      ext a; simp [N, and_comm]
    simp only [h1]
    rw [Finset.sum_comm]
    have h2 : ∀ a ∈ A, (∑ s ∈ Aᶜ, if G.Adj s a then 1 else 0) = 3 := by
      intro a ha
      rw [← Finset.card_filter]
      have : Aᶜ.filter (fun s => G.Adj s a) = G.neighborFinset a := by
        ext s
        simp only [Finset.mem_filter, Finset.mem_compl, SimpleGraph.mem_neighborFinset]
        constructor
        · rintro ⟨_, h⟩; exact h.symm
        · intro h; exact ⟨hA.not_mem_of_adj ha h, h.symm⟩
      rw [this, SimpleGraph.card_neighborFinset_eq_degree, hG.cubic]
    rw [Finset.sum_congr rfl h2, Finset.sum_const, smul_eq_mul, mul_comm]
  -- sites outside `T` have one anchor neighbour
  have hrows : numRows G A (Tset G A) = ∑ s ∈ Aᶜ, ((N G A s).card - 1) := by
    rw [numRows]
    apply Finset.sum_subset
    · intro t ht
      exact Finset.mem_compl.2 (Finset.mem_filter.1 ht).2.1
    · intro s hs hsT
      have hsA : s ∉ A := Finset.mem_compl.1 hs
      have hT : ¬ InT G A s := fun h => hsT (Finset.mem_filter.2 ⟨Finset.mem_univ _, h⟩)
      have hd : (forestGraph G A).degree s = 2 := by
        have := hA.2.2 s
        have : ¬ (forestGraph G A).degree s ≤ 1 := fun h => hT ⟨hsA, h⟩
        omega
      have hc := card_N_add_degree (A := A) hG hsA
      omega
  have hpos : ∀ s ∈ Aᶜ, 1 ≤ (N G A s).card := by
    intro s hs
    exact Finset.card_pos.2 (IsAnchorSet.N_nonempty hG hA (Finset.mem_compl.1 hs))
  have hsplit : ∑ s ∈ Aᶜ, ((N G A s).card - 1) + Aᶜ.card = ∑ s ∈ Aᶜ, (N G A s).card := by
    rw [Finset.card_eq_sum_ones, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl (fun s hs => Nat.sub_add_cancel (hpos s hs))
  rw [Finset.card_compl] at hsplit
  have hAV : A.card ≤ Fintype.card V := Finset.card_le_univ A
  omega

/-- The sites of `T` have anchor neighbours. -/
theorem Tset_N_nonempty (hG : IsCubicGirthFive G) (hA : IsAnchorSet G A) :
    ∀ t ∈ Tset G A, (N G A t).Nonempty :=
  fun t ht => IsAnchorSet.N_nonempty hG hA (Finset.mem_filter.1 ht).2.1

/-- The components of `G - A` that contain a site. -/
abbrev SiteComp (G : SimpleGraph V) [DecidableRel G.Adj] (A : Finset V) :=
  {C : (forestGraph G A).ConnectedComponent // ∃ s, s ∉ A ∧ comp G A s = C}

/-- A root of every component. -/
noncomputable def compRoot (G : SimpleGraph V) [DecidableRel G.Adj] (A : Finset V)
    (C : (forestGraph G A).ConnectedComponent) : V :=
  open Classical in
  if h : ∃ s, s ∉ A ∧ comp G A s = C then h.choose else C.exists_rep.choose

theorem compRoot_spec (C : (forestGraph G A).ConnectedComponent)
    (h : ∃ s, s ∉ A ∧ comp G A s = C) :
    compRoot G A C ∉ A ∧ comp G A (compRoot G A C) = C := by
  rw [compRoot, dif_pos h]; exact h.choose_spec

/-- **Lemma 3.5**: the space of flexes is `K × ℝ^c`. -/
theorem HexWalk.finrank_flexSpace_p0 (hG : IsCubicGirthFive G) (hA : IsAnchorSet G A)
    (W : HexWalk G A) (φ : Phase G A) :
    Module.finrank ℝ (flexSpace G (W.p0 φ)) =
      Module.finrank ℝ (Kspace G A (W.dir φ) (Tset G A)) + Nat.card (SiteComp G A) := by
  classical
  haveI : Fintype (SiteComp G A) := Fintype.ofFinite _
  let r := compRoot G A
  let Φ : flexSpace G (W.p0 φ) →ₗ[ℝ] (Kspace G A (W.dir φ) (Tset G A)) × (SiteComp G A → ℝ) :=
    { toFun := fun q => (⟨anchorPart A q.1, W.anchorPart_mem_Kspace hG hA φ q.2⟩,
        fun C => ⟪Complex.I * W.dir φ (r C.1), q.1 (r C.1)⟫_ℝ)
      map_add' := by
        intro q q'
        ext v
        · simp only [Submodule.coe_add, Prod.fst_add, anchorPart, Pi.add_apply]
          split_ifs <;> simp
        · simp [inner_add_right]
      map_smul' := by
        intro c q
        ext v
        · simp only [Submodule.coe_smul, Prod.smul_fst, anchorPart, Pi.smul_apply,
            RingHom.id_apply]
          split_ifs <;> simp
        · simp
          ring }
  have hinj : Function.Injective Φ := by
    intro q q' hqq
    have h1 : anchorPart A q.1 = anchorPart A q'.1 := congrArg Subtype.val (congrArg Prod.fst hqq)
    have h2 := congrArg Prod.snd hqq
    let Yf : (forestGraph G A).ConnectedComponent → ℝ := fun C =>
      ⟪Complex.I * W.dir φ (r C), q.1 (r C)⟫_ℝ
    obtain ⟨q₀, _, huniq⟩ := W.existsUnique_flex hG hA φ (W.anchorPart_mem_Kspace hG hA φ q.2) r
      (fun C hC => compRoot_spec C hC) Yf
    have e1 := huniq q.1 ⟨q.2, rfl, fun C _ => rfl⟩
    have e2 := huniq q'.1 ⟨q'.2, h1.symm, fun C hC => by
      have := congrFun h2 ⟨C, hC⟩
      exact this.symm⟩
    exact Subtype.ext (e1.trans e2.symm)
  have hsurj : Function.Surjective Φ := by
    rintro ⟨⟨U, hU⟩, y⟩
    let Yf : (forestGraph G A).ConnectedComponent → ℝ := fun C =>
      if h : ∃ s, s ∉ A ∧ comp G A s = C then y ⟨C, h⟩ else 0
    obtain ⟨q, ⟨hq, hqU, hqY⟩, _⟩ := W.existsUnique_flex hG hA φ hU r
      (fun C hC => compRoot_spec C hC) Yf
    refine ⟨⟨q, hq⟩, ?_⟩
    ext1
    · exact Subtype.ext hqU
    · funext C
      have := hqY C.1 C.2
      simp only [Yf, dif_pos C.2] at this
      exact this
  have e := LinearEquiv.ofBijective Φ ⟨hinj, hsurj⟩
  rw [e.finrank_eq, Module.finrank_prod, Module.finrank_fintype_fun_eq_card,
    Nat.card_eq_fintype_card]

theorem card_siteComp :
    Nat.card (SiteComp G A) =
      {C : (forestGraph G A).ConnectedComponent | ∃ s ∉ A, comp G A s = C}.ncard :=
  Nat.card_coe_set_eq {C : (forestGraph G A).ConnectedComponent | ∃ s ∉ A, comp G A s = C}

/-- **Lemma 3.5**: the collapsed configuration is regular iff the terminal rows are
independent. -/
theorem HexWalk.isRegular_p0_iff (hG : IsCubicGirthFive G) (hA : IsAnchorSet G A)
    (W : HexWalk G A) (φ : Phase G A) :
    IsRegular G (W.p0 φ) ↔ RowsIndep G A (W.dir φ) (Tset G A) := by
  rw [isRegular_iff_finrank, W.finrank_flexSpace_p0 hG hA φ,
    rowsIndep_iff_finrank _ _ (fun t ht => (Finset.mem_filter.1 ht).2.1)
      (Tset_N_nonempty hG hA)]
  have h1 := two_card_edges hG
  have h2 := four_card_eq hG hA
  have h3 := numRows_add_card hG hA
  rw [← card_siteComp] at h2
  omega

end FaithfulUnitDistance
