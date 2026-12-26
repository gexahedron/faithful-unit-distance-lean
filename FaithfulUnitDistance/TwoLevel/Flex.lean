module

public import FaithfulUnitDistance.TwoLevel.Analytic

@[expose] public section

/-!
# Flexes of the two-level configuration (Lemma 5.2 of the paper)

**Lemma 5.2** (`tl:lem-flex`). Write `q_a = U_a` for `a ∈ A°`, `X_s = u_s · q_s`, `Y_s = J u_s · q_s`
for a site `s` outside the packets and `X_e = z_C · q_{t_e}`, `Y_e = J z_C · q_{t_e}` for a packet
site. Then `q` is a flex at `p₀` iff
* (i) the spoke equations (5) and the path equations (6) hold for the edges meeting no packet,
* (ii) `X_e = z_C · U_{r_e}`,
* (iii) `Y_e + κ_i X_e = η_i` for `i ∈ e`, where `η_i = (v_i · q_i) / sin θ_i`
(`mem_flexSpace_iff`). The anchor part of a flex lies in `K°` (`anchorPart_mem_Kcirc`), and a flex
is determined by, and can be prescribed through, `U ∈ K°`, one tangential velocity per component
outside the packets, one value `η_{i₀}` per packet and the numbers `J v_i · q_i`
(`existsUnique_flex`).

The last sentence of Lemma 5.2 (`p₀` is regular iff the rows of `K°` are independent) is not used
in this form: regularity of `p₀` for generic parameters (Proposition 5.5 (a)) is proved in
`FaithfulUnitDistance.TwoLevel.Transfer` by solving the rigidity system directly, from Lemma 5.3 and
the regularity of the collapsed configuration (Theorem 3.7).

## Deviations from the paper

* For the edges outside the packets the paper refers to the computation of Lemma 3.5. We do not
  use that computation for the existence and uniqueness of flexes: we apply the black-box statement
  of Lemma 3.5 (`HexWalk.existsUnique_flex`) to an auxiliary collapsed configuration whose packet
  sites have directions perpendicular to the velocities of their third anchors (`auxWalk`), and to
  the collapsed configuration itself. The positions of `A°` and of the sites outside the packets
  are the same in both configurations.
* The tangential velocities are prescribed at a chosen site `r P` of every component `P` outside
  the packets, as in `HexWalk.existsUnique_flex`; the values `η_{i₀}` at a chosen corner `i₀ C` of
  every packet.
-/

set_option linter.unusedSectionVars false

namespace FaithfulUnitDistance

namespace TwoLevel

open SimpleGraph Finset Complex
open scoped InnerProductSpace ComplexConjugate

/-! ### Unit vectors in `ℂ` -/

section Unit

theorem normSq_unit {z : ℂ} (hz : ‖z‖ = 1) : z.re * z.re + z.im * z.im = 1 := by
  have h := Complex.normSq_eq_norm_sq z
  rw [hz, Complex.normSq_apply] at h
  linarith

theorem inner_I_mul_self (z : ℂ) : ⟪I * z, z⟫_ℝ = 0 := by
  rw [inner_eq]
  simp only [Complex.mul_re, Complex.mul_im, Complex.I_re, Complex.I_im]
  ring

theorem inner_unit_self {z : ℂ} (hz : ‖z‖ = 1) : ⟪z, z⟫_ℝ = 1 := by
  rw [real_inner_self_eq_norm_sq, hz]
  norm_num

theorem inner_combo {z : ℂ} (hz : ‖z‖ = 1) (X Y : ℝ) :
    ⟪z, ↑X * z + ↑Y * (I * z)⟫_ℝ = X ∧ ⟪I * z, ↑X * z + ↑Y * (I * z)⟫_ℝ = Y := by
  have hn := normSq_unit hz
  constructor
  · rw [inner_eq]
    simp only [Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im, Complex.ofReal_re,
      Complex.ofReal_im, Complex.I_re, Complex.I_im]
    linear_combination X * hn
  · rw [inner_eq]
    simp only [Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im, Complex.ofReal_re,
      Complex.ofReal_im, Complex.I_re, Complex.I_im]
    linear_combination Y * hn

theorem eq_zero_of_inner_unit {z w : ℂ} (hz : ‖z‖ = 1) (h1 : ⟪z, w⟫_ℝ = 0)
    (h2 : ⟪I * z, w⟫_ℝ = 0) : w = 0 := by
  have hn := normSq_unit hz
  rw [inner_eq] at h1 h2
  simp only [Complex.mul_re, Complex.mul_im, Complex.I_re, Complex.I_im] at h2
  apply Complex.ext
  · simp only [Complex.zero_re]
    linear_combination z.re * h1 - z.im * h2 - w.re * hn
  · simp only [Complex.zero_im]
    linear_combination z.im * h1 + z.re * h2 - w.im * hn

theorem inner_exp_mul (θ : ℝ) (z w : ℂ) :
    ⟪exp (↑θ * I) * z, w⟫_ℝ = Real.cos θ * ⟪z, w⟫_ℝ + Real.sin θ * ⟪I * z, w⟫_ℝ := by
  simp only [inner_eq, Complex.mul_re, Complex.mul_im, Complex.exp_ofReal_mul_I_re,
    Complex.exp_ofReal_mul_I_im, Complex.I_re, Complex.I_im]
  ring

/-- A unit vector perpendicular to `w`. -/
noncomputable def perpUnit (w : ℂ) : ℂ := if w = 0 then 1 else ↑(‖w‖⁻¹) * (I * w)

theorem norm_perpUnit (w : ℂ) : ‖perpUnit w‖ = 1 := by
  unfold perpUnit
  split_ifs with h
  · simp
  · rw [norm_mul, norm_mul, Complex.norm_I, Complex.norm_real, Real.norm_eq_abs,
      abs_inv, abs_norm, one_mul, inv_mul_cancel₀ (norm_ne_zero_iff.mpr h)]

theorem inner_perpUnit (w : ℂ) : ⟪perpUnit w, w⟫_ℝ = 0 := by
  unfold perpUnit
  split_ifs with h
  · rw [h, inner_zero_right]
  · rw [inner_eq]
    simp only [Complex.mul_re, Complex.mul_im, Complex.I_re, Complex.I_im, Complex.ofReal_re,
      Complex.ofReal_im]
    ring

end Unit

/-! ### The path equations -/

section Path

theorem omega_re : ω.re = 1 / 2 := by
  rw [ω, Complex.exp_ofReal_mul_I_re, Real.cos_pi_div_three]

theorem omega_im : ω.im = Real.sqrt 3 / 2 := by
  rw [ω, Complex.exp_ofReal_mul_I_im, Real.sin_pi_div_three]

/-- The computation of Lemma 3.5 for consecutive sites. -/
theorem path_identity (a b q q' : ℂ) (σ : ℝ) (hσ : σ = 1 ∨ σ = -1)
    (hbre : b.re = a.re / 2 - σ * Real.sqrt 3 / 2 * a.im)
    (hbim : b.im = a.im / 2 + σ * Real.sqrt 3 / 2 * a.re) :
    ⟪a - b, q - q'⟫_ℝ = 1 / 2 * (⟪a, q⟫_ℝ + ⟪b, q'⟫_ℝ) -
      σ * Real.sqrt 3 / 2 * (⟪I * a, q⟫_ℝ - ⟪I * b, q'⟫_ℝ) := by
  simp only [inner_eq, Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im,
    Complex.I_re, Complex.I_im]
  rw [hbre, hbim]
  have h3 : Real.sqrt 3 * Real.sqrt 3 = 3 := Real.mul_self_sqrt (by norm_num)
  rcases hσ with rfl | rfl
  · linear_combination (a.re * q'.re + a.im * q'.im) / 4 * h3
  · linear_combination (a.re * q'.re + a.im * q'.im) / 4 * h3

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
  {A : Finset V}

/-- One step of a hexagon walk: `u_{s'} = Rot(σ 60°) u_s`. -/
theorem dir_step (W : HexWalk G A) (φ : Phase G A) {s s' : V} (h : (forestGraph G A).Adj s s') :
    (W.sigma s s' = 1 ∨ W.sigma s s' = -1) ∧
      (W.dir φ s').re = (W.dir φ s).re / 2 - W.sigma s s' * Real.sqrt 3 / 2 * (W.dir φ s).im ∧
      (W.dir φ s').im = (W.dir φ s).im / 2 + W.sigma s s' * Real.sqrt 3 / 2 * (W.dir φ s).re := by
  have hc : comp G A s' = comp G A s := (comp_eq_of_adj h).symm
  have hs : s ∉ A := h.2.1
  have hne : W.u s ≠ 0 := by
    intro h0
    have := W.norm_u s hs
    rw [h0, norm_zero] at this
    exact zero_ne_one this
  rcases W.step s s' h with h1 | h1
  · have hσ : W.sigma s s' = 1 := by
      unfold HexWalk.sigma
      rw [if_pos h1]
    have hd : W.dir φ s' = W.dir φ s * ω := by
      simp only [HexWalk.dir, hc, h1]
      ring
    refine ⟨Or.inl hσ, ?_, ?_⟩
    · rw [hd, hσ, Complex.mul_re, omega_re, omega_im]
      ring
    · rw [hd, hσ, Complex.mul_im, omega_re, omega_im]
      ring
  · have hσ : W.sigma s s' = -1 := by
      have hne' : ¬ W.u s' = W.u s * ω := by
        rw [h1]
        intro h2
        have h3 := mul_left_cancel₀ hne h2
        have him := congrArg Complex.im h3
        rw [Complex.conj_im, omega_im] at him
        have : (0 : ℝ) < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
        linarith
      unfold HexWalk.sigma
      rw [if_neg hne']
    have hd : W.dir φ s' = W.dir φ s * conj ω := by
      simp only [HexWalk.dir, hc, h1]
      ring
    refine ⟨Or.inr hσ, ?_, ?_⟩
    · rw [hd, hσ, Complex.mul_re, Complex.conj_re, Complex.conj_im, omega_re, omega_im]
      ring
    · rw [hd, hσ, Complex.mul_im, Complex.conj_re, Complex.conj_im, omega_re, omega_im]
      ring

end Path

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
  {A : Finset V}

theorem mem_flexSpace' {p q : V → ℂ} :
    q ∈ flexSpace G p ↔ ∀ u v, G.Adj u v → ⟪p u - p v, q u - q v⟫_ℝ = 0 := Iff.rfl

/-! ### The edges of `p₀` -/

section Edges

variable (W : HexWalk G A) (x : Param G A → ℝ)

theorem edge_forest {s s' : V} (h : (forestGraph G A).Adj s s') (hs : IsOutside G A s)
    (hs' : IsOutside G A s') (q : V → ℂ) :
    ⟪p0 W x s - p0 W x s', q s - q s'⟫_ℝ =
      1 / 2 * (⟪W.dir (phase x) s, q s⟫_ℝ + ⟪W.dir (phase x) s', q s'⟫_ℝ) -
        W.sigma s s' * Real.sqrt 3 / 2 *
          (⟪I * W.dir (phase x) s, q s⟫_ℝ - ⟪I * W.dir (phase x) s', q s'⟫_ℝ) := by
  rw [p0_of_isOutside W x hs, p0_of_isOutside W x hs']
  obtain ⟨hσ, hre, him⟩ := dir_step W (phase x) h
  exact path_identity _ _ _ _ _ hσ hre him

/-- The direction of the packet of a corner equals that of its adjacent sites. -/
theorem zOf_corner_eq (hG : IsCubicGirthFive G) (hA : IsMinimumSet G A) {i t : V}
    (hi : IsCorner G A i) (hit : G.Adj i t) : zOf x i = zOf x t ∧ IsPacketSite G A t := by
  obtain ⟨C, hC⟩ := hi.exists_pk
  have ht := C.isSiteOf_of_adj hG hC hit
  exact ⟨(zOf_eq_of_mem hG hA x hC).trans (zOf_eq_of_isSiteOf hG hA x ht).symm,
    isPacketSite_of_isSiteOf ht⟩

/-- The edge between a corner and a site of its packet. -/
theorem edge_corner (hG : IsCubicGirthFive G) (hA : IsMinimumSet G A) {i t : V}
    (hi : IsCorner G A i) (hit : G.Adj i t) (q : V → ℂ) :
    ⟪p0 W x i - p0 W x t, q i - q t⟫_ℝ = ⟪vvec x i, q i⟫_ℝ -
      (Real.cos (shape x i) * ⟪zOf x t, q t⟫_ℝ + Real.sin (shape x i) * ⟪I * zOf x t, q t⟫_ℝ) := by
  obtain ⟨hz, ht⟩ := zOf_corner_eq x hG hA hi hit
  rw [p0_of_isCorner W x hi, p0_of_isPacketSite W x ht, hz, add_sub_cancel_left, inner_sub_right]
  congr 1
  rw [vvec, inner_exp_mul, hz]

end Edges

/-! ### Lemma 5.2 (i)–(iii) -/

theorem kappa_mul_sin {x : Param G A → ℝ} {i : V} (h : Real.sin (shape x i) ≠ 0) :
    kappa x i * Real.sin (shape x i) = Real.cos (shape x i) := by
  rw [kappa, Real.cot_eq_cos_div_sin, div_mul_cancel₀ _ h]

/-- **Lemma 5.2** (i)–(iii). -/
theorem mem_flexSpace_iff (hG : IsCubicGirthFive G) (hA : IsMinimumSet G A) (W : HexWalk G A)
    (x : Param G A → ℝ) (hx : SinNe x) (q : V → ℂ) :
    q ∈ flexSpace G (p0 W x) ↔
      ((∀ s a, IsOutside G A s → a ∈ A → G.Adj s a →
          ⟪W.dir (phase x) s, q s⟫_ℝ = ⟪W.dir (phase x) s, q a⟫_ℝ) ∧
        ∀ s s', (forestGraph G A).Adj s s' →
          ⟪W.dir (phase x) s, q s⟫_ℝ + ⟪W.dir (phase x) s', q s'⟫_ℝ =
            W.sigma s s' * Real.sqrt 3 *
              (⟪I * W.dir (phase x) s, q s⟫_ℝ - ⟪I * W.dir (phase x) s', q s'⟫_ℝ)) ∧
      (∀ t, IsPacketSite G A t → ⟪zOf x t, q t⟫_ℝ = ⟪zOf x t, q (third G A t)⟫_ℝ) ∧
      (∀ t i, IsPacketSite G A t → IsCorner G A i → G.Adj i t →
        ⟪I * zOf x t, q t⟫_ℝ + kappa x i * ⟪zOf x t, q t⟫_ℝ =
          ⟪vvec x i, q i⟫_ℝ / Real.sin (shape x i)) := by
  have hout : ∀ {s s'}, (forestGraph G A).Adj s s' → IsOutside G A s ∧ IsOutside G A s' := by
    intro s s' h
    exact ⟨⟨h.2.1, fun hp => h.2.2 (hp.isIsolate.mem_of_adj h.1)⟩,
      ⟨h.2.2, fun hp => h.2.1 (hp.isIsolate.mem_of_adj h.1.symm)⟩⟩
  constructor
  · intro hq
    rw [mem_flexSpace'] at hq
    refine ⟨⟨fun s a hs ha hsa => ?_, fun s s' h => ?_⟩, fun t ht => ?_, fun t i ht hi hit => ?_⟩
    · have haA : a ∈ Acirc G A := by
        rcases anchor_adj_cases hG hA ha hsa.symm with ⟨C, -, h2⟩ | ⟨-, h2, -⟩ | ⟨h1, -⟩
        · exact absurd (isPacketSite_of_isSiteOf h2) hs.2
        · exact absurd h2 hs.2
        · exact h1
      have := hq s a hsa
      rw [p0_of_isOutside W x hs, p0_of_mem_Acirc W x haA, sub_zero, inner_sub_right] at this
      linarith
    · have := hq s s' h.1
      rw [edge_forest W x h (hout h).1 (hout h).2] at this
      linarith
    · obtain ⟨C, hC⟩ := ht.exists_pk
      have := hq t (third G A t) (adj_third hG hA hC).symm
      rw [p0_of_isPacketSite W x ht, p0_of_mem_Acirc W x (third_mem_Acirc hG hA hC), sub_zero,
        inner_sub_right] at this
      linarith
    · have := hq i t hit
      rw [edge_corner W x hG hA hi hit] at this
      have hs := hx i hi
      rw [eq_div_iff hs, add_mul, mul_assoc, mul_comm (⟪zOf x t, q t⟫_ℝ), ← mul_assoc,
        kappa_mul_sin hs]
      linarith
  · rintro ⟨⟨hsp, hpath⟩, hii, hiii⟩
    rw [mem_flexSpace']
    intro u v huv
    rcases adj_cases hG hA huv with ⟨hf, hu, hv⟩ | ⟨hu, hv⟩ | ⟨hu, hv⟩ | ⟨hu, rfl⟩ |
        ⟨rfl, hv⟩ | ⟨C, hu, hv⟩ | ⟨C, hu, hv⟩
    · rw [edge_forest W x hf hu hv]
      have := hpath u v hf
      linarith
    · rw [p0_of_isOutside W x hu, p0_of_mem_Acirc W x hv, sub_zero, inner_sub_right,
        hsp u v hu (Acirc_subset hv) huv, sub_self]
    · rw [p0_of_mem_Acirc W x hu, p0_of_isOutside W x hv, zero_sub, inner_neg_left,
        inner_sub_right, hsp v u hv (Acirc_subset hu) huv.symm, sub_self, neg_zero]
    · obtain ⟨C, hC⟩ := hu.exists_pk
      rw [p0_of_isPacketSite W x hu, p0_of_mem_Acirc W x (third_mem_Acirc hG hA hC), sub_zero,
        inner_sub_right, hii u hu, sub_self]
    · obtain ⟨C, hC⟩ := hv.exists_pk
      rw [p0_of_mem_Acirc W x (third_mem_Acirc hG hA hC), p0_of_isPacketSite W x hv, zero_sub,
        inner_neg_left, inner_sub_right, hii v hv, sub_self, neg_zero]
    · have hi : IsCorner G A u := isCorner_of_mem hu
      rw [edge_corner W x hG hA hi huv]
      have h3 := hiii v u (isPacketSite_of_isSiteOf hv) hi huv
      have hs := hx u hi
      rw [eq_div_iff hs, add_mul, mul_assoc, mul_comm (⟪zOf x v, q v⟫_ℝ), ← mul_assoc,
        kappa_mul_sin hs] at h3
      linarith
    · have hi : IsCorner G A v := isCorner_of_mem hv
      have h1 : ⟪p0 W x u - p0 W x v, q u - q v⟫_ℝ = ⟪p0 W x v - p0 W x u, q v - q u⟫_ℝ := by
        rw [← neg_sub (p0 W x v), ← neg_sub (q v), inner_neg_neg]
      rw [h1, edge_corner W x hG hA hi huv.symm]
      have h3 := hiii u v (isPacketSite_of_isSiteOf hu) hi huv.symm
      have hs := hx v hi
      rw [eq_div_iff hs, add_mul, mul_assoc, mul_comm (⟪zOf x u, q u⟫_ℝ), ← mul_assoc,
        kappa_mul_sin hs] at h3
      linarith

/-! ### The anchor part of a flex -/

/-- **Lemma 5.2**: the anchor velocities of a flex form an element of `K°`. -/
theorem anchorPart_mem_Kcirc (hG : IsCubicGirthFive G) (hA : IsMinimumSet G A)
    (W : HexWalk G A) (x : Param G A → ℝ) (hx : SinNe x) {q : V → ℂ}
    (hq : q ∈ flexSpace G (p0 W x)) : anchorPart (Acirc G A) q ∈ Kcirc W x := by
  obtain ⟨⟨hsp, -⟩, hii, hiii⟩ := (mem_flexSpace_iff hG hA W x hx q).mp hq
  refine ⟨⟨fun v hv => by simp [anchorPart, hv], fun t ht a ha b hb => ?_⟩, fun C => ?_⟩
  · have hta := mem_N.mp ha
    have htb := mem_N.mp hb
    have hto : IsOutside G A t := ⟨Tcirc.notMem_anchor ht, Tcirc.not_isPacketSite ht⟩
    simp only [anchorPart, if_pos hta.2, if_pos htb.2]
    rw [inner_sub_right, ← hsp t a hto (Acirc_subset hta.2) hta.1,
      ← hsp t b hto (Acirc_subset htb.2) htb.1, sub_self]
  · refine ⟨fun i => ⟪vvec x i, q i⟫_ℝ / Real.sin (shape x i), fun i hi j hj hij => ?_⟩
    have hs := C.isSiteOf_site hi hj hij
    have hp := isPacketSite_of_isSiteOf hs
    have h1 := hiii _ i hp (isCorner_of_mem hi) (C.site_adj hi hj hij).1
    have h2 := hiii _ j hp (isCorner_of_mem hj) (C.site_adj hi hj hij).2
    have hX : Xc x (anchorPart (Acirc G A) q) (site G i j) = ⟪zOf x (site G i j), q (site G i j)⟫_ℝ := by
      rw [Xc, hii _ hp]
      simp only [anchorPart, if_pos (third_mem_Acirc hG hA hs)]
    rw [hX]
    linarith

/-! ### An auxiliary collapsed configuration -/

section Aux

open scoped Classical in
/-- The walk `W` with the directions of the packet sites replaced by `n`, at the phases `φ`. -/
noncomputable def auxWalk (W : HexWalk G A) (φ : Phase G A) (n : V → ℂ)
    (hn : ∀ t, ‖n t‖ = 1) : HexWalk G A where
  u s := if IsPacketSite G A s then conj (exp (↑(φ (comp G A s)) * I)) * n s else W.u s
  norm_u s hs := by
    split_ifs
    · rw [norm_mul, Complex.norm_conj, Complex.norm_exp_ofReal_mul_I, hn, one_mul]
    · exact W.norm_u s hs
  step s s' h := by
    have h1 : ¬ IsPacketSite G A s := fun hp => h.2.2 (hp.isIsolate.mem_of_adj h.1)
    have h2 : ¬ IsPacketSite G A s' := fun hp => h.2.1 (hp.isIsolate.mem_of_adj h.1.symm)
    simp only [h1, h2, if_false]
    exact W.step s s' h

theorem auxWalk_dir_of_isPacketSite (W : HexWalk G A) (φ : Phase G A) (n : V → ℂ)
    (hn : ∀ t, ‖n t‖ = 1) {t : V} (ht : IsPacketSite G A t) :
    (auxWalk W φ n hn).dir φ t = n t := by
  simp only [HexWalk.dir, auxWalk, if_pos ht]
  rw [← mul_assoc, Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.norm_exp_ofReal_mul_I]
  simp

theorem auxWalk_dir_of_not (W : HexWalk G A) (φ : Phase G A) (n : V → ℂ)
    (hn : ∀ t, ‖n t‖ = 1) {t : V} (ht : ¬ IsPacketSite G A t) :
    (auxWalk W φ n hn).dir φ t = W.dir φ t := by
  simp only [HexWalk.dir, auxWalk, if_neg ht]

end Aux

/-- An edge of `G` whose ends are in `A°` or sites outside the packets. -/
def IsOutVertex (G : SimpleGraph V) [DecidableRel G.Adj] (A : Finset V) (v : V) : Prop :=
  v ∈ Acirc G A ∨ IsOutside G A v

theorem IsOutVertex.not_isCorner {v : V} (h : IsOutVertex G A v) : ¬ IsCorner G A v := by
  rcases h with h | h
  · exact (mem_Acirc.mp h).2
  · exact fun hc => h.1 hc.mem

theorem IsOutVertex.not_isPacketSite {v : V} (h : IsOutVertex G A v) : ¬ IsPacketSite G A v := by
  rcases h with h | h
  · exact fun hp => hp.notMem_anchor (Acirc_subset h)
  · exact h.2

theorem collapsed_p0_eq (W W' : HexWalk G A) (x : Param G A → ℝ)
    (hW' : ∀ s, IsOutside G A s → W'.dir (phase x) s = W.dir (phase x) s) {v : V}
    (hv : IsOutVertex G A v) : W'.p0 (phase x) v = p0 W x v := by
  rcases hv with hv | hv
  · rw [collapsed_p0_of_mem W' (Acirc_subset hv), p0_of_mem_Acirc W x hv]
  · rw [collapsed_p0_of_not_mem W' hv.1, p0_of_isOutside W x hv, hW' v hv]

/-- Roots for all components, extending roots `r` given for the components outside the packets. -/
noncomputable def rootExt (G : SimpleGraph V) [DecidableRel G.Adj] (A : Finset V)
    (r : (forestGraph G A).ConnectedComponent → V) (P : (forestGraph G A).ConnectedComponent) : V :=
  by
  classical
  exact if ∃ s, IsOutside G A s ∧ comp G A s = P then r P
    else if h' : ∃ s, s ∉ A ∧ comp G A s = P then h'.choose else r P

theorem rootExt_spec (r : (forestGraph G A).ConnectedComponent → V)
    (hr : ∀ P, (∃ s, IsOutside G A s ∧ comp G A s = P) → IsOutside G A (r P) ∧ comp G A (r P) = P)
    (P : (forestGraph G A).ConnectedComponent) (hP : ∃ s, s ∉ A ∧ comp G A s = P) :
    rootExt G A r P ∉ A ∧ comp G A (rootExt G A r P) = P := by
  classical
  unfold rootExt
  by_cases h : ∃ s, IsOutside G A s ∧ comp G A s = P
  · simp only [if_pos h]
    exact ⟨(hr P h).1.1, (hr P h).2⟩
  · simp only [if_neg h, dif_pos hP]
    exact hP.choose_spec

theorem rootExt_of_outside (r : (forestGraph G A).ConnectedComponent → V)
    (P : (forestGraph G A).ConnectedComponent) (h : ∃ s, IsOutside G A s ∧ comp G A s = P) :
    rootExt G A r P = r P := by
  classical
  unfold rootExt
  simp only [if_pos h]

/-- A component that contains a site but no site outside the packets consists of a packet site. -/
theorem isPacketSite_of_not_outside {P : (forestGraph G A).ConnectedComponent} {s : V}
    (hs : s ∉ A) (hsP : comp G A s = P) (h : ¬ ∃ s, IsOutside G A s ∧ comp G A s = P) :
    IsPacketSite G A s := by
  by_contra hp
  exact h ⟨s, ⟨hs, hp⟩, hsP⟩

/-- **Outside extension.** Every `U ∈ K(T°)` and every choice of tangential velocities at the roots
of the components outside the packets extend to a vector satisfying the edge equations of `p₀` at
all edges meeting no packet. -/
theorem exists_outside_flex (hG : IsCubicGirthFive G) (hA : IsMinimumSet G A) (W : HexWalk G A)
    (x : Param G A → ℝ) {U : V → ℂ} (hU : U ∈ KT W x)
    (r : (forestGraph G A).ConnectedComponent → V)
    (hr : ∀ P, (∃ s, IsOutside G A s ∧ comp G A s = P) → IsOutside G A (r P) ∧ comp G A (r P) = P)
    (Y : (forestGraph G A).ConnectedComponent → ℝ) :
    ∃ q : V → ℂ, (∀ u v, G.Adj u v → IsOutVertex G A u → IsOutVertex G A v →
        ⟪p0 W x u - p0 W x v, q u - q v⟫_ℝ = 0) ∧ (∀ a ∈ Acirc G A, q a = U a) ∧
      ∀ P, (∃ s, IsOutside G A s ∧ comp G A s = P) →
        ⟪I * W.dir (phase x) (r P), q (r P)⟫_ℝ = Y P := by
  classical
  set n : V → ℂ := fun t => perpUnit (U (third G A t)) with hn_def
  have hn : ∀ t, ‖n t‖ = 1 := fun t => norm_perpUnit _
  set W' := auxWalk W (phase x) n hn with hW'_def
  have hW' : ∀ s, IsOutside G A s → W'.dir (phase x) s = W.dir (phase x) s :=
    fun s hs => auxWalk_dir_of_not W (phase x) n hn hs.2
  have hU' : U ∈ Kspace G A (W'.dir (phase x)) (Tset G A) := by
    refine ⟨fun v hv => hU.1 v fun h => hv (Acirc_subset h), fun t ht a ha b hb => ?_⟩
    by_cases hp : IsPacketSite G A t
    · rw [auxWalk_dir_of_isPacketSite W (phase x) n hn hp]
      have hzero : ∀ c ∈ N G A t, ⟪n t, U c⟫_ℝ = 0 := by
        intro c hc
        have hc' := mem_N.mp hc
        rcases anchor_adj_cases hG hA hc'.2 hc'.1.symm with ⟨C, hcC, -⟩ | ⟨-, -, h3⟩ |
            ⟨-, h3⟩
        · have : U c = 0 := hU.1 c fun h => (mem_Acirc.mp h).2 (isCorner_of_mem hcC)
          rw [this, inner_zero_right]
        · rw [h3]
          exact inner_perpUnit _
        · exact absurd hp h3.2
      rw [inner_sub_right, hzero a ha, hzero b hb, sub_self]
    · have ht' : t ∈ Tcirc G A := mem_Tcirc.mpr ⟨(by
        classical
        simpa [Tset] using ht), hp⟩
      rw [auxWalk_dir_of_not W (phase x) n hn hp]
      rw [← N_Acirc hG hp] at ha hb
      exact hU.2 t ht' a ha b hb
  obtain ⟨q', ⟨hq'flex, hq'U, hq'Y⟩, -⟩ := W'.existsUnique_flex hG hA.1 (phase x) hU'
    (rootExt G A r) (rootExt_spec r hr) Y
  refine ⟨q', fun u v huv hu hv => ?_, fun a ha => ?_, fun P hP => ?_⟩
  · have := hq'flex u v huv
    rwa [collapsed_p0_eq W W' x hW' hu, collapsed_p0_eq W W' x hW' hv] at this
  · have := congrFun hq'U a
    simpa [anchorPart, Acirc_subset ha] using this
  · have h1 := hq'Y P ⟨r P, (hr P hP).1.1, (hr P hP).2⟩
    rwa [rootExt_of_outside r P hP, hW' _ (hr P hP).1] at h1

/-! ### Existence and uniqueness of flexes from the data of Lemma 5.2 -/

/-- Some corner adjacent to `t`. -/
noncomputable def corner1 (G : SimpleGraph V) [DecidableRel G.Adj] (A : Finset V) (t : V) : V := by
  classical
  exact if h : ∃ i, IsCorner G A i ∧ G.Adj i t then h.choose else t

theorem corner1_spec {t : V} (ht : IsPacketSite G A t) :
    IsCorner G A (corner1 G A t) ∧ G.Adj (corner1 G A t) t := by
  classical
  obtain ⟨C, ⟨i, hi, -, -, -, hit, -⟩⟩ := ht.exists_pk
  have h : ∃ i, IsCorner G A i ∧ G.Adj i t := ⟨i, isCorner_of_mem hi, hit⟩
  unfold corner1
  rw [dif_pos h]
  exact h.choose_spec

/-- A flex with vanishing data is zero. -/
theorem flex_eq_zero (hG : IsCubicGirthFive G) (hA : IsMinimumSet G A) (W : HexWalk G A)
    (x : Param G A → ℝ) (hx : SinNe x) {D : V → ℂ} (hD : D ∈ flexSpace G (p0 W x))
    (hDU : anchorPart (Acirc G A) D = 0)
    (r : (forestGraph G A).ConnectedComponent → V)
    (hr : ∀ P, (∃ s, IsOutside G A s ∧ comp G A s = P) → IsOutside G A (r P) ∧ comp G A (r P) = P)
    (hY : ∀ P, (∃ s, IsOutside G A s ∧ comp G A s = P) →
      ⟪I * W.dir (phase x) (r P), D (r P)⟫_ℝ = 0)
    (i₀ : Pk G A → V) (hi₀ : ∀ C, i₀ C ∈ C.1)
    (hη : ∀ C, ⟪vvec x (i₀ C), D (i₀ C)⟫_ℝ / Real.sin (shape x (i₀ C)) = 0)
    (hw : ∀ i, IsCorner G A i → ⟪I * vvec x i, D i⟫_ℝ = 0) : D = 0 := by
  classical
  have hDA : ∀ a ∈ Acirc G A, D a = 0 := fun a ha => by
    have := congrFun hDU a
    simpa [anchorPart, ha] using this
  rw [mem_flexSpace'] at hD
  -- the part outside the packets
  set D' : V → ℂ := fun v => if IsCorner G A v ∨ IsPacketSite G A v then 0 else D v with hD'
  have hD'out : ∀ v, IsOutVertex G A v → D' v = D v := fun v hv => by
    simp [hD', hv.not_isCorner, hv.not_isPacketSite]
  have hD'flex : D' ∈ flexSpace G (W.p0 (phase x)) := by
    rw [mem_flexSpace']
    intro u v huv
    have hW : ∀ s, IsOutside G A s → W.dir (phase x) s = W.dir (phase x) s := fun _ _ => rfl
    rcases adj_cases hG hA huv with ⟨-, hu, hv⟩ | ⟨hu, hv⟩ | ⟨hu, hv⟩ | ⟨hu, rfl⟩ |
        ⟨rfl, hv⟩ | ⟨C, hu, hv⟩ | ⟨C, hu, hv⟩
    · rw [collapsed_p0_eq W W x hW (Or.inr hu), collapsed_p0_eq W W x hW (Or.inr hv),
        hD'out u (Or.inr hu), hD'out v (Or.inr hv)]
      exact hD u v huv
    · rw [collapsed_p0_eq W W x hW (Or.inr hu), collapsed_p0_eq W W x hW (Or.inl hv),
        hD'out u (Or.inr hu), hD'out v (Or.inl hv)]
      exact hD u v huv
    · rw [collapsed_p0_eq W W x hW (Or.inl hu), collapsed_p0_eq W W x hW (Or.inr hv),
        hD'out u (Or.inl hu), hD'out v (Or.inr hv)]
      exact hD u v huv
    · obtain ⟨C, hC⟩ := hu.exists_pk
      have h1 : D' u = 0 := by simp [hD', hu]
      rw [h1, hD'out _ (Or.inl (third_mem_Acirc hG hA hC)), hDA _ (third_mem_Acirc hG hA hC),
        sub_zero, inner_zero_right]
    · obtain ⟨C, hC⟩ := hv.exists_pk
      have h1 : D' v = 0 := by simp [hD', hv]
      rw [h1, hD'out _ (Or.inl (third_mem_Acirc hG hA hC)), hDA _ (third_mem_Acirc hG hA hC),
        sub_zero, inner_zero_right]
    · have h1 : D' u = 0 := by simp [hD', isCorner_of_mem hu]
      have h2 : D' v = 0 := by simp [hD', isPacketSite_of_isSiteOf hv]
      rw [h1, h2, sub_zero, inner_zero_right]
    · have h1 : D' u = 0 := by simp [hD', isPacketSite_of_isSiteOf hu]
      have h2 : D' v = 0 := by simp [hD', isCorner_of_mem hv]
      rw [h1, h2, sub_zero, inner_zero_right]
  have hD'A : anchorPart A D' = 0 := by
    funext v
    by_cases hv : v ∈ A
    · by_cases hc : IsCorner G A v
      · simp [anchorPart, hv, hD', hc]
      · have hvA : v ∈ Acirc G A := mem_Acirc.mpr ⟨hv, hc⟩
        simp only [anchorPart, if_pos hv, Pi.zero_apply]
        rw [hD'out v (Or.inl hvA), hDA v hvA]
    · simp [anchorPart, hv]
  have hD'Y : ∀ P, (∃ s, s ∉ A ∧ comp G A s = P) →
      ⟪I * W.dir (phase x) (rootExt G A r P), D' (rootExt G A r P)⟫_ℝ = 0 := by
    intro P hP
    by_cases h : ∃ s, IsOutside G A s ∧ comp G A s = P
    · rw [rootExt_of_outside r P h, hD'out _ (Or.inr (hr P h).1)]
      exact hY P h
    · obtain ⟨h1, h2⟩ := rootExt_spec r hr P hP
      have hp := isPacketSite_of_not_outside h1 h2 h
      have : D' (rootExt G A r P) = 0 := by simp [hD', hp]
      rw [this, inner_zero_right]
  have h0 : (0 : V → ℂ) ∈ Kspace G A (W.dir (phase x)) (Tset G A) := Submodule.zero_mem _
  obtain ⟨q₀, -, huniq⟩ := W.existsUnique_flex hG hA.1 (phase x) h0 (rootExt G A r)
    (rootExt_spec r hr) 0
  have hD'0 : D' = q₀ := huniq D' ⟨hD'flex, hD'A, fun P hP => hD'Y P hP⟩
  have hzero0 : (0 : V → ℂ) = q₀ := huniq 0 ⟨Submodule.zero_mem _, by
    funext v; simp [anchorPart], fun P _ => by simp⟩
  have hD'z : D' = 0 := hD'0.trans hzero0.symm
  have hDout : ∀ v, IsOutVertex G A v → D v = 0 := fun v hv => by
    rw [← hD'out v hv, hD'z, Pi.zero_apply]
  -- packet sites and corners
  have hX : ∀ t, IsPacketSite G A t → ⟪zOf x t, D t⟫_ℝ = 0 := by
    intro t ht
    obtain ⟨C, hC⟩ := ht.exists_pk
    have := hD t (third G A t) (adj_third hG hA hC).symm
    rw [p0_of_isPacketSite W x ht, p0_of_mem_Acirc W x (third_mem_Acirc hG hA hC), sub_zero,
      hDA _ (third_mem_Acirc hG hA hC), sub_zero] at this
    exact this
  -- the value `e i = (v_i · D_i) / sin θ_i` equals `J z · D_t` at every adjacent site
  have he : ∀ i t, IsCorner G A i → G.Adj i t →
      ⟪vvec x i, D i⟫_ℝ / Real.sin (shape x i) = ⟪I * zOf x t, D t⟫_ℝ := by
    intro i t hi hit
    have h1 := hD i t hit
    rw [edge_corner W x hG hA hi hit, hX t (zOf_corner_eq x hG hA hi hit).2, mul_zero,
      zero_add] at h1
    rw [div_eq_iff (hx i hi)]
    linarith
  have heq : ∀ C : Pk G A, ∀ i ∈ C.1,
      ⟪vvec x i, D i⟫_ℝ / Real.sin (shape x i) = 0 := by
    intro C i hi
    by_cases hii : i = i₀ C
    · rw [hii]
      exact hη C
    · have hs := C.site_adj hi (hi₀ C) hii
      rw [he i _ (isCorner_of_mem hi) hs.1, ← he (i₀ C) _ (isCorner_of_mem (hi₀ C)) hs.2]
      exact hη C
  funext v
  rw [Pi.zero_apply]
  by_cases hv : IsOutVertex G A v
  · exact hDout v hv
  by_cases hc : IsCorner G A v
  · obtain ⟨C, hC⟩ := hc.exists_pk
    have h1 := heq C v hC
    rw [div_eq_zero_iff] at h1
    have h2 : ⟪vvec x v, D v⟫_ℝ = 0 := h1.resolve_right (hx v hc)
    exact eq_zero_of_inner_unit (norm_vvec x v) h2 (hw v hc)
  · have hp : IsPacketSite G A v := by
      by_contra hp
      by_cases hvA : v ∈ A
      · exact hv (Or.inl (mem_Acirc.mpr ⟨hvA, hc⟩))
      · exact hv (Or.inr ⟨hvA, hp⟩)
    obtain ⟨hc1, hc1v⟩ := corner1_spec hp
    obtain ⟨C, hC⟩ := hp.exists_pk
    have h1 := heq C _ (mem_of_adj_isSiteOf hG hA hC hc1 hc1v)
    rw [he _ v hc1 hc1v] at h1
    exact eq_zero_of_inner_unit (norm_zOf x v) (hX v hp) h1

/-- **Lemma 5.2** (the data of a flex). Every `U ∈ K°`, together with one tangential velocity at a
chosen site of each component outside the packets, one value `η_{i₀}` per packet and the numbers
`J v_i · q_i`, determines a unique flex. -/
theorem existsUnique_flex (hG : IsCubicGirthFive G) (hA : IsMinimumSet G A) (W : HexWalk G A)
    (x : Param G A → ℝ) (hx : SinNe x) {U : V → ℂ} (hU : U ∈ Kcirc W x)
    (r : (forestGraph G A).ConnectedComponent → V)
    (hr : ∀ P, (∃ s, IsOutside G A s ∧ comp G A s = P) → IsOutside G A (r P) ∧ comp G A (r P) = P)
    (Y : (forestGraph G A).ConnectedComponent → ℝ) (i₀ : Pk G A → V) (hi₀ : ∀ C, i₀ C ∈ C.1)
    (η₀ : Pk G A → ℝ) (w : V → ℝ) :
    ∃! q : V → ℂ, q ∈ flexSpace G (p0 W x) ∧ anchorPart (Acirc G A) q = U ∧
      (∀ P, (∃ s, IsOutside G A s ∧ comp G A s = P) →
        ⟪I * W.dir (phase x) (r P), q (r P)⟫_ℝ = Y P) ∧
      (∀ C, ⟪vvec x (i₀ C), q (i₀ C)⟫_ℝ / Real.sin (shape x (i₀ C)) = η₀ C) ∧
      (∀ i, IsCorner G A i → ⟪I * vvec x i, q i⟫_ℝ = w i) := by
  classical
  obtain ⟨q', hq'edge, hq'U, hq'Y⟩ := exists_outside_flex hG hA W x hU.1 r hr Y
  choose η hη using hU.2
  let ηg : V → ℝ := fun i => (pkOf G A i).elim 0 (fun C => η C i - η C (i₀ C) + η₀ C)
  have hηg : ∀ C : Pk G A, ∀ i ∈ C.1, ηg i = η C i - η C (i₀ C) + η₀ C := by
    intro C i hi
    simp only [ηg, pkOf_eq_of_mem hG hA hi, Option.elim_some]
  let Xs : V → ℝ := fun t => Xc x U t
  let Ys : V → ℝ := fun t => ηg (corner1 G A t) - kappa x (corner1 G A t) * Xs t
  let qs : V → ℂ := fun t => ↑(Xs t) * zOf x t + ↑(Ys t) * (I * zOf x t)
  let qc : V → ℂ := fun i =>
    ↑(Real.sin (shape x i) * ηg i) * vvec x i + ↑(w i) * (I * vvec x i)
  let q : V → ℂ := fun v =>
    if IsCorner G A v then qc v else if IsPacketSite G A v then qs v else q' v
  have hqc : ∀ i, IsCorner G A i → q i = qc i := fun i hi => by simp [q, hi]
  have hqs : ∀ t, IsPacketSite G A t → q t = qs t := fun t ht => by
    have : ¬ IsCorner G A t := fun hc => ht.notMem_anchor hc.mem
    simp [q, this, ht]
  have hqo : ∀ v, IsOutVertex G A v → q v = q' v := fun v hv => by
    simp [q, hv.not_isCorner, hv.not_isPacketSite]
  -- `Y_t = η_i - κ_i X_t` for every corner `i` adjacent to `t`
  have hYs : ∀ t i, IsPacketSite G A t → IsCorner G A i → G.Adj i t →
      Ys t = ηg i - kappa x i * Xs t := by
    intro t i ht hi hit
    obtain ⟨C, hC⟩ := ht.exists_pk
    obtain ⟨hc1, hc1t⟩ := corner1_spec ht
    have hc1C := mem_of_adj_isSiteOf hG hA hC hc1 hc1t
    have hiC := mem_of_adj_isSiteOf hG hA hC hi hit
    by_cases hci : corner1 G A t = i
    · simp only [Ys, hci]
    · have h1 := hη C _ hc1C i hiC hci
      rw [← eq_site hG hci hc1t hit] at h1
      simp only [Ys]
      rw [hηg C _ hc1C, hηg C i hiC]
      simp only [Xs]
      linarith
  have hflex : q ∈ flexSpace G (p0 W x) := by
    rw [mem_flexSpace']
    intro u v huv
    rcases adj_cases hG hA huv with ⟨-, hu, hv⟩ | ⟨hu, hv⟩ | ⟨hu, hv⟩ | ⟨hu, rfl⟩ |
        ⟨rfl, hv⟩ | ⟨C, hu, hv⟩ | ⟨C, hu, hv⟩
    · rw [hqo u (Or.inr hu), hqo v (Or.inr hv)]
      exact hq'edge u v huv (Or.inr hu) (Or.inr hv)
    · rw [hqo u (Or.inr hu), hqo v (Or.inl hv)]
      exact hq'edge u v huv (Or.inr hu) (Or.inl hv)
    · rw [hqo u (Or.inl hu), hqo v (Or.inr hv)]
      exact hq'edge u v huv (Or.inl hu) (Or.inr hv)
    · obtain ⟨C, hC⟩ := hu.exists_pk
      have hr3 := third_mem_Acirc hG hA hC
      rw [p0_of_isPacketSite W x hu, p0_of_mem_Acirc W x hr3, sub_zero, hqs u hu,
        hqo _ (Or.inl hr3), hq'U _ hr3, inner_sub_right, (inner_combo (norm_zOf x u) _ _).1]
      simp only [Xs, Xc, sub_self]
    · obtain ⟨C, hC⟩ := hv.exists_pk
      have hr3 := third_mem_Acirc hG hA hC
      rw [p0_of_mem_Acirc W x hr3, p0_of_isPacketSite W x hv, zero_sub, hqs v hv,
        hqo _ (Or.inl hr3), hq'U _ hr3, inner_neg_left, inner_sub_right,
        (inner_combo (norm_zOf x v) _ _).1]
      simp only [Xs, Xc, sub_self, neg_zero]
    · have hi : IsCorner G A u := isCorner_of_mem hu
      have hp : IsPacketSite G A v := isPacketSite_of_isSiteOf hv
      rw [edge_corner W x hG hA hi huv, hqc u hi, hqs v hp, (inner_combo (norm_zOf x v) _ _).1,
        (inner_combo (norm_zOf x v) _ _).2, (inner_combo (norm_vvec x u) _ _).1,
        hYs v u hp hi huv]
      have hs := hx u hi
      have hk := kappa_mul_sin hs
      linear_combination (Xs v) * hk
    · have hi : IsCorner G A v := isCorner_of_mem hv
      have hp : IsPacketSite G A u := isPacketSite_of_isSiteOf hu
      have h1 : ⟪p0 W x u - p0 W x v, q u - q v⟫_ℝ = ⟪p0 W x v - p0 W x u, q v - q u⟫_ℝ := by
        rw [← neg_sub (p0 W x v), ← neg_sub (q v), inner_neg_neg]
      rw [h1, edge_corner W x hG hA hi huv.symm, hqc v hi, hqs u hp,
        (inner_combo (norm_zOf x u) _ _).1, (inner_combo (norm_zOf x u) _ _).2,
        (inner_combo (norm_vvec x v) _ _).1, hYs u v hp hi huv.symm]
      have hs := hx v hi
      have hk := kappa_mul_sin hs
      linear_combination (Xs u) * hk
  have hexist : q ∈ flexSpace G (p0 W x) ∧ anchorPart (Acirc G A) q = U ∧
      (∀ P, (∃ s, IsOutside G A s ∧ comp G A s = P) →
        ⟪I * W.dir (phase x) (r P), q (r P)⟫_ℝ = Y P) ∧
      (∀ C, ⟪vvec x (i₀ C), q (i₀ C)⟫_ℝ / Real.sin (shape x (i₀ C)) = η₀ C) ∧
      (∀ i, IsCorner G A i → ⟪I * vvec x i, q i⟫_ℝ = w i) := by
    refine ⟨hflex, ?_, fun P hP => ?_, fun C => ?_, fun i hi => ?_⟩
    · funext v
      by_cases hv : v ∈ Acirc G A
      · simp only [anchorPart, if_pos hv]
        rw [hqo v (Or.inl hv), hq'U v hv]
      · simp only [anchorPart, if_neg hv]
        exact (hU.1.1 v hv).symm
    · rw [hqo _ (Or.inr (hr P hP).1)]
      exact hq'Y P hP
    · have hc := isCorner_of_mem (hi₀ C)
      rw [hqc _ hc, (inner_combo (norm_vvec x _) _ _).1, hηg C _ (hi₀ C), sub_self, zero_add,
        mul_div_cancel_left₀ _ (hx _ hc)]
    · rw [hqc i hi, (inner_combo (norm_vvec x i) _ _).2]
  refine ⟨q, hexist, fun q₂ hq₂ => ?_⟩
  have hdiff := flex_eq_zero hG hA W x hx (D := q₂ - q) (Submodule.sub_mem _ hq₂.1 hexist.1)
    (by
      funext v
      have h1 := congrFun hq₂.2.1 v
      have h2 := congrFun hexist.2.1 v
      simp only [anchorPart, Pi.sub_apply, Pi.zero_apply] at h1 h2 ⊢
      split_ifs at h1 h2 ⊢ <;> simp [h1, h2])
    r hr (fun P hP => by
      rw [Pi.sub_apply, inner_sub_right, hq₂.2.2.1 P hP, hexist.2.2.1 P hP, sub_self])
    i₀ hi₀ (fun C => by
      rw [Pi.sub_apply, inner_sub_right, sub_div, hq₂.2.2.2.1 C, hexist.2.2.2.1 C, sub_self])
    (fun i hi => by
      rw [Pi.sub_apply, inner_sub_right, hq₂.2.2.2.2 i hi, hexist.2.2.2.2 i hi, sub_self])
  exact sub_eq_zero.mp hdiff

end TwoLevel

end FaithfulUnitDistance
