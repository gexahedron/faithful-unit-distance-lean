module

public import FaithfulUnitDistance.TwoLevel.Chart

@[expose] public section

/-!
# Lemma 5.7 of the paper (the forms at a packet)

Let `C` be a packet, `z = z_C`, and `q` a flex at `p₀`.

* `forms_a`: **Lemma 5.7 (a)**. For two sites `t_e, t_f` of `C`,
  `z · (q_{t_e} - q_{t_f}) = z · (q_{r_e} - q_{r_f})`.
* `forms_b`: **Lemma 5.7 (b)**. For `e = {i, j}` and `k ∈ C ∖ e`,
  `(p₀(k) - p₀(t_e)) · (q_k - q_{t_e}) = sin θ_k (κ_k - κ_i) z · (q_{r_{ik}} - q_{r_{ij}})`.
* `forms_c`: **Lemma 5.7 (c)**. For `x ∈ A°`,
  `(p₀(t_e) - p₀(x)) · (q_{t_e} - q_x) = z · (q_{r_e} - q_x)`.
* `forms_a_generic`, `forms_b_generic`, `forms_c_generic`: the last sentence of Lemma 5.7: for
  generic parameters each of these forms is non-zero on the space of flexes.

## Deviations from the paper

The identities are stated for every flex `q` and use the anchor velocities `q_a`, `a ∈ A°`, in
place of `U = (q_a)_{a ∈ A°}`; `X_e = z · U_{r_e}` is `⟪z, q (third t_e)⟫`. The proof of (b) uses
only the four edges `i t_e`, `i t_{ik}`, `k t_{ik}` and `t_e r_e`, `t_{ik} r_{ik}` (this is the
computation in the paper with Lemma 5.2 (iii) and (19) unfolded). The paper's `k ∈ C ∖ e` is the
hypothesis that `k ∈ C` is not adjacent to `t_e`.
-/

set_option linter.unusedSectionVars false

namespace FaithfulUnitDistance

namespace TwoLevel

open SimpleGraph Finset Complex
open scoped InnerProductSpace ComplexConjugate

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
  {A : Finset V}

theorem forms_alg (ci si ck sk ak bk at' bt' at0 bt ai bi : ℝ) (hsi : si ≠ 0) (hsk : sk ≠ 0)
    (h1 : ck * (ak - at') + sk * (bk - bt') = 0) (h2 : ci * (ai - at0) + si * (bi - bt) = 0)
    (h3 : ci * (ai - at') + si * (bi - bt') = 0) :
    ck * (ak - at0) + sk * (bk - bt) = sk * (ck / sk - ci / si) * (at' - at0) := by
  field_simp
  linear_combination si * h1 + sk * (h2 - h3)

/-- The edge `t r_t` of a site of a packet: `z · q_t = z · q_{r_t}`. -/
theorem inner_site_eq (hG : IsCubicGirthFive G) (hA : IsMinimumSet G A) (W : HexWalk G A)
    (x : Param G A → ℝ) {C : Pk G A} {t : V} (ht : IsSiteOf G C.1 t) {q : V → ℂ}
    (hq : q ∈ flexSpace G (p0 W x)) :
    ⟪zdir x C, q t⟫_ℝ = ⟪zdir x C, q (third G A t)⟫_ℝ := by
  have h := hq t (third G A t) (adj_third hG hA ht).symm
  rw [p0_of_isPacketSite W x (isPacketSite_of_isSiteOf ht), zOf_eq_of_isSiteOf hG hA x ht,
    p0_of_mem_Acirc W x (third_mem_Acirc hG hA ht), sub_zero, inner_sub_right] at h
  linarith

/-- **Lemma 5.7 (a).** -/
theorem forms_a (hG : IsCubicGirthFive G) (hA : IsMinimumSet G A) (W : HexWalk G A)
    (x : Param G A → ℝ) {C : Pk G A} {t t' : V} (ht : IsSiteOf G C.1 t)
    (ht' : IsSiteOf G C.1 t') {q : V → ℂ} (hq : q ∈ flexSpace G (p0 W x)) :
    ⟪zdir x C, q t - q t'⟫_ℝ = ⟪zdir x C, q (third G A t) - q (third G A t')⟫_ℝ := by
  rw [inner_sub_right, inner_sub_right, inner_site_eq hG hA W x ht hq,
    inner_site_eq hG hA W x ht' hq]

/-- **Lemma 5.7 (c).** -/
theorem forms_c (hG : IsCubicGirthFive G) (hA : IsMinimumSet G A) (W : HexWalk G A)
    (x : Param G A → ℝ) {C : Pk G A} {t : V} (ht : IsSiteOf G C.1 t) {b : V}
    (hb : b ∈ Acirc G A) {q : V → ℂ} (hq : q ∈ flexSpace G (p0 W x)) :
    ⟪p0 W x t - p0 W x b, q t - q b⟫_ℝ = ⟪zdir x C, q (third G A t) - q b⟫_ℝ := by
  rw [p0_of_isPacketSite W x (isPacketSite_of_isSiteOf ht), zOf_eq_of_isSiteOf hG hA x ht,
    p0_of_mem_Acirc W x hb, sub_zero, inner_sub_right, inner_sub_right,
    inner_site_eq hG hA W x ht hq]

/-- **Lemma 5.7 (b).** For corners `i ≠ j` of `C` with the site `t = t_{ij}`, a corner `k ≠ i`
and the site `t' = t_{ik}`, at shapes with `sin θ ≠ 0`:
`(p₀(k) - p₀(t)) · (q_k - q_t) = sin θ_k (κ_k - κ_i) z · (q_{r_{t'}} - q_{r_t})`. -/
theorem forms_b (hG : IsCubicGirthFive G) (hA : IsMinimumSet G A) (W : HexWalk G A)
    {x : Param G A → ℝ} (hx : SinNe x) {C : Pk G A} {i j k t t' : V} (hi : i ∈ C.1)
    (hj : j ∈ C.1) (hk : k ∈ C.1) (hij : i ≠ j) (hik : i ≠ k) (hit : G.Adj i t)
    (hjt : G.Adj j t) (hit' : G.Adj i t') (hkt' : G.Adj k t') {q : V → ℂ}
    (hq : q ∈ flexSpace G (p0 W x)) :
    ⟪p0 W x k - p0 W x t, q k - q t⟫_ℝ =
      Real.sin (shape x k) * (kappa x k - kappa x i) *
        ⟪zdir x C, q (third G A t') - q (third G A t)⟫_ℝ := by
  have htC : IsSiteOf G C.1 t := ⟨i, hi, j, hj, hij, hit, hjt⟩
  have ht'C : IsSiteOf G C.1 t' := ⟨i, hi, k, hk, hik, hit', hkt'⟩
  have hpos : ∀ v ∈ C.1, p0 W x v = zdir x C + Complex.exp (↑(shape x v) * I) * zdir x C :=
    fun v hv => by rw [p0_of_isCorner W x (isCorner_of_mem hv), vvec, zOf_eq_of_mem hG hA x hv]
  have hps : ∀ s, IsSiteOf G C.1 s → p0 W x s = zdir x C := fun s hs => by
    rw [p0_of_isPacketSite W x (isPacketSite_of_isSiteOf hs), zOf_eq_of_isSiteOf hG hA x hs]
  have E1 := hq k t' hkt'
  have E2 := hq i t hit
  have E3 := hq i t' hit'
  rw [hpos k hk, hps t' ht'C, add_sub_cancel_left, inner_exp_mul] at E1
  rw [hpos i hi, hps t htC, add_sub_cancel_left, inner_exp_mul] at E2
  rw [hpos i hi, hps t' ht'C, add_sub_cancel_left, inner_exp_mul] at E3
  rw [hpos k hk, hps t htC, add_sub_cancel_left, inner_exp_mul]
  simp only [inner_sub_right] at E1 E2 E3 ⊢
  rw [← inner_site_eq hG hA W x ht'C hq, ← inner_site_eq hG hA W x htC hq]
  simp only [kappa, Real.cot_eq_cos_div_sin]
  exact forms_alg _ _ _ _ _ _ _ _ _ _ _ _ (hx i (isCorner_of_mem hi)) (hx k (isCorner_of_mem hk))
    E1 E2 E3

/-! ### Non-vanishing for generic parameters -/

/-- An element of `K°` extends to a flex agreeing with it on `A°`, at shapes with `sin θ ≠ 0`. -/
theorem exists_flex_of_Kcirc (hG : IsCubicGirthFive G) (hA : IsMinimumSet G A) (W : HexWalk G A)
    {x : Param G A → ℝ} (hx : SinNe x) {U : V → ℂ} (hU : U ∈ Kcirc W x) :
    ∃ q ∈ flexSpace G (p0 W x), ∀ a ∈ Acirc G A, q a = U a := by
  obtain ⟨q, hq, hqU, -⟩ := chart_C1_extend hG hA W hx hU (outRoot G A)
    (fun P h => outRoot_spec P h) (fun _ => 0)
  exact ⟨q, hq, hqU⟩

/-- **Lemma 5.7 (a)**, non-vanishing: for two distinct sites `t, t'` of a packet, for generic
parameters some flex has `z · (q_t - q_{t'}) ≠ 0`; in particular `q_t ≠ q_{t'}`. -/
theorem forms_a_generic (hG : IsCubicGirthFive G) (hA : IsMinimumSet G A)
    (hTP : ∀ Q, ¬ IsTerminalPacket G A Q) (W : HexWalk G A) (hW : W.Nonparallel) {C : Pk G A}
    {t t' : V} (ht : IsSiteOf G C.1 t) (ht' : IsSiteOf G C.1 t') (htt' : t ≠ t') :
    Generic (fun x => ∃ q ∈ flexSpace G (p0 W x), ⟪zdir x C, q t - q t'⟫_ℝ ≠ 0) := by
  have hr : third G A t ≠ third G A t' := fun h => htt' (third_inj hG hA ht ht' h)
  refine ((generic_zdir_sep hG hA hTP W hW C (third_mem_Acirc hG hA ht)
    (third_mem_Acirc hG hA ht') hr).and generic_sinNe).mono fun x ⟨⟨U, hU, hne⟩, hx⟩ => ?_
  obtain ⟨q, hq, hqU⟩ := exists_flex_of_Kcirc hG hA W hx hU
  refine ⟨q, hq, ?_⟩
  rw [forms_a hG hA W x ht ht' hq, hqU _ (third_mem_Acirc hG hA ht),
    hqU _ (third_mem_Acirc hG hA ht')]
  exact hne

/-- **Lemma 5.7 (b)**, non-vanishing: for a site `t` of a packet `C` and a corner `k ∈ C` not
adjacent to `t`, for generic parameters some flex has `(p₀(k) - p₀(t)) · (q_k - q_t) ≠ 0`. -/
theorem forms_b_generic (hG : IsCubicGirthFive G) (hA : IsMinimumSet G A)
    (hTP : ∀ Q, ¬ IsTerminalPacket G A Q) (W : HexWalk G A) (hW : W.Nonparallel) {C : Pk G A}
    {t k : V} (ht : IsSiteOf G C.1 t) (hk : k ∈ C.1) (hkt : ¬ G.Adj k t) :
    Generic (fun x => ∃ q ∈ flexSpace G (p0 W x),
      ⟪p0 W x k - p0 W x t, q k - q t⟫_ℝ ≠ 0) := by
  obtain ⟨i, hi, j, hj, hij, hit, hjt⟩ := ht
  have hik : i ≠ k := fun h => hkt (h ▸ hit)
  obtain ⟨t', hit', hkt'⟩ := C.2.1.site i hi k hk hik
  have htC : IsSiteOf G C.1 t := ⟨i, hi, j, hj, hij, hit, hjt⟩
  have ht'C : IsSiteOf G C.1 t' := ⟨i, hi, k, hk, hik, hit', hkt'⟩
  have htt' : t' ≠ t := fun h => hkt (h ▸ hkt')
  have hr : third G A t' ≠ third G A t := fun h => htt' (third_inj hG hA ht'C htC h)
  refine ((generic_zdir_sep hG hA hTP W hW C (third_mem_Acirc hG hA ht'C)
    (third_mem_Acirc hG hA htC) hr).and generic_admissible).mono
      fun x ⟨⟨U, hU, hne⟩, hx⟩ => ?_
  obtain ⟨q, hq, hqU⟩ := exists_flex_of_Kcirc hG hA W hx.1 hU
  refine ⟨q, hq, ?_⟩
  rw [forms_b hG hA W hx.1 hi hj hk hij hik hit hjt hit' hkt' hq,
    hqU _ (third_mem_Acirc hG hA ht'C), hqU _ (third_mem_Acirc hG hA htC)]
  refine mul_ne_zero (mul_ne_zero (hx.1 k (isCorner_of_mem hk)) ?_) hne
  exact sub_ne_zero.2 (hx.2 C k hk i hi (Ne.symm hik))

/-- **Lemma 5.7 (c)**, non-vanishing: for a site `t` of a packet and an anchor `b ∈ A°` other than
its third anchor, for generic parameters some flex has `(p₀(t) - p₀(b)) · (q_t - q_b) ≠ 0`. -/
theorem forms_c_generic (hG : IsCubicGirthFive G) (hA : IsMinimumSet G A)
    (hTP : ∀ Q, ¬ IsTerminalPacket G A Q) (W : HexWalk G A) (hW : W.Nonparallel) {C : Pk G A}
    {t b : V} (ht : IsSiteOf G C.1 t) (hb : b ∈ Acirc G A) (hbt : b ≠ third G A t) :
    Generic (fun x => ∃ q ∈ flexSpace G (p0 W x),
      ⟪p0 W x t - p0 W x b, q t - q b⟫_ℝ ≠ 0) := by
  refine ((generic_zdir_sep hG hA hTP W hW C (third_mem_Acirc hG hA ht) hb
    (Ne.symm hbt)).and generic_sinNe).mono fun x ⟨⟨U, hU, hne⟩, hx⟩ => ?_
  obtain ⟨q, hq, hqU⟩ := exists_flex_of_Kcirc hG hA W hx hU
  refine ⟨q, hq, ?_⟩
  rw [forms_c hG hA W x ht hb hq, hqU _ (third_mem_Acirc hG hA ht), hqU _ hb]
  exact hne

end TwoLevel

end FaithfulUnitDistance
