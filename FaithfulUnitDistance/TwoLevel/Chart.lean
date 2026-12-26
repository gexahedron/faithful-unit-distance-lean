module

public import FaithfulUnitDistance.TwoLevel.Onto
public import FaithfulUnitDistance.Collapsed.Chart

@[expose] public section

/-!
# Theorem 5.8 of the paper (the chart at the two-level configuration): (C1)–(C5)

Let `G` be cubic of girth at least five, `A` a minimum set without terminal packets (`hTP`), and
`p₀ = p0 W x` the two-level configuration (Definition 5.1). Each item of Theorem 5.8 is a separate
theorem.

* `chart_C1`: **(C1)**. For generic parameters `p₀` is a regular point with all edges of length
  one (`p0_mem_unitSet`: unit lengths hold for all parameters), the space of flexes has dimension
  `2|V| - |E|`, and every `U ∈ K°` together with arbitrary values `Y_s` at one site of each
  component outside the packets extends to a flex. (The unit-length configurations near `p₀` form
  a real-analytic manifold with tangent space the flexes by Lemma 2.2, `exists_chart`.)
* `chart_C2`: **(C2)**. For distinct `x, y ∈ A°` there is `U ∈ K°` with `U_x ≠ U_y`.
* `chart_C3`, `chart_C3'`, `chart_C3_span`: **(C3)**, with further parameters `ϑ ∈ ℝ^κ`, without
  further parameters, and the last sentence of (C3).
* `chart_C4`: **(C4)**. If `t ∈ T`, `a ∈ N°_t` and `x ∈ A° ∖ N°_t`, then `u_t · (U_a - U_x)` is
  non-zero on `K°` (`N°_t = N_t ∩ A°` is `N G (Acirc G A) t`, `u_t = udir W x t`).
* `chart_C5`: **(C5)**, for all parameters; `chart_C5_load`: its multi-anchor form, used in the
  proof of Proposition 7.6 (`DenseSetting.extend_load`).

(C6) is in `FaithfulUnitDistance.TwoLevel.Near`.

Only (C3) uses the compatibility of the walks; the other items assume (4) (`W.Nonparallel`), as
in the remark after Theorem 5.8.

## Deviations from the paper

* In (C3) the further parameters are coordinates `ϑ ∈ ℝ^κ` (`κ : Type`, the parameter type of
  Theorem 3.17 (a)); the load depends on the phase of `P` and on `ϑ` only. Dependence on the
  directions `z_C` is covered by taking for `ϑ` copies of the angles `ψ_C`.
* (C2), (C3), (C4) use the items (C2), (C3), (C4) of Theorem 3.18 (`chart_separation`,
  `chart_locality_a`, `chart_outsider`), applied to `T' = T°` (closed under mates and without
  packets: `Tcirc_closedUnderMates`, `Tcirc_noPacket`), for the anchor set `A`; the passage to the
  anchor set `A°` is `vanishesOn_Kspace_of_KT`.
-/

set_option linter.unusedSectionVars false

namespace FaithfulUnitDistance

namespace TwoLevel

open SimpleGraph Finset Complex
open scoped InnerProductSpace ComplexConjugate

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
  {A : Finset V}

/-! ### (C1) -/

/-- All edges of the two-level configuration have length one, for all parameters. -/
theorem p0_mem_unitSet (hG : IsCubicGirthFive G) (hA : IsMinimumSet G A) (W : HexWalk G A)
    (x : Param G A → ℝ) : p0 W x ∈ unitSet G := by
  intro u v h
  rcases adj_cases hG hA h with ⟨-, hu, hv⟩ | ⟨hu, hv⟩ | ⟨hu, hv⟩ | ⟨hu, hv⟩ | ⟨hu, hv⟩ |
    ⟨C, hu, hv⟩ | ⟨C, hu, hv⟩
  · have := HexWalk.p0_mem_unitSet hG hA.1 W (phase x) u v h
    rwa [collapsed_p0_of_not_mem W hu.1, collapsed_p0_of_not_mem W hv.1,
      ← p0_of_isOutside W x hu, ← p0_of_isOutside W x hv] at this
  · rw [p0_of_isOutside W x hu, p0_of_mem_Acirc W x hv, sub_zero, norm_dir W _ hu.1]
  · rw [p0_of_mem_Acirc W x hu, p0_of_isOutside W x hv, zero_sub, norm_neg, norm_dir W _ hv.1]
  · rw [p0_of_isPacketSite W x hu, hv, p0_of_mem_Acirc W x (third_mem_Acirc' hG hA hu), sub_zero,
      norm_zOf]
  · rw [hu, p0_of_mem_Acirc W x (third_mem_Acirc' hG hA hv), p0_of_isPacketSite W x hv, zero_sub,
      norm_neg, norm_zOf]
  · rw [p0_of_isCorner W x (isCorner_of_mem hu), p0_of_isPacketSite W x (isPacketSite_of_isSiteOf hv),
      zOf_eq_of_mem hG hA x hu, zOf_eq_of_isSiteOf hG hA x hv, add_sub_cancel_left, norm_vvec]
  · rw [p0_of_isPacketSite W x (isPacketSite_of_isSiteOf hu), p0_of_isCorner W x (isCorner_of_mem hv),
      zOf_eq_of_mem hG hA x hv, zOf_eq_of_isSiteOf hG hA x hu, sub_add_cancel_left, norm_neg,
      norm_vvec]

/-- **(C1)**, extension of anchor velocities: at shapes with `sin θ_i ≠ 0`, every `U ∈ K°`,
together with an arbitrary value `Y_P` of the tangential velocity at one site `r P` of each
component `P` outside the packets, extends to a flex. -/
theorem chart_C1_extend (hG : IsCubicGirthFive G) (hA : IsMinimumSet G A) (W : HexWalk G A)
    {x : Param G A → ℝ} (hx : SinNe x) {U : V → ℂ} (hU : U ∈ Kcirc W x)
    (r : (forestGraph G A).ConnectedComponent → V)
    (hr : ∀ P, (∃ s, IsOutside G A s ∧ comp G A s = P) → IsOutside G A (r P) ∧ comp G A (r P) = P)
    (Y : (forestGraph G A).ConnectedComponent → ℝ) :
    ∃ q ∈ flexSpace G (p0 W x), (∀ a ∈ Acirc G A, q a = U a) ∧
      ∀ P, (∃ s, IsOutside G A s ∧ comp G A s = P) →
        ⟪I * W.dir (phase x) (r P), q (r P)⟫_ℝ = Y P := by
  classical
  have hi₀ : ∀ C : Pk G A, cor C 0 ∈ C.1 := fun C => cor_mem C 0
  obtain ⟨q, ⟨hq, hqU, hqY, -, -⟩, -⟩ :=
    existsUnique_flex hG hA W x hx hU r hr Y (fun C => cor C 0) hi₀ (fun _ => 0) (fun _ => 0)
  refine ⟨q, hq, fun a ha => ?_, hqY⟩
  have := congrFun hqU a
  simp only [anchorPart, if_pos ha] at this
  exact this

/-- **(C1).** For generic parameters `p₀` is a regular point with all edges of length one, the
space of flexes has dimension `2|V| - |E|`, and every `U ∈ K°` together with arbitrary tangential
velocities `Y_P` extends to a flex. -/
theorem chart_C1 (hG : IsCubicGirthFive G) (hA : IsMinimumSet G A) (W : HexWalk G A)
    (hW : W.Nonparallel) :
    Generic (fun x => p0 W x ∈ unitSet G ∧ IsRegular G (p0 W x) ∧
      Module.finrank ℝ (flexSpace G (p0 W x)) = 2 * Fintype.card V - Fintype.card G.edgeSet ∧
      ∀ U ∈ Kcirc W x, ∀ (r : (forestGraph G A).ConnectedComponent → V),
        (∀ P, (∃ s, IsOutside G A s ∧ comp G A s = P) →
          IsOutside G A (r P) ∧ comp G A (r P) = P) →
        ∀ Y : (forestGraph G A).ConnectedComponent → ℝ, ∃ q ∈ flexSpace G (p0 W x),
          (∀ a ∈ Acirc G A, q a = U a) ∧ ∀ P, (∃ s, IsOutside G A s ∧ comp G A s = P) →
            ⟪I * W.dir (phase x) (r P), q (r P)⟫_ℝ = Y P) :=
  ((isRegular_generic hG hA W hW).and generic_sinNe).mono fun x hx =>
    ⟨p0_mem_unitSet hG hA W x, hx.1, finrank_flexSpace hx.1,
      fun _ hU r hr Y => chart_C1_extend hG hA W hx.2 hU r hr Y⟩

/-! ### From the anchor set `A` to the anchor set `A°` -/

theorem restr_mem_KT (hG : IsCubicGirthFive G) (W : HexWalk G A) (x : Param G A → ℝ)
    {U : V → ℂ} (hU : U ∈ Kspace G A (W.dir (phase x)) (Tcirc G A)) :
    restr (Acirc G A) U ∈ KT W x := by
  refine ⟨fun v hv => restr_apply_not_mem hv, fun t ht a ha b hb => ?_⟩
  have hnp := Tcirc.not_isPacketSite ht
  have ha' : a ∈ Acirc G A := (mem_N.1 ha).2
  have hb' : b ∈ Acirc G A := (mem_N.1 hb).2
  rw [N_Acirc hG hnp] at ha hb
  rw [restr_apply_mem ha', restr_apply_mem hb']
  exact hU.2 t ht a ha b hb

/-- A load supported on `A°` that vanishes on `K(T°)` (anchor set `A°`) vanishes on `K(T°)` for
the anchor set `A`. -/
theorem vanishesOn_Kspace_of_KT (hG : IsCubicGirthFive G) (W : HexWalk G A)
    (x : Param G A → ℝ) {L : V → ℂ} (hL : ∀ v, v ∉ Acirc G A → L v = 0)
    (h : VanishesOn (Acirc G A) L (KT W x)) :
    VanishesOn A L (Kspace G A (W.dir (phase x)) (Tcirc G A)) := by
  intro U hU
  have h1 := h _ (restr_mem_KT hG W x hU)
  rw [pairing_restr] at h1
  rw [← h1, pairing, pairing]
  rw [← Finset.sum_subset Acirc_subset fun v _ hv => by rw [hL v hv, inner_zero_left]]

theorem not_vanishesOn_KT (hG : IsCubicGirthFive G) (W : HexWalk G A)
    (x : Param G A → ℝ) {L : V → ℂ} (hL : ∀ v, v ∉ Acirc G A → L v = 0)
    (h : ¬ VanishesOn A L (Kspace G A (W.dir (phase x)) (Tcirc G A))) :
    ¬ VanishesOn (Acirc G A) L (KT W x) :=
  fun h' => h (vanishesOn_Kspace_of_KT hG W x hL h')

theorem mem_KT_of_rows (hG : IsCubicGirthFive G) (hA : IsMinimumSet G A) (W : HexWalk G A)
    (x : Param G A → ℝ) {U : V → ℂ} (hU : ∀ v, v ∉ Acirc G A → U v = 0)
    (h : ∀ i : TRow G A, pairing (Acirc G A) (rowsK W x (.inl i)) U = 0) : U ∈ KT W x := by
  refine ⟨hU, fun t ht a ha b hb => ?_⟩
  have hnp := Tcirc.not_isPacketSite ht
  rw [N_Acirc hG hnp] at ha hb
  have hrow : ∀ c ∈ N G A t, ⟪W.dir (phase x) t, U c - U (tlBase G A t)⟫_ℝ = 0 := by
    intro c hc
    by_cases hcb : c = tlBase G A t
    · rw [hcb, sub_self, inner_zero_right]
    · have := h ⟨(t, c), ht, mem_erase.mpr ⟨hcb, hc⟩⟩
      rwa [pairing_rowsK_inl hG hA] at this
  have h1 := hrow a ha
  have h2 := hrow b hb
  rw [inner_sub_right] at h1 h2 ⊢
  linarith

/-- Genericity transfer for `K(T°)`: an analytic load supported on `A°` that does not vanish on
`K(T°)` at one parameter value at which the rows belonging to `T°` are independent does not
vanish on `K(T°)` for generic parameters. -/
theorem generic_not_vanishesOn_KT (hG : IsCubicGirthFive G) (hA : IsMinimumSet G A)
    (W : HexWalk G A) (L : (Param G A → ℝ) → V → ℂ) (hL : An L)
    (hsupp : ∀ x v, v ∉ Acirc G A → L x v = 0) (x₀ : Param G A → ℝ)
    (hind : RowsIndep G A (W.dir (phase x₀)) (Tcirc G A))
    (h₀ : ¬ VanishesOn (Acirc G A) (L x₀) (KT W x₀)) :
    Generic (fun x => ¬ VanishesOn (Acirc G A) (L x) (KT W x)) := by
  refine generic_not_vanishesOn (Acirc G A) (fun (i : TRow G A) x => rowsK W x (.inl i)) L
    (KT W) (fun _ => True) (Generic.of_forall fun _ => trivial)
    (fun i => rowsK_analytic W (.inl i)) hL (fun y i v hv => rowsK_supp hG hA W y (.inl i) v hv)
    hsupp (fun y _ U hU h => mem_KT_of_rows hG hA W y hU h) x₀ ?_ ?_ h₀
  · intro U hU i
    rw [pairing_rowsK_inl hG hA]
    have hnp := Tcirc.not_isPacketSite i.2.1
    exact hU.2 _ i.2.1 _ (by rw [N_Acirc hG hnp]; exact mem_of_mem_erase i.2.2) _
      (by rw [N_Acirc hG hnp]; exact tlBase_mem hG hA i.2.1)
  · rw [Fintype.linearIndependent_iff]
    exact fun g hg => trows_indep hG hA _ hind g hg

/-! ### (C2) -/

/-- **(C2).** For any two distinct anchors `x, y ∈ A°`, for generic parameters there is
`U ∈ K°` with `U_x ≠ U_y`. -/
theorem chart_C2 (hG : IsCubicGirthFive G) (hA : IsMinimumSet G A)
    (hTP : ∀ Q, ¬ IsTerminalPacket G A Q) (W : HexWalk G A) (hW : W.Nonparallel) {a b : V}
    (ha : a ∈ Acirc G A) (hb : b ∈ Acirc G A) (hab : a ≠ b) :
    Generic (fun x => ∃ U ∈ Kcirc W x, U a ≠ U b) := by
  classical
  have hsep := (chart_separation hG hA W hW Tcirc_subset (Tcirc_noPacket hG hA hTP)
    (Acirc_subset ha) (Acirc_subset hb) hab).comp_injective
      (ι₁ := Param G A) Sum.inl Sum.inl_injective
  obtain ⟨x₁, ⟨U₁, hU₁, hne⟩, hind⟩ := (hsep.and (generic_rowsIndep_Tcirc hG hA W hW)).nonempty
  -- a fixed direction `n ∈ {1, I}` with `n · (U₁ a - U₁ b) ≠ 0`
  obtain ⟨n, hn⟩ : ∃ n : ℂ, ⟪n, U₁ a - U₁ b⟫_ℝ ≠ 0 := by
    by_contra hall
    push_neg at hall
    exact hne (sub_eq_zero.1 (eq_zero_of_inner_one_I (hall 1) (hall I)))
  let L : (Param G A → ℝ) → V → ℂ := fun _ => termRow n a b
  have hLsupp : ∀ x v, v ∉ Acirc G A → L x v = 0 := by
    intro x v hv
    simp only [L, termRow, single, Pi.sub_apply]
    rw [Pi.single_eq_of_ne (by rintro rfl; exact hv ha), Pi.single_eq_of_ne (by rintro rfl; exact hv hb),
      sub_zero]
  have hpair : ∀ U, pairing (Acirc G A) (termRow n a b) U = ⟪n, U a - U b⟫_ℝ := by
    intro U
    rw [pairing_termRow ha hb, inner_sub_right]
  have h₀ : ¬ VanishesOn (Acirc G A) (L x₁) (KT W x₁) := by
    intro hv
    have := hv _ (restr_mem_KT hG W x₁ hU₁)
    simp only [L] at this
    rw [hpair, restr_apply_mem ha, restr_apply_mem hb] at this
    exact hn this
  have hKT := generic_not_vanishesOn_KT hG hA W L (An.const _) hLsupp x₁ hind h₀
  have hK := transfer_b' hG hA W hW L (An.const _) (fun _ _ => rfl) hKT
  refine hK.mono fun x hx => ?_
  by_contra hall
  push_neg at hall
  exact hx fun U hU => by
    simp only [L]
    rw [hpair, hall U hU, sub_self, inner_zero_right]

/-! ### (C3) -/

/-- **(C3)**, with further parameters `ϑ ∈ ℝ^κ`. Let `P` be a path component with terminals `s₀`,
`sₘ` and terminal rows `ρ₀, ρₘ`, and let `L φ_P ϑ` be a load supported on `A°` that depends
analytically on the phase `φ_P` of `P` and on `ϑ`. If `L ∉ span(ρ₀, ρₘ)` for one value of the
parameters, then for generic parameters `L` does not vanish on `K°`. -/
theorem chart_C3 (hG : IsCubicGirthFive G) (hA : IsMinimumSet G A)
    (hTP : ∀ Q, ¬ IsTerminalPacket G A Q) (W : HexWalk G A) (hW : W.Compatible)
    {s₀ sₘ a a' b b' : V} (hm : AreMates G A s₀ sₘ) (ha : PiEdge G A s₀ a a')
    (hb : PiEdge G A sₘ b b') {κ : Type} [Fintype κ] (L : ℝ → (κ → ℝ) → V → ℂ)
    (hL : AnalyticOnNhd ℝ (fun x : Option κ → ℝ => L (x none) (fun j => x (some j))) Set.univ)
    (hsupp : ∀ φP θ v, v ∉ Acirc G A → L φP θ v = 0)
    (hspan : ∃ (φP : ℝ) (θ : κ → ℝ), L φP θ ∉ Submodule.span ℝ
      {termRow (Complex.exp (↑φP * Complex.I) * W.u s₀) a a',
        termRow (Complex.exp (↑φP * Complex.I) * W.u sₘ) b b'}) :
    Generic (fun y : Param G A ⊕ κ → ℝ =>
      ¬ VanishesOn (Acirc G A) (L (y (.inl (.inl (comp G A s₀)))) (fun j => y (.inr j)))
        (Kcirc W (parX y))) := by
  have hloc := (chart_locality_a hG hA W hW Tcirc_subset Tcirc_closedUnderMates
    (Tcirc_noPacket hG hA hTP) hm ha hb hm.1.mem_Tcirc hm.2.1.mem_Tcirc L hL
    (fun φP θ v hv => hsupp φP θ v (fun h => hv (Acirc_subset h))) hspan).comp_injective
      (ι₁ := Param G A ⊕ κ) (Sum.map Sum.inl id) (Sum.map_injective.2 ⟨Sum.inl_injective,
        Function.injective_id⟩)
  have hKT : Generic (fun y : Param G A ⊕ κ → ℝ =>
      ¬ VanishesOn (Acirc G A) (L (y (.inl (.inl (comp G A s₀)))) (fun j => y (.inr j)))
        (KT W (parX y))) :=
    hloc.mono fun y hy => not_vanishesOn_KT hG W (parX y) (hsupp _ _) hy
  let g' : Option κ → Param G A ⊕ κ := fun o => o.elim (.inl (.inl (comp G A s₀))) Sum.inr
  exact transfer_b hG hA W hW.1 _ (An.comp_coord g' hL) (fun _ _ => rfl) hKT

/-- **(C3)** without further parameters: for a load `e^{iφ_P} · w` with `w` supported on `A°`,
`w ∉ span(ρ₀, ρₘ)` at phase `0`. -/
theorem chart_C3' (hG : IsCubicGirthFive G) (hA : IsMinimumSet G A)
    (hTP : ∀ Q, ¬ IsTerminalPacket G A Q) (W : HexWalk G A) (hW : W.Compatible)
    {s₀ sₘ a a' b b' : V} (hm : AreMates G A s₀ sₘ) (ha : PiEdge G A s₀ a a')
    (hb : PiEdge G A sₘ b b') (w : V → ℂ) (hw : ∀ v, v ∉ Acirc G A → w v = 0)
    (hspan : w ∉ Submodule.span ℝ {termRow (W.u s₀) a a', termRow (W.u sₘ) b b'}) :
    Generic (fun x : Param G A → ℝ =>
      ¬ VanishesOn (Acirc G A) (fun v => Complex.exp (↑(x (.inl (comp G A s₀))) * I) * w v)
        (Kcirc W x)) := by
  have hL : AnalyticOnNhd ℝ (fun x : Option Empty → ℝ =>
      (fun (φP : ℝ) (_ : Empty → ℝ) (v : V) => Complex.exp (↑φP * I) * w v) (x none)
        (fun j => x (some j))) Set.univ :=
    An.pi fun v => An.mul (An.expI none) (An.const (w v))
  have h := chart_C3 hG hA hTP W hW hm ha hb (κ := Empty)
    (fun φP _ v => Complex.exp (↑φP * I) * w v) hL (fun φP θ v hv => by rw [hw v hv, mul_zero])
    ⟨0, Empty.elim, by simpa using hspan⟩
  have hg : Function.Injective (Sum.elim id Empty.elim : Param G A ⊕ Empty → Param G A) := by
    rintro (p | e) (p' | e') h
    · exact congrArg Sum.inl h
    · exact e'.elim
    · exact e.elim
    · exact e.elim
  refine (h.comp_injective (ι₁ := Param G A) _ hg).mono fun x hx => ?_
  exact hx

/-- **(C3)**, last sentence: a load in `span(ρ₀, ρₘ)` vanishes on `K°`. -/
theorem chart_C3_span (hG : IsCubicGirthFive G) (W : HexWalk G A) (x : Param G A → ℝ)
    {s₀ sₘ a a' b b' : V} (ha : PiEdge G A s₀ a a') (hb : PiEdge G A sₘ b b')
    (hs₀ : s₀ ∈ Tcirc G A) (hsₘ : sₘ ∈ Tcirc G A) {L : V → ℂ}
    (hL : L ∈ Submodule.span ℝ
      {termRow (W.dir (phase x) s₀) a a', termRow (W.dir (phase x) sₘ) b b'}) :
    VanishesOn (Acirc G A) L (Kcirc W x) := by
  have hrow : ∀ {t c c' : V}, PiEdge G A t c c' → t ∈ Tcirc G A →
      ∀ U ∈ Kcirc W x, pairing (Acirc G A) (termRow (W.dir (phase x) t) c c') U = 0 := by
    intro t c c' hp ht U hU
    have hnp := Tcirc.not_isPacketSite ht
    have hc : c ∈ N G A t := by rw [hp.2.2]; simp
    have hc' : c' ∈ N G A t := by rw [hp.2.2]; simp
    rw [pairing_termRow (mem_Acirc_of_mem_N hG hnp hc) (mem_Acirc_of_mem_N hG hnp hc'),
      ← inner_sub_right]
    exact hU.1.2 t ht c (by rw [N_Acirc hG hnp]; exact hc) c' (by rw [N_Acirc hG hnp]; exact hc')
  intro U hU
  induction hL using Submodule.span_induction with
  | mem L hL =>
    rcases hL with rfl | hL
    · exact hrow ha hs₀ U hU
    · rw [Set.mem_singleton_iff] at hL
      rw [hL]
      exact hrow hb hsₘ U hU
  | zero => exact pairing_zero_left _ _
  | add L L' _ _ h h' => rw [pairing_add_left, h, h', add_zero]
  | smul c L _ h => rw [pairing_smul_left, h, mul_zero]

/-! ### (C4) -/

/-- The non-vanishing part of **Lemma 5.7**: for a packet `C` and two distinct anchors
`r, y ∈ A°`, for generic parameters `z_C · (U_r - U_y) ≠ 0` for some `U ∈ K°`. -/
theorem generic_zdir_sep (hG : IsCubicGirthFive G) (hA : IsMinimumSet G A)
    (hTP : ∀ Q, ¬ IsTerminalPacket G A Q) (W : HexWalk G A) (hW : W.Nonparallel) (C : Pk G A)
    {r b : V} (hr : r ∈ Acirc G A) (hb : b ∈ Acirc G A) (hrb : r ≠ b) :
    Generic (fun x => ∃ U ∈ Kcirc W x, ⟪zdir x C, U r - U b⟫_ℝ ≠ 0) := by
  classical
  have hpair : ∀ (n : ℂ) U, pairing (Acirc G A) (termRow n r b) U = ⟪n, U r - U b⟫_ℝ := by
    intro n U
    rw [pairing_termRow hr hb, inner_sub_right]
  have hLsupp : ∀ (n : ℂ) v, v ∉ Acirc G A → termRow n r b v = 0 := by
    intro n v hv
    simp only [termRow, single, Pi.sub_apply]
    rw [Pi.single_eq_of_ne (by rintro rfl; exact hv hr), Pi.single_eq_of_ne (by rintro rfl; exact hv hb),
      sub_zero]
  have hsep := (chart_separation hG hA W hW Tcirc_subset (Tcirc_noPacket hG hA hTP)
    (Acirc_subset hr) (Acirc_subset hb) hrb).comp_injective
      (ι₁ := Param G A) Sum.inl Sum.inl_injective
  obtain ⟨x₁, ⟨U₁, hU₁, hne⟩, hind⟩ :=
    (hsep.and (generic_rowsIndep_Tcirc hG hA W hW)).nonempty
  -- choose the direction `z_C` with `z_C · (U₁ r - U₁ b) ≠ 0`
  set d := U₁ r - U₁ b with hd
  have hd0 : d ≠ 0 := sub_ne_zero.2 hne
  let x₂ : Param G A → ℝ := Function.update x₁ (.inr (.inl C)) (arg d)
  have hph : phase x₂ = phase x₁ := by
    funext P
    simp [phase, x₂]
  have hz : zdir x₂ C = Complex.exp (↑(arg d) * I) := by
    simp [zdir, psi, x₂]
  let L : (Param G A → ℝ) → V → ℂ := fun x => termRow (zdir x C) r b
  have hL : An L := by
    have hz : An (fun x : Param G A → ℝ => zdir x C) := An.expI _
    exact An.sub (An.single _ hz) (An.single _ hz)
  have h₀ : ¬ VanishesOn (Acirc G A) (L x₂) (KT W x₂) := by
    intro hv
    have hU₂ : restr (Acirc G A) U₁ ∈ KT W x₂ := by
      rw [KT, hph]; exact restr_mem_KT hG W x₁ hU₁
    have := hv _ hU₂
    simp only [L] at this
    rw [hpair, restr_apply_mem hr, restr_apply_mem hb, ← hd, hz] at this
    have hpos : ⟪Complex.exp (↑(arg d) * I), d⟫_ℝ = ‖d‖ := by
      have e := Complex.norm_mul_exp_arg_mul_I d
      have hnu : ‖Complex.exp (↑(arg d) * I)‖ = 1 := Complex.norm_exp_ofReal_mul_I _
      calc ⟪Complex.exp (↑(arg d) * I), d⟫_ℝ
          = ⟪Complex.exp (↑(arg d) * I), (‖d‖ : ℝ) • Complex.exp (↑(arg d) * I)⟫_ℝ := by
            rw [Complex.real_smul, e]
        _ = ‖d‖ * ⟪Complex.exp (↑(arg d) * I), Complex.exp (↑(arg d) * I)⟫_ℝ :=
            real_inner_smul_right _ _ _
        _ = ‖d‖ := by rw [real_inner_self_eq_norm_sq, hnu]; ring
    rw [hpos] at this
    exact hd0 (norm_eq_zero.1 this)
  have hind₂ : RowsIndep G A (W.dir (phase x₂)) (Tcirc G A) := by rw [hph]; exact hind
  have hKT := generic_not_vanishesOn_KT hG hA W L hL (fun x v hv => hLsupp _ v hv) x₂ hind₂ h₀
  have hK := transfer_b' hG hA W hW L hL (fun _ _ => rfl) hKT
  refine hK.mono fun x hx => ?_
  by_contra hall
  push_neg at hall
  exact hx fun U hU => by
    simp only [L]
    rw [hpair, hall U hU]

/-- **(C4).** If `t ∈ T`, `a ∈ N°_t` and `x ∈ A° ∖ N°_t`, then for generic parameters
`u_t · (U_a - U_x) ≠ 0` for some `U ∈ K°`. -/
theorem chart_C4 (hG : IsCubicGirthFive G) (hA : IsMinimumSet G A)
    (hTP : ∀ Q, ¬ IsTerminalPacket G A Q) (W : HexWalk G A) (hW : W.Nonparallel) {t a b : V}
    (ht : t ∈ Tset G A) (ha : a ∈ N G (Acirc G A) t) (hb : b ∈ Acirc G A)
    (hbN : b ∉ N G (Acirc G A) t) :
    Generic (fun x => ∃ U ∈ Kcirc W x, ⟪udir W x t, U a - U b⟫_ℝ ≠ 0) := by
  classical
  have haA : a ∈ Acirc G A := (mem_filter.1 ha).2
  have htA : t ∉ A := (mem_filter.1 ht).2.1
  have hpair : ∀ (n : ℂ) U, pairing (Acirc G A) (termRow n a b) U = ⟪n, U a - U b⟫_ℝ := by
    intro n U
    rw [pairing_termRow haA hb, inner_sub_right]
  have hLsupp : ∀ (n : ℂ) v, v ∉ Acirc G A → termRow n a b v = 0 := by
    intro n v hv
    simp only [termRow, single, Pi.sub_apply]
    rw [Pi.single_eq_of_ne (by rintro rfl; exact hv haA), Pi.single_eq_of_ne (by rintro rfl; exact hv hb),
      sub_zero]
  have hfinish : ∀ L : (Param G A → ℝ) → V → ℂ, (∀ x, L x = termRow (udir W x t) a b) →
      Generic (fun x => ¬ VanishesOn (Acirc G A) (L x) (Kcirc W x)) →
      Generic (fun x => ∃ U ∈ Kcirc W x, ⟪udir W x t, U a - U b⟫_ℝ ≠ 0) := by
    intro L hLx hK
    refine hK.mono fun x hx => ?_
    by_contra hall
    push_neg at hall
    exact hx fun U hU => by rw [hLx, hpair, hall U hU]
  by_cases hp : IsPacketSite G A t
  · -- a site of a packet: Lemma 5.7 (c)
    obtain ⟨C, hC⟩ := hp.exists_pk
    have hNo : N G (Acirc G A) t = {third G A t} := by
      ext c
      simp only [mem_singleton]
      constructor
      · intro hc
        have h1 := mem_N.1 hc
        exact eq_third hG hA hC (Acirc_subset h1.2) h1.1.symm
          (fun h => (mem_Acirc.1 h1.2).2 (isCorner_of_mem h))
      · rintro rfl
        exact mem_N.2 ⟨(adj_third hG hA hC).symm, third_mem_Acirc hG hA hC⟩
    rw [hNo, mem_singleton] at ha
    subst ha
    rw [hNo, mem_singleton] at hbN
    refine (generic_zdir_sep hG hA hTP W hW C (third_mem_Acirc hG hA hC) hb
      (Ne.symm hbN)).mono fun x hx => ?_
    rwa [udir_of_isPacketSite W x hp, zOf_eq_of_isSiteOf hG hA x hC]
  · -- an element of `T°`: Theorem 3.11 (b), as (C4) of Theorem 3.18
    have htT : t ∈ Tcirc G A := mem_Tcirc.2 ⟨(mem_filter.1 ht).2, hp⟩
    rw [N_Acirc hG hp] at ha hbN
    have hout := (chart_outsider hG hA W hW Tcirc_subset (Tcirc_noPacket hG hA hTP) htT ha
      (Acirc_subset hb) hbN).comp_injective
        (ι₁ := Param G A) Sum.inl Sum.inl_injective
    let L : (Param G A → ℝ) → V → ℂ := fun x => termRow (W.dir (phase x) t) a b
    have hL : An L := by
      have hd : An (fun x : Param G A → ℝ => W.dir (phase x) t) :=
        An.mul (An.expI (Sum.inl (comp G A t))) (An.const (W.u t))
      exact An.sub (An.single _ hd) (An.single _ hd)
    have hKT : Generic (fun x => ¬ VanishesOn (Acirc G A) (L x) (KT W x)) := by
      refine hout.mono fun x hx => not_vanishesOn_KT hG W x (hLsupp _) fun hv => ?_
      obtain ⟨U, hU, hne⟩ := hx
      apply hne
      have := hv U hU
      rw [show L x = termRow (W.dir (phase x) t) a b from rfl,
        pairing_termRow (Acirc_subset haA) (Acirc_subset hb), ← inner_sub_right] at this
      exact this
    have hK := transfer_b' hG hA W hW L hL (fun _ _ => rfl) hKT
    refine hfinish L (fun x => ?_) hK
    simp only [L, udir_of_not W x hp]

/-! ### (C5) -/

/-- **(C5)**, multi-anchor form (the form used in the proof of Proposition 7.6). For all
parameters: if `U ∈ K°` and `ξ` is supported on `A°` with `p₀(t) · (ξ_y - ξ_z) = 0` for all
`t ∈ T` and `y, z ∈ N_t`, then `U + ξ ∈ K°`. -/
theorem chart_C5_load (hG : IsCubicGirthFive G) (hA : IsMinimumSet G A) (W : HexWalk G A)
    (x : Param G A → ℝ) {U : V → ℂ} (hU : U ∈ Kcirc W x) {ξ : V → ℂ}
    (hξ : ∀ v, v ∉ Acirc G A → ξ v = 0)
    (h : ∀ t ∈ Tset G A, ∀ y ∈ N G A t, ∀ z ∈ N G A t, ⟪p0 W x t, ξ y - ξ z⟫_ℝ = 0) :
    U + ξ ∈ Kcirc W x := by
  classical
  refine ⟨⟨fun v hv => by rw [Pi.add_apply, hU.1.1 v hv, hξ v hv, add_zero], fun t ht a ha b hb => ?_⟩,
    fun C => ?_⟩
  · have hnp := Tcirc.not_isPacketSite ht
    have hto : IsOutside G A t := ⟨Tcirc.notMem_anchor ht, hnp⟩
    have h1 := hU.1.2 t ht a ha b hb
    rw [N_Acirc hG hnp] at ha hb
    have h2 := h t (Tcirc_subset ht) a ha b hb
    rw [p0_of_isOutside W x hto] at h2
    rw [Pi.add_apply, Pi.add_apply, add_sub_add_comm, inner_add_right, h1, h2, add_zero]
  · rw [Xc_add]
    refine (hU.2 C).congr fun s hs => ?_
    have hsp := isPacketSite_of_isSiteOf hs
    obtain ⟨i, hi, j, -, -, his, -⟩ := id hs
    have hsT : s ∈ Tset G A := by
      simp only [Tset, mem_filter, mem_univ, true_and]
      exact ⟨hsp.isIsolate.1, by rw [hsp.isIsolate.2]; exact Nat.zero_le _⟩
    have hr : third G A s ∈ N G A s := mem_N.2 ⟨(adj_third hG hA hs).symm, third_mem hG hA hs⟩
    have hiN : i ∈ N G A s := mem_N.2 ⟨his.symm, C.mem_A hi⟩
    have hξi : ξ i = 0 := hξ i (fun h => (mem_Acirc.1 h).2 (isCorner_of_mem hi))
    have h1 := h s hsT _ hr i hiN
    rw [hξi, sub_zero, p0_of_isPacketSite W x hsp] at h1
    have hX0 : Xc x ξ s = 0 := h1
    rw [Pi.add_apply, hX0, add_zero]

/-- **(C5).** For all parameters: if `U ∈ K°`, `x ∈ A°`, and `ξ` satisfies `u_t · ξ = 0` for all
`t ∈ T` adjacent to `x`, then `U + ξ[x] ∈ K°`. -/
theorem chart_C5 (hG : IsCubicGirthFive G) (hA : IsMinimumSet G A) (W : HexWalk G A)
    (x : Param G A → ℝ) {U : V → ℂ} (hU : U ∈ Kcirc W x) {a : V} (ha : a ∈ Acirc G A) {ξ : ℂ}
    (hξ : ∀ t ∈ Tset G A, G.Adj a t → ⟪udir W x t, ξ⟫_ℝ = 0) :
    U + single a ξ ∈ Kcirc W x := by
  refine chart_C5_load hG hA W x hU (fun v hv => ?_) fun t ht y hy z hz => ?_
  · simp only [single]
    exact Pi.single_eq_of_ne (by rintro rfl; exact hv ha) _
  · have htA : t ∉ A := (mem_filter.1 ht).2.1
    have hp : p0 W x t = udir W x t := by simp [p0, htA]
    rw [hp]
    simp only [single]
    by_cases hya : y = a <;> by_cases hza : z = a
    · rw [hya, hza, sub_self, inner_zero_right]
    · rw [hya, Pi.single_eq_same, Pi.single_eq_of_ne hza, sub_zero]
      exact hξ t ht ((mem_N.1 (hya ▸ hy)).1.symm)
    · rw [hza, Pi.single_eq_same, Pi.single_eq_of_ne hya, zero_sub, inner_neg_right,
        hξ t ht ((mem_N.1 (hza ▸ hz)).1.symm), neg_zero]
    · rw [Pi.single_eq_of_ne hya, Pi.single_eq_of_ne hza, sub_zero, inner_zero_right]

end TwoLevel

end FaithfulUnitDistance
