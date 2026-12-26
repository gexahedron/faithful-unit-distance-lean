module

public import FaithfulUnitDistance.General.Walk
public import FaithfulUnitDistance.TwoLevel.Near
public import FaithfulUnitDistance.Packets.Exchange

@[expose] public section

/-!
# Theorem 8.1 of the paper (the general case)

**Theorem 8.1** (`thm_cubic`). Let `G` be a connected cubic graph of girth at least five that is
neither the Petersen graph nor the Heawood graph. Then `G` has a minimum set `A` without terminal
packets, and the path components of `G - A` can be given the dense walk or its reflection in such
a way that the walks are compatible. For every such choice and for generic parameters the
two-level configuration `p₀` is a regular point of `M_G`, and every pair of non-adjacent vertices
is separated at `p₀`. Consequently the faithful unit-distance drawings of `G` are dense near
`p₀` in `M_G`, and every point near `p₀` is regular.

* `HexWalk.DenseOnPaths` (in `General.Walk`): "the path components carry the dense walk or its
  reflection".
* `exists_compatible_denseOnPaths` (in `General.Walk`): the first paragraph of the proof
  (Theorem 4.2 is `exists_minimumSet_noTerminalPacket`).
* `TwoLevel.twoLevel_regular_separated`: the rest of the proof, for one choice of walks;
  `TwoLevel.twoLevel_regular_separated_of` is the same argument with the conclusion of Theorem 7.1
  as a hypothesis.
* `principle_nhds`: Lemma 2.3 near `p₀` (see the deviation below).
* `thm_cubic`: the full statement; `general_case` (in `General.Main`) is the existence form used
  in the assembly.

## Lean route

The proof follows the paper. The generic conditions are (C1) (`chart_C1`), (C2) for all pairs of
`A°` (`chart_C2`), (C4) for the isolates (`chart_C4`), (C6) (`chart_C6`), and Theorem 7.1 for all
path components (`twoLevel_paths_separated`, with the data `tlData W` of `TwoLevel.Supports`),
combined with `Generic.and` and `Generic.finset_forall`. Theorem 7.1 is stated for the parameters
`Option (Fin |Param|)` of `tlData W`, on which the configuration is `p0 W (y ∘ gD)`; it is pulled
back to the parameters `Param G A` by `Generic.of_comp_injective` (a statement that depends only
on the coordinates in the image of an injective map is generic in those coordinates).

The cases of a pair at distance `0` or `1` are those of the paper: (N1) is Lemma 2.4 (b) with a
flex extending `U ∈ K°` given by (C2) and (C1); (N2) for a site of a path component and (N3) are
Theorem 7.1; (N2) for an isolate `s` is Lemma 2.4 (a) with the form `u_s · (q_s - q_x)`, equal
to `u_s · (U_a - U_x)` by (5) at the edge `s a` (`a` an anchor of `s`), and (C4); (N4)–(N6) are
Lemma 2.4 with the flexes of (C6). In (N3) the paper's "two sites of one path component" covers
all cases: a component of `G - A` with two distinct sites is a path component
(`eq_of_comp_eq_isIsolate`).

Deviation: charts are not formalized as objects (the chart of Lemma 2.2 is the map `Ψ` of
`exists_chart`, defined on a ball of the flex space). The last sentence of Theorem 8.1 ("dense in
every chart at `p₀`, every point of each chart regular") is stated as: there is a neighbourhood of
`p₀` in `M_G` in every point of which faithful regular unit-distance placements accumulate
(`principle_nhds`, the proof of Lemma 2.3 on the image of a ball under `Ψ`, which is a
neighbourhood of `p₀` in `M_G`), and every placement near `p₀` is regular
(`eventually_isRegular`). The form of Lemma 2.3 used in the assembly, `principle`, is the special
case at `p₀`.
-/

set_option linter.unusedSectionVars false

namespace FaithfulUnitDistance

open SimpleGraph Finset Complex Filter Topology
open scoped InnerProductSpace ComplexConjugate

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]

/-! ### Generic statements on fewer coordinates -/

/-- A statement that depends only on the coordinates in the image of an injective map `g`, and
holds for generic parameters, holds for generic values of those coordinates. -/
theorem Generic.of_comp_injective {ι₁ ι₂ : Type*} [Fintype ι₁] [Fintype ι₂]
    {Q : (ι₁ → ℝ) → Prop} (g : ι₁ → ι₂) (hg : Function.Injective g)
    (h : Generic (fun y : ι₂ → ℝ => Q (y ∘ g))) : Generic Q := by
  classical
  obtain ⟨f, hf, ⟨y₀, hy₀⟩, hP⟩ := h
  let e : (ι₁ → ℝ) → (ι₂ → ℝ) := fun x j => if h : ∃ i, g i = j then x h.choose else y₀ j
  have he : ∀ x, e x ∘ g = x := by
    intro x
    funext i
    have hj : ∃ i', g i' = g i := ⟨i, rfl⟩
    simp only [Function.comp_apply, e, dite_eq_left hj]
    rw [hg hj.choose_spec]
  have he0 : e (y₀ ∘ g) = y₀ := by
    funext j
    by_cases hj : ∃ i, g i = j
    · simp only [e, dite_eq_left hj, Function.comp_apply, hj.choose_spec]
    · simp only [e, dite_eq_right hj]
  have hea : ∀ x, AnalyticAt ℝ e x := by
    intro x
    refine AnalyticAt.pi (fun j => ?_)
    by_cases hj : ∃ i, g i = j
    · simp only [dite_eq_left hj]
      exact (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : ι₁ => ℝ) hj.choose).analyticAt x
    · simp only [dite_eq_right hj]
      exact analyticAt_const
  refine ⟨fun x => f (e x), fun x _ => (hf _ trivial).comp (hea x), ⟨y₀ ∘ g, ?_⟩, fun x hx => ?_⟩
  · show f (e (y₀ ∘ g)) ≠ 0
    rw [he0]
    exact hy₀
  · have h' : Q (e x ∘ g) := hP _ hx
    rwa [he x] at h'

/-- Separation is symmetric. -/
theorem Separated.symm {p₀ : V → ℂ} {x y : V} (h : Separated G p₀ x y) : Separated G p₀ y x :=
  ⟨fun hev => h.1 (hev.mono fun _ hp => by rwa [norm_sub_rev]),
    fun hev => h.2 (hev.mono fun _ hp => by rwa [norm_sub_rev])⟩

/-- **Lemma 2.3**, local form: if `p₀ ∈ M_G` is regular and every pair of non-adjacent vertices
is separated at `p₀`, then faithful regular unit-distance placements are dense in a neighbourhood
of `p₀` in `M_G`: every neighbourhood of every point of `M_G` near `p₀` contains one. -/
theorem principle_nhds {p₀ : V → ℂ} (hp : p₀ ∈ unitSet G) (hreg : IsRegular G p₀)
    (hsep : ∀ x y, x ≠ y → ¬ G.Adj x y → Separated G p₀ x y) :
    ∀ᶠ p in 𝓝[unitSet G] p₀, ∀ U ∈ 𝓝 p,
      ∃ p' ∈ U, p' ∈ unitSet G ∧ IsFaithfulC G p' ∧ IsRegular G p' := by
  classical
  obtain ⟨Ψ, hΨa, hΨ0, -, hΨM, hΨS⟩ := exists_chart hp hreg
  have hc : Tendsto Ψ (𝓝 0) (𝓝 p₀) := by
    have := hΨa.continuousAt.tendsto
    rwa [hΨ0] at this
  have hev : ∀ᶠ w in 𝓝 (0 : flexSpace G p₀),
      AnalyticAt ℝ Ψ w ∧ IsRegular G (Ψ w) ∧ Ψ w ∈ unitSet G :=
    hΨa.eventually_analyticAt.and ((hc.eventually (eventually_isRegular hreg)).and hΨM)
  obtain ⟨r, hr, hball⟩ := Metric.eventually_nhds_iff_ball.1 hev
  set B := Metric.ball (0 : flexSpace G p₀) r with hBdef
  -- the functions `g_{xy}` and `g_{xy} - 1` along the chart
  set s : Finset (V × V × Bool) :=
    Finset.univ.filter (fun k => k.1 ≠ k.2.1 ∧ ¬ G.Adj k.1 k.2.1) with hsdef
  set f : V × V × Bool → flexSpace G p₀ → ℝ :=
    fun k w => ‖Ψ w k.1 - Ψ w k.2.1‖ ^ 2 - if k.2.2 then 1 else 0 with hfdef
  have hfa : ∀ k ∈ s, AnalyticOnNhd ℝ (f k) B := by
    intro k _ w hw
    have hΨw := (hball w hw).1
    have : AnalyticAt ℝ (fun w => Ψ w k.1 - Ψ w k.2.1) w :=
      (analyticAt_apply_sub k.1 k.2.1 (Ψ w)).comp hΨw
    exact (analyticAt_norm_sq_comp this).sub analyticAt_const
  have hfne : ∀ k ∈ s, ∃ w ∈ B, f k w ≠ 0 := by
    rintro ⟨x, y, b⟩ hk
    simp only [hsdef, Finset.mem_filter, Finset.mem_univ, true_and] at hk
    by_contra! H
    have hev' : ∀ᶠ p in 𝓝[unitSet G] p₀, ‖p x - p y‖ ^ 2 - (if b then 1 else 0) = 0 :=
      (hΨS B (Metric.ball_mem_nhds 0 hr)).mono fun p ⟨w, hwB, hwp⟩ => by
        rw [← hwp]; exact H w hwB
    cases b with
    | false =>
      refine (hsep x y hk.1 hk.2).1 (hev'.mono fun p hp => ?_)
      simp only [Bool.false_eq_true, ↓reduceIte, sub_zero] at hp
      exact pow_eq_zero_iff two_ne_zero |>.1 hp
    | true =>
      refine (hsep x y hk.1 hk.2).2 (hev'.mono fun p hp => ?_)
      simp only [↓reduceIte] at hp
      exact (pow_eq_one_iff_of_nonneg (norm_nonneg _) two_ne_zero).1 (sub_eq_zero.1 hp)
  have hcont : ContinuousOn Ψ B := fun w hw => (hball w hw).1.continuousAt.continuousWithinAt
  refine (hΨS B (Metric.ball_mem_nhds 0 hr)).mono ?_
  rintro _ ⟨w₁, hw₁B, rfl⟩ U hU
  have hO : IsOpen (B ∩ Ψ ⁻¹' interior U) :=
    hcont.isOpen_inter_preimage Metric.isOpen_ball isOpen_interior
  obtain ⟨w, ⟨hwB, hwU⟩, hw⟩ := exists_forall_ne_zero
    (convex_ball (0 : flexSpace G p₀) r).isPreconnected s f hfa hfne hO Set.inter_subset_left
    ⟨w₁, hw₁B, mem_interior_iff_mem_nhds.2 hU⟩
  obtain ⟨-, hwreg, hwM⟩ := hball w hwB
  refine ⟨Ψ w, interior_subset hwU, hwM, ⟨?_, fun u v => ⟨fun h1 => ?_, fun hadj => hwM u v hadj⟩⟩,
    hwreg⟩
  · intro x y hxy
    by_contra hne
    by_cases hadj : G.Adj x y
    · have := hwM x y hadj
      rw [hxy, sub_self, norm_zero] at this
      exact zero_ne_one this
    · have hk : (x, y, false) ∈ s := by
        simp only [hsdef, Finset.mem_filter, Finset.mem_univ, true_and]; exact ⟨hne, hadj⟩
      apply hw _ hk
      simp [hfdef, hxy]
  · by_contra hadj
    by_cases huv : u = v
    · rw [huv, sub_self, norm_zero] at h1
      exact zero_ne_one h1
    · have hk : (u, v, true) ∈ s := by
        simp only [hsdef, Finset.mem_filter, Finset.mem_univ, true_and]; exact ⟨huv, hadj⟩
      apply hw _ hk
      simp [hfdef, h1]

namespace TwoLevel

variable {A : Finset V}

/-- The proof of **Theorem 8.1** from its inputs: (C1), (C2), (C4), (C6) of Theorem 5.8 (which
need only (4), `W.Nonparallel`) and the conclusion `h71` of Theorem 7.1 for all path components.
For generic parameters `p₀` is a regular point of `M_G` and every pair of distinct non-adjacent
vertices is separated at `p₀`. -/
theorem twoLevel_regular_separated_of (hG : IsCubicGirthFive G) (hA : IsMinimumSet G A)
    (hTP : ∀ Q, ¬ IsTerminalPacket G A Q) (W : HexWalk G A) (hW : W.Nonparallel)
    (h71 : Generic (fun x : Param G A → ℝ => ∀ v w : V, v ≠ w → ¬ G.Adj v w → v ∉ A →
      ¬ IsIsolate G A v → ((w ∉ A ∧ comp G A w = comp G A v) ∨ w ∈ Acirc G A) →
        Separated G (p0 W x) v w)) :
    Generic (fun x : Param G A → ℝ => p0 W x ∈ unitSet G ∧ IsRegular G (p0 W x) ∧
      ∀ u v, u ≠ v → ¬ G.Adj u v → Separated G (p0 W x) u v) := by
  classical
  -- (C1)
  have hC1 := chart_C1 hG hA W hW
  -- (C2), for all pairs of anchors in `A°`
  have hC2 : Generic (fun x => ∀ a b, a ∈ Acirc G A → b ∈ Acirc G A → a ≠ b →
      ∃ U ∈ Kcirc W x, U a ≠ U b) := by
    refine (Generic.finset_forall (univ : Finset (V × V)) (R := fun p x =>
      p.1 ∈ Acirc G A → p.2 ∈ Acirc G A → p.1 ≠ p.2 → ∃ U ∈ Kcirc W x, U p.1 ≠ U p.2)
        fun p _ => ?_).mono fun x hx a b => hx (a, b) (mem_univ _)
    by_cases h : p.1 ∈ Acirc G A ∧ p.2 ∈ Acirc G A ∧ p.1 ≠ p.2
    · exact (chart_C2 hG hA hTP W hW h.1 h.2.1 h.2.2).mono fun x hx _ _ _ => hx
    · exact Generic.of_forall fun x h1 h2 h3 => absurd ⟨h1, h2, h3⟩ h
  -- (C4), for the isolates
  have hC4 : Generic (fun x => ∀ s a b, IsIsolate G A s → a ∈ N G (Acirc G A) s →
      b ∈ Acirc G A → b ∉ N G (Acirc G A) s →
        ∃ U ∈ Kcirc W x, ⟪udir W x s, U a - U b⟫_ℝ ≠ 0) := by
    refine (Generic.finset_forall (univ : Finset (V × V × V)) (R := fun p x =>
      IsIsolate G A p.1 → p.2.1 ∈ N G (Acirc G A) p.1 → p.2.2 ∈ Acirc G A →
        p.2.2 ∉ N G (Acirc G A) p.1 → ∃ U ∈ Kcirc W x, ⟪udir W x p.1, U p.2.1 - U p.2.2⟫_ℝ ≠ 0)
          fun p _ => ?_).mono fun x hx s a b => hx (s, a, b) (mem_univ _)
    by_cases h : IsIsolate G A p.1 ∧ p.2.1 ∈ N G (Acirc G A) p.1 ∧ p.2.2 ∈ Acirc G A ∧
      p.2.2 ∉ N G (Acirc G A) p.1
    · have hT : p.1 ∈ Tset G A := by
        simp only [Tset, mem_filter, mem_univ, true_and]
        exact h.1.inT
      exact (chart_C4 hG hA hTP W hW hT h.2.1 h.2.2.1 h.2.2.2).mono fun x hx _ _ _ _ => hx
    · exact Generic.of_forall fun x h1 h2 h3 h4 => absurd ⟨h1, h2, h3, h4⟩ h
  -- (C6)
  have hC6 := chart_C6 hG hA hTP W hW
  refine (hC1.and (hC2.and (hC4.and (hC6.and h71)))).mono ?_
  rintro x ⟨⟨hp, hreg, -, hext⟩, h2, h4, ⟨h6n, h6a, h6b, h6c⟩, h7⟩
  refine ⟨hp, hreg, ?_⟩
  -- every `U ∈ K°` extends to a flex (C1)
  have hq : ∀ U ∈ Kcirc W x, ∃ q ∈ flexSpace G (p0 W x), ∀ a ∈ Acirc G A, q a = U a := by
    intro U hU
    obtain ⟨q, hq, hqU, -⟩ := hext U hU (outRoot G A) (fun P hP => outRoot_spec P hP) 0
    exact ⟨q, hq, hqU⟩
  -- (N2): an anchor of `A°` and a site outside the packets
  have hN2 : ∀ a s, a ∈ Acirc G A → IsOutside G A s → a ≠ s → ¬ G.Adj a s →
      Separated G (p0 W x) a s := by
    intro a s ha hs has hadj
    by_cases hiso : IsIsolate G A s
    · -- an isolate: the form `u_s · (U_b - U_a)`, by (5) and (C4)
      obtain ⟨b, hb⟩ := hA.1.N_nonempty hG hs.1
      have hbA : b ∈ Acirc G A := mem_Acirc_of_mem_N hG hs.2 hb
      have hb' : b ∈ N G (Acirc G A) s := by rw [N_Acirc hG hs.2]; exact hb
      have haN : a ∉ N G (Acirc G A) s := fun h => hadj (mem_N.1 h).1.symm
      obtain ⟨U, hU, hne⟩ := h4 s b a hiso hb' ha haN
      obtain ⟨q, hqf, hqU⟩ := hq U hU
      have hps : p0 W x s = udir W x s := by
        rw [p0_of_isOutside W x hs, udir_of_not W x hs.2]
      have hspoke : ⟪udir W x s, q s⟫_ℝ = ⟪udir W x s, U b⟫_ℝ := by
        have h5 := hqf s b (mem_N.1 hb).1
        rw [hps, p0_of_mem_Acirc W x hbA, sub_zero, inner_sub_right, hqU b hbA] at h5
        linarith
      refine (separated_of_first_order_unit hp hreg (x := s) (y := a) ?_ hqf ?_).symm
      · rw [hps, p0_of_mem_Acirc W x ha, sub_zero, udir_of_not W x hs.2, norm_dir W _ hs.1]
      · rw [hps, p0_of_mem_Acirc W x ha, sub_zero, inner_sub_right, hspoke, hqU a ha,
          ← inner_sub_right]
        exact hne
    · -- a site of a path component: Theorem 7.1
      exact (h7 s a has.symm (fun h => hadj h.symm) hs.1 hiso (Or.inr ha)).symm
  intro u v huv hadj
  by_cases hd : ‖p0 W x u - p0 W x v‖ = 0 ∨ ‖p0 W x u - p0 W x v‖ = 1
  swap
  · push Not at hd
    exact separated_of_dist hp hd.1 hd.2
  rcases h6n u v huv hadj hd with ⟨hu, hv⟩ | ⟨hu, hv⟩ | ⟨hu, hv⟩ | ⟨hu, hv, hc⟩ | ⟨C, hu, hv⟩ |
    ⟨C, hu, hv⟩ | ⟨C, hu, hv⟩ | ⟨hu, hv, hne⟩ | ⟨hu, hv, hne⟩
  · -- (N1)
    obtain ⟨U, hU, hne⟩ := h2 u v hu hv huv
    obtain ⟨q, hqf, hqU⟩ := hq U hU
    exact separated_of_first_order_coincident hp hreg
      (by rw [p0_of_mem_Acirc W x hu, p0_of_mem_Acirc W x hv]) hqf
      (by rw [hqU u hu, hqU v hv]; exact hne)
  · -- (N2)
    exact hN2 u v hu hv huv hadj
  · -- (N2)
    exact (hN2 v u hv hu huv.symm (fun h => hadj h.symm)).symm
  · -- (N3): Theorem 7.1
    by_cases hiso : IsIsolate G A u
    · exact absurd (eq_of_comp_eq_isIsolate hiso hc.symm).symm huv
    · exact h7 u v huv hadj hu.1 hiso (Or.inl ⟨hv.1, hc.symm⟩)
  · -- (N4)
    obtain ⟨q, hqf, hne⟩ := h6a C u v hu hv huv
    exact separated_of_first_order_coincident hp hreg
      (by rw [p0_site hG hA W x hu, p0_site hG hA W x hv]) hqf hne
  · -- (N5), a site and a corner
    obtain ⟨q, hqf, hne⟩ := h6b C u v hu hv (fun h => hadj h.symm)
    refine (separated_of_first_order_unit hp hreg (x := v) (y := u) ?_ hqf hne).symm
    rw [p0_of_isCorner W x (isCorner_of_mem hv), p0_of_isPacketSite W x (isPacketSite_of_isSiteOf hu),
      zOf_eq_of_mem hG hA x hv, zOf_eq_of_isSiteOf hG hA x hu, add_sub_cancel_left, norm_vvec]
  · -- (N5), a corner and a site
    obtain ⟨q, hqf, hne⟩ := h6b C v u hv hu hadj
    refine separated_of_first_order_unit hp hreg ?_ hqf hne
    rw [p0_of_isCorner W x (isCorner_of_mem hu), p0_of_isPacketSite W x (isPacketSite_of_isSiteOf hv),
      zOf_eq_of_mem hG hA x hu, zOf_eq_of_isSiteOf hG hA x hv, add_sub_cancel_left, norm_vvec]
  · -- (N6), a site of a packet and an anchor of `A°`
    obtain ⟨C, hC⟩ := hu.exists_pk
    obtain ⟨q, hqf, hne'⟩ := h6c C u v hC hv hne
    refine separated_of_first_order_unit hp hreg ?_ hqf hne'
    rw [p0_of_isPacketSite W x hu, p0_of_mem_Acirc W x hv, sub_zero, norm_zOf]
  · -- (N6), an anchor of `A°` and a site of a packet
    obtain ⟨C, hC⟩ := hv.exists_pk
    obtain ⟨q, hqf, hne'⟩ := h6c C v u hC hu hne
    refine (separated_of_first_order_unit hp hreg ?_ hqf hne').symm
    rw [p0_of_isPacketSite W x hv, p0_of_mem_Acirc W x hu, sub_zero, norm_zOf]

/-- **Theorem 8.1**, for one choice of walks: if `A` is a minimum set without terminal packets
and the walks `W` are compatible and carry the dense walk or its reflection on every path
component, then for generic parameters the two-level configuration `p₀` is a regular point of
`M_G` and every pair of distinct non-adjacent vertices is separated at `p₀`. The kinds (N2) for
sites of path components and (N3) are Theorem 7.1 (`twoLevel_paths_separated`), pulled back from
the parameters of `tlData W`. -/
theorem twoLevel_regular_separated (hG : IsCubicGirthFive G) (hA : IsMinimumSet G A)
    (hTP : ∀ Q, ¬ IsTerminalPacket G A Q) (W : HexWalk G A) (hW : W.Compatible)
    (hD : W.DenseOnPaths) :
    Generic (fun x : Param G A → ℝ => p0 W x ∈ unitSet G ∧ IsRegular G (p0 W x) ∧
      ∀ u v, u ≠ v → ¬ G.Adj u v → Separated G (p0 W x) u v) :=
  twoLevel_regular_separated_of hG hA hTP W hW.1 (Generic.of_comp_injective gD gD_injective
    (twoLevel_paths_separated hA.1 W (tlData W) (tlData_supportsDense hG hA hTP W hW) hD))

end TwoLevel

/-- **Theorem 8.1** (`thm:cubic`). Let `G` be a connected cubic graph of girth at least five that
is neither the Petersen graph nor the Heawood graph. Then `G` has a minimum set `A` without
terminal packets (Theorem 4.2), and the path components of `G - A` can be given the dense walk or
its reflection so that the walks are compatible. For every such choice `W` and for generic
parameters `x`, the two-level configuration `p₀ = p0 W x` is a regular point of `M_G`, every pair
of distinct non-adjacent vertices is separated at `p₀`, and consequently (Lemma 2.3, in the local
form `principle_nhds`) faithful regular unit-distance placements are dense in a neighbourhood of
`p₀` in `M_G`, and every placement near `p₀` is regular. -/
theorem thm_cubic (hG : IsCubicGirthFive G) (hP : ¬ IsPetersen G) (hH : ¬ IsHeawood G) :
    ∃ A : Finset V, IsMinimumSet G A ∧ (∀ Q, ¬ IsTerminalPacket G A Q) ∧
      (∃ W : HexWalk G A, W.Compatible ∧ W.DenseOnPaths) ∧
      ∀ W : HexWalk G A, W.Compatible → W.DenseOnPaths →
        Generic (fun x : TwoLevel.Param G A → ℝ =>
          TwoLevel.p0 W x ∈ unitSet G ∧ IsRegular G (TwoLevel.p0 W x) ∧
          (∀ u v, u ≠ v → ¬ G.Adj u v → Separated G (TwoLevel.p0 W x) u v) ∧
          (∀ᶠ p in 𝓝[unitSet G] (TwoLevel.p0 W x), ∀ U ∈ 𝓝 p,
            ∃ p' ∈ U, p' ∈ unitSet G ∧ IsFaithfulC G p' ∧ IsRegular G p') ∧
          ∀ᶠ p in 𝓝 (TwoLevel.p0 W x), IsRegular G p) := by
  obtain ⟨A, hA, hTP⟩ := exists_minimumSet_noTerminalPacket hG hP hH
  refine ⟨A, hA, hTP, exists_compatible_denseOnPaths hG hA, fun W hW hD => ?_⟩
  refine (TwoLevel.twoLevel_regular_separated hG hA hTP W hW hD).mono fun x hx => ?_
  obtain ⟨hp, hreg, hsep⟩ := hx
  exact ⟨hp, hreg, hsep, principle_nhds hp hreg hsep, eventually_isRegular hreg⟩

end FaithfulUnitDistance
