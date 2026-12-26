module

public import FaithfulUnitDistance.Collapsed.Locality
public import FaithfulUnitDistance.Collapsed.LocBasic
public import FaithfulUnitDistance.Basic.Chart
public import Mathlib.GroupTheory.CosetCover

@[expose] public section

/-!
# Summary for the later sections (Theorem 3.18 of the paper)

Let the walks be compatible, let `T' ⊆ T` be closed under mates, and suppose that `T'` contains
no packet. For generic phases:

* **(C1)** `chart_rowsIndep`, `chart_regular`, `chart_finrank`, `chart_finrank_K`,
  `chart_existsUnique_flex`, `chart_anchorPart_mem`: the rows of `T'` are independent; `p₀` is
  regular and the flex space has dimension `2|V| - |E| = dim K + c`; every element of `K` and every
  choice of one tangential velocity per component is realised by a unique flex.
* **(C2)** `chart_separation`: two distinct anchors are separated by some `U ∈ K(T')`.
* **(C3)** `chart_locality_a`, `chart_locality_a_span`, `chart_locality_b`: locality
  (Theorem 3.17).
* **(C4)** `chart_outsider`: `u_t · (U_a - U_x)` is non-zero on `K(T')`.
* **(C5)** `chart_add_single`, `chart_add_single_free`, `chart_add_single_one`: adding `ξ[x]`.
* The last sentence: `chart_simultaneous` (abstract form), `chart_simultaneous_loads`: finitely
  many such conditions hold simultaneously for generic phases and all `U ∈ K(T')` outside a finite
  union of proper subspaces.

The remark after the theorem (packets present): `remark_separation_T`, `remark_packet_equal`,
`remark_packet_load`, `remark_outsider_T`; the set `packetFreeSet` of elements of `T` that are
not sites of a packet is closed under mates and contains no packet
(`closedUnderMates_packetFreeSet`, `packetFreeSet_noPacket`); omitting further whole
components keeps both hypotheses (`noPacket_mono`, `closedUnderMates_filter_comp`); and `K(T')` depends only on the phases of the components meeting `T'`
(`Kspace_congr_phase`).

**Hypotheses.** Where the paper's proof does not use compatibility (all items except (C3)) the
statements assume only (4) (`W.Nonparallel`; a compatible choice satisfies it by
`HexWalk.Compatible.1`), and closure under mates is assumed only in (C3). The genericity is over
the phases `Phase G A` (for (C3), over the phases and the extra parameters `κ`).
-/

namespace FaithfulUnitDistance

open SimpleGraph Finset Complex
open scoped InnerProductSpace ComplexConjugate

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
  {A : Finset V}

/-! ## (C1) -/

/-- **(C1)** The rows belonging to `T'` are linearly independent for generic phases. -/
theorem chart_rowsIndep (hG : IsCubicGirthFive G) (hA : IsMinimumSet G A) (W : HexWalk G A)
    (hW : W.Nonparallel) {T' : Finset V} (hT' : T' ⊆ Tset G A) :
    Generic (fun φ : Phase G A => RowsIndep G A (W.dir φ) T') :=
  (rowsIndep_generic hG hA W hW).mono fun _ h => h.mono hT'

/-- **(C1)** For `T' = T`: the collapsed configuration is regular for generic phases. -/
theorem chart_regular (hG : IsCubicGirthFive G) (hA : IsMinimumSet G A) (W : HexWalk G A)
    (hW : W.Nonparallel) : Generic (fun φ : Phase G A => IsRegular G (W.p0 φ)) :=
  isRegular_p0_generic hG hA W hW

/-- **(C1)** For generic phases `p₀` is a regular point of `M_G`, where the unit-length
configurations form a manifold whose tangent space, the flex space, has dimension
`2|V| - |E|`. -/
theorem chart_finrank (hG : IsCubicGirthFive G) (hA : IsMinimumSet G A) (W : HexWalk G A)
    (hW : W.Nonparallel) :
    Generic (fun φ : Phase G A => W.p0 φ ∈ unitSet G ∧ IsRegular G (W.p0 φ) ∧
      Module.finrank ℝ (flexSpace G (W.p0 φ)) = 2 * Fintype.card V - Fintype.card G.edgeSet) :=
  (isRegular_p0_generic hG hA W hW).mono fun φ h =>
    ⟨W.p0_mem_unitSet hG hA.1 φ, h, finrank_flexSpace h⟩

/-- **(C1)** Every element of `K` and every choice of one tangential velocity per component (at
a site `r C` of each component `C` containing a site) is realised by a unique flex. -/
theorem chart_existsUnique_flex (hG : IsCubicGirthFive G) (hA : IsMinimumSet G A)
    (W : HexWalk G A) (φ : Phase G A) {U : V → ℂ}
    (hU : U ∈ Kspace G A (W.dir φ) (Tset G A))
    (r : (forestGraph G A).ConnectedComponent → V)
    (hr : ∀ C, (∃ s, s ∉ A ∧ comp G A s = C) → r C ∉ A ∧ comp G A (r C) = C)
    (Y : (forestGraph G A).ConnectedComponent → ℝ) :
    ∃! q, q ∈ flexSpace G (W.p0 φ) ∧ anchorPart A q = U ∧
      ∀ C, (∃ s, s ∉ A ∧ comp G A s = C) → ⟪Complex.I * W.dir φ (r C), q (r C)⟫_ℝ = Y C :=
  W.existsUnique_flex hG hA.1 φ hU r hr Y

/-- **(C1)** The anchor velocities of a flex form an element of `K`. -/
theorem chart_anchorPart_mem (hG : IsCubicGirthFive G) (hA : IsMinimumSet G A)
    (W : HexWalk G A) (φ : Phase G A) {q : V → ℂ} (hq : q ∈ flexSpace G (W.p0 φ)) :
    anchorPart A q ∈ Kspace G A (W.dir φ) (Tset G A) :=
  W.anchorPart_mem_Kspace hG hA.1 φ hq

open scoped Classical in
/-- **(C1)** `dim (flex space) = dim K + c`, where `c` is the number of components of `G - A`
(the components of the forest that contain a site): a flex is determined by its anchor part in `K`
and one tangential velocity per component. -/
theorem chart_finrank_K (hG : IsCubicGirthFive G) (hA : IsMinimumSet G A) (W : HexWalk G A)
    (φ : Phase G A) :
    Module.finrank ℝ (flexSpace G (W.p0 φ)) =
      Module.finrank ℝ (Kspace G A (W.dir φ) (Tset G A)) +
        Fintype.card {C : (forestGraph G A).ConnectedComponent // ∃ s, s ∉ A ∧ comp G A s = C} := by
  classical
  let r : (forestGraph G A).ConnectedComponent → V := fun C =>
    if h : ∃ s, s ∉ A ∧ comp G A s = C then h.choose else C.exists_rep.choose
  have hr : ∀ C, (∃ s, s ∉ A ∧ comp G A s = C) → r C ∉ A ∧ comp G A (r C) = C := fun C h => by
    simp only [r, dif_pos h]
    exact h.choose_spec
  let Φ : flexSpace G (W.p0 φ) →ₗ[ℝ] Kspace G A (W.dir φ) (Tset G A) ×
      ({C : (forestGraph G A).ConnectedComponent // ∃ s, s ∉ A ∧ comp G A s = C} → ℝ) :=
    { toFun := fun q => (⟨anchorPart A q, W.anchorPart_mem_Kspace hG hA.1 φ q.2⟩,
        fun C => ⟪Complex.I * W.dir φ (r C.1), (q : V → ℂ) (r C.1)⟫_ℝ)
      map_add' := fun q q' => by
        refine Prod.ext (Subtype.ext (funext fun v => ?_)) (funext fun C => ?_)
        · simp only [anchorPart, Submodule.coe_add, Pi.add_apply, Prod.fst_add]
          split_ifs <;> simp
        · simp only [Submodule.coe_add, Pi.add_apply, inner_add_right, Prod.snd_add]
      map_smul' := fun c q => by
        refine Prod.ext (Subtype.ext (funext fun v => ?_)) (funext fun C => ?_)
        · simp only [anchorPart, Submodule.coe_smul, Pi.smul_apply, Prod.smul_fst,
            RingHom.id_apply]
          split_ifs <;> simp
        · simp only [Submodule.coe_smul, Pi.smul_apply, real_inner_smul_right, Prod.smul_snd,
            RingHom.id_apply, smul_eq_mul] }
  have hbij : Function.Bijective Φ := by
    constructor
    · intro q q' h
      have h1 := congrArg Prod.fst h
      have h2 := congrArg Prod.snd h
      obtain ⟨q₀, -, huniq⟩ := W.existsUnique_flex hG hA.1 φ
        (W.anchorPart_mem_Kspace hG hA.1 φ q.2) r hr
        (fun C => ⟪Complex.I * W.dir φ (r C), (q : V → ℂ) (r C)⟫_ℝ)
      have hA' : anchorPart A (q' : V → ℂ) = anchorPart A (q : V → ℂ) :=
        (congrArg Subtype.val h1).symm
      have hY' : ∀ C, (∃ s, s ∉ A ∧ comp G A s = C) →
          ⟪Complex.I * W.dir φ (r C), (q' : V → ℂ) (r C)⟫_ℝ =
            ⟪Complex.I * W.dir φ (r C), (q : V → ℂ) (r C)⟫_ℝ :=
        fun C hC => (congrFun h2 ⟨C, hC⟩).symm
      have e1 := huniq q ⟨q.2, rfl, fun C _ => rfl⟩
      have e2 := huniq q' ⟨q'.2, hA', hY'⟩
      exact Subtype.ext (e1.trans e2.symm)
    · rintro ⟨U, Y⟩
      obtain ⟨q, ⟨hq, hU, hY⟩, -⟩ := W.existsUnique_flex hG hA.1 φ U.2 r hr
        (fun C => if h : ∃ s, s ∉ A ∧ comp G A s = C then Y ⟨C, h⟩ else 0)
      refine ⟨⟨q, hq⟩, Prod.ext (Subtype.ext hU) (funext fun C => ?_)⟩
      have := hY C.1 C.2
      simp only [dif_pos C.2] at this
      exact this
  rw [(LinearEquiv.ofBijective Φ hbij).finrank_eq, Module.finrank_prod,
    Module.finrank_fintype_fun_eq_card]

/-! ## (C2) -/

/-- **(C2)** For generic phases, any two distinct anchors are separated by some `U ∈ K(T')`. -/
theorem chart_separation (hG : IsCubicGirthFive G) (hA : IsMinimumSet G A) (W : HexWalk G A)
    (hW : W.Nonparallel) {T' : Finset V} (hT' : T' ⊆ Tset G A)
    (hnp : ∀ Q, IsPacket G A Q → ¬ ContainsPacket G T' Q) {x y : V} (hx : x ∈ A) (hy : y ∈ A)
    (hxy : x ≠ y) :
    Generic (fun φ : Phase G A => ∃ U ∈ Kspace G A (W.dir φ) T', U x ≠ U y) :=
  separation hG hA W hW hT' hx hy hxy fun ⟨Q, hQ, hQT, _, _⟩ => hnp Q hQ hQT

/-! ## (C3) -/

/-- **(C3)**, terminals of `P` in `T'` (Theorem 3.17(a)). -/
theorem chart_locality_a (hG : IsCubicGirthFive G) (hA : IsMinimumSet G A) (W : HexWalk G A)
    (hW : W.Compatible) {T' : Finset V} (hT' : T' ⊆ Tset G A) (hcl : ClosedUnderMates G A T')
    (hnp : ∀ Q, IsPacket G A Q → ¬ ContainsPacket G T' Q)
    {s₀ sₘ a a' b b' : V} (hm : AreMates G A s₀ sₘ) (ha : PiEdge G A s₀ a a')
    (hb : PiEdge G A sₘ b b') (hs₀ : s₀ ∈ T') (hsₘ : sₘ ∈ T')
    {κ : Type} [Fintype κ] (L : ℝ → (κ → ℝ) → V → ℂ)
    (hL : AnalyticOnNhd ℝ (fun x : Option κ → ℝ => L (x none) (fun j => x (some j))) Set.univ)
    (hsupp : ∀ φP θ v, v ∉ A → L φP θ v = 0)
    (hspan : ∃ (φP : ℝ) (θ : κ → ℝ), L φP θ ∉ Submodule.span ℝ
      {termRow (Complex.exp (↑φP * Complex.I) * W.u s₀) a a',
        termRow (Complex.exp (↑φP * Complex.I) * W.u sₘ) b b'}) :
    Generic (fun x : ((forestGraph G A).ConnectedComponent ⊕ κ) → ℝ =>
      ¬ VanishesOn A (L (x (.inl (comp G A s₀))) (fun j => x (.inr j)))
        (Kspace G A (W.dir (fun C => x (.inl C))) T')) :=
  locality_a hG hA W hW hT' hcl hnp hm ha hb hs₀ hsₘ L hL hsupp hspan

/-- **(C3)**, the converse in (a): loads in the span of the two rows of `P` vanish on `K(T')`
for all phases. -/
theorem chart_locality_a_span {T' : Finset V} {s₀ sₘ a a' b b' : V} (W : HexWalk G A)
    (ha : PiEdge G A s₀ a a') (hb : PiEdge G A sₘ b b') (hs₀ : s₀ ∈ T') (hsₘ : sₘ ∈ T')
    (φ : Phase G A) {L : V → ℂ}
    (hL : L ∈ Submodule.span ℝ {termRow (W.dir φ s₀) a a', termRow (W.dir φ sₘ) b b'}) :
    VanishesOn A L (Kspace G A (W.dir φ) T') :=
  locality_a_span W ha hb hs₀ hsₘ φ hL

/-- **(C3)**, terminals of `P` not in `T'` (Theorem 3.17(b)). -/
theorem chart_locality_b (hG : IsCubicGirthFive G) (hA : IsMinimumSet G A) (W : HexWalk G A)
    (hW : W.Compatible) {T' : Finset V} (hT' : T' ⊆ Tset G A) (hcl : ClosedUnderMates G A T')
    (hnp : ∀ Q, IsPacket G A Q → ¬ ContainsPacket G T' Q)
    {s₀ sₘ : V} (hm : AreMates G A s₀ sₘ) (hs₀ : s₀ ∉ T') (hsₘ : sₘ ∉ T')
    {κ : Type} [Fintype κ] (L : ℝ → (κ → ℝ) → V → ℂ)
    (hL : AnalyticOnNhd ℝ (fun x : Option κ → ℝ => L (x none) (fun j => x (some j))) Set.univ)
    (hsupp : ∀ φP θ v, v ∉ A → L φP θ v = 0) (hne : ∃ (φP : ℝ) (θ : κ → ℝ), L φP θ ≠ 0) :
    Generic (fun x : ((forestGraph G A).ConnectedComponent ⊕ κ) → ℝ =>
      ¬ VanishesOn A (L (x (.inl (comp G A s₀))) (fun j => x (.inr j)))
        (Kspace G A (W.dir (fun C => x (.inl C))) T')) :=
  locality_b hG hA W hW hT' hcl hnp hm hs₀ hsₘ L hL hsupp hne

/-! ## (C4) -/

/-- **(C4)** If `t ∈ T'`, `a ∈ N_t` and `x ∈ A \ N_t`, then `u_t · (U_a - U_x)` is non-zero on
`K(T')` for generic phases. -/
theorem chart_outsider (hG : IsCubicGirthFive G) (hA : IsMinimumSet G A) (W : HexWalk G A)
    (hW : W.Nonparallel) {T' : Finset V} (hT' : T' ⊆ Tset G A)
    (hnp : ∀ Q, IsPacket G A Q → ¬ ContainsPacket G T' Q) {t a x : V} (ht : t ∈ T')
    (ha : a ∈ N G A t) (hx : x ∈ A) (hxN : x ∉ N G A t) :
    Generic (fun φ : Phase G A =>
      ∃ U ∈ Kspace G A (W.dir φ) T', ⟪W.dir φ t, U a - U x⟫_ℝ ≠ 0) :=
  outsider hG hA W hW hT' ht ha hx hxN fun ⟨Q, hQ, hQT, _, _⟩ => hnp Q hQ hQT

/-! ## (C5) -/

/-- **(C5)** If `U ∈ K(T')`, `x ∈ A` and `u_t · ξ = 0` for all `t ∈ T'` adjacent to `x`, then
`U + ξ[x] ∈ K(T')`. This holds for all directions. -/
theorem chart_add_single {u : V → ℂ} {T' : Finset V} {U : V → ℂ} (hU : U ∈ Kspace G A u T')
    {x : V} (hx : x ∈ A) {ξ : ℂ} (hξ : ∀ t ∈ T', G.Adj x t → ⟪u t, ξ⟫_ℝ = 0) :
    U + single x ξ ∈ Kspace G A u T' := by
  obtain ⟨h1, h2⟩ := hU
  refine ⟨fun v hv => ?_, fun t ht a ha b hb => ?_⟩
  · have hvx : v ≠ x := fun h => hv (h ▸ hx)
    simp [h1 v hv, single, Pi.single_apply, hvx]
  · have hsplit : (U + single x ξ) a - (U + single x ξ) b =
        (U a - U b) + (single x ξ a - single x ξ b) := by
      simp only [Pi.add_apply]; abel
    rw [hsplit, inner_add_right, h2 t ht a ha b hb, zero_add]
    have hxt : x ∈ N G A t → ⟪u t, ξ⟫_ℝ = 0 := fun h =>
      hξ t ht (by unfold N at h; rw [Finset.mem_filter, SimpleGraph.mem_neighborFinset] at h
                  exact h.1.symm)
    by_cases hax : a = x <;> by_cases hbx : b = x
    · simp [single, hax, hbx]
    · subst hax
      simp only [single, Pi.single_apply, if_pos rfl, if_neg hbx, sub_zero]
      exact hxt ha
    · subst hbx
      simp only [single, Pi.single_apply, if_pos rfl, if_neg hax, zero_sub, inner_neg_right,
        neg_eq_zero]
      exact hxt hb
    · simp [single, Pi.single_apply, hax, hbx]

/-- **(C5)** The velocity of an anchor adjacent to no element of `T'` can be prescribed
arbitrarily without changing the others. -/
theorem chart_add_single_free {u : V → ℂ} {T' : Finset V} {U : V → ℂ}
    (hU : U ∈ Kspace G A u T') {x : V} (hx : x ∈ A) (hfree : ∀ t ∈ T', ¬ G.Adj x t) (ξ : ℂ) :
    U + single x ξ ∈ Kspace G A u T' :=
  chart_add_single hU hx fun t ht h => absurd h (hfree t ht)

/-- **(C5)** If the anchor `x` is adjacent to exactly one element `t` of `T'`, the component of its
velocity along `J u_t` can be prescribed arbitrarily without changing the others. -/
theorem chart_add_single_one {u : V → ℂ} {T' : Finset V} {U : V → ℂ}
    (hU : U ∈ Kspace G A u T') {x t : V} (hx : x ∈ A) (ht : t ∈ T') (hxt : G.Adj x t)
    (hone : ∀ t' ∈ T', G.Adj x t' → t' = t) (r : ℝ) :
    U + single x (r • (Complex.I * u t)) ∈ Kspace G A u T' := by
  refine chart_add_single hU hx fun t' ht' h => ?_
  rw [hone t' ht' h, real_inner_smul_right, Complex.inner]
  simp only [Complex.mul_re, Complex.mul_im, Complex.conj_re, Complex.conj_im, Complex.I_re,
    Complex.I_im]
  ring

/-! ## Finitely many conditions simultaneously -/

/-- **The last sentence of Theorem 3.18**, abstract form: if finitely many subspaces `S i x` are
generically proper in `K x` (that is, each condition `U ∉ S i x` is non-trivial on `K x`), then for
generic parameters all `U ∈ K x` outside the finite union of the proper subspaces `K x ⊓ S i x`
satisfy all conditions, and such `U` exist. -/
theorem chart_simultaneous {ι' : Type*} [Fintype ι'] {ι : Type*} [Fintype ι]
    (K : (ι' → ℝ) → Submodule ℝ (V → ℂ)) (S : ι → (ι' → ℝ) → Submodule ℝ (V → ℂ))
    (hS : ∀ i, Generic (fun x => ¬ K x ≤ S i x)) :
    Generic (fun x => (∀ i, K x ⊓ S i x < K x) ∧ ∃ U ∈ K x, ∀ i, U ∉ S i x) := by
  classical
  refine (Generic.finset_forall Finset.univ fun i _ => hS i).mono fun x hx => ?_
  refine ⟨fun i => lt_of_le_of_ne inf_le_left fun h => hx i (Finset.mem_univ i)
    (h ▸ inf_le_right), ?_⟩
  by_contra hno
  push Not at hno
  have hcov : ⋃ i, ((S i x).comap (K x).subtype : Set (K x)) = Set.univ := by
    refine Set.eq_univ_of_forall fun U => ?_
    obtain ⟨i, hi⟩ := hno U U.2
    exact Set.mem_iUnion.2 ⟨i, hi⟩
  obtain ⟨i, hi⟩ := Subspace.exists_eq_top_of_iUnion_eq_univ hcov
  apply hx i (Finset.mem_univ i)
  intro U hU
  have : (⟨U, hU⟩ : K x) ∈ (S i x).comap (K x).subtype := by rw [hi]; trivial
  exact this

/-- The pairing with a load as a linear form. -/
noncomputable def pairingLM (A : Finset V) (L : V → ℂ) : (V → ℂ) →ₗ[ℝ] ℝ where
  toFun U := pairing A L U
  map_add' U U' := by
    simp only [pairing, Pi.add_apply, inner_add_right, Finset.sum_add_distrib]
  map_smul' c U := by
    simp only [pairing, Pi.smul_apply, real_inner_smul_right, RingHom.id_apply, smul_eq_mul,
      Finset.mul_sum]

/-- **The last sentence of Theorem 3.18** for loads, as in (C2)–(C4): for finitely many loads,
each of which is generically non-zero on `K(T')`, generic phases and all `U ∈ K(T')` outside a
finite union of proper subspaces make all of them non-zero simultaneously. -/
theorem chart_simultaneous_loads {ι' : Type*} [Fintype ι'] (u : (ι' → ℝ) → V → ℂ)
    {T' : Finset V} {ι : Type*} [Fintype ι] (L : ι → (ι' → ℝ) → V → ℂ)
    (hL : ∀ i, Generic (fun x => ¬ VanishesOn A (L i x) (Kspace G A (u x) T'))) :
    Generic (fun x =>
      (∀ i, Kspace G A (u x) T' ⊓ LinearMap.ker (pairingLM A (L i x)) < Kspace G A (u x) T') ∧
      ∃ U ∈ Kspace G A (u x) T', ∀ i, pairing A (L i x) U ≠ 0) := by
  refine (chart_simultaneous (fun x => Kspace G A (u x) T')
    (fun i x => LinearMap.ker (pairingLM A (L i x))) fun i => (hL i).mono fun x hx h => ?_).mono
    fun x hx => ⟨hx.1, ?_⟩
  · exact hx fun U hU => h hU
  · obtain ⟨U, hU, hne⟩ := hx.2
    exact ⟨U, hU, fun i h => hne i h⟩

/-! ## The remark after Theorem 3.18 -/

/-- Packet sites lie in `T`, so `T` contains every packet. -/
theorem containsPacket_Tset (hG : IsCubicGirthFive G) (hA : IsMinimumSet G A) {Q : Finset V}
    (hQ : IsPacket G A Q) : ContainsPacket G (Tset G A) Q := by
  intro a ha b hb hab t hat hbt
  exact Finset.mem_filter.2 ⟨Finset.mem_univ t, hQ.inT_site hG hA ha hb hab hat hbt⟩

/-- **Remark after Theorem 3.18.** On `K = K(T)` two anchors that lie in no common packet are
separated for generic phases (walks satisfying (4) suffice). -/
theorem remark_separation_T (hG : IsCubicGirthFive G) (hA : IsMinimumSet G A) (W : HexWalk G A)
    (hW : W.Nonparallel) {x y : V} (hx : x ∈ A) (hy : y ∈ A) (hxy : x ≠ y)
    (h : ¬ ∃ Q, IsPacket G A Q ∧ x ∈ Q ∧ y ∈ Q) :
    Generic (fun φ : Phase G A => ∃ U ∈ Kspace G A (W.dir φ) (Tset G A), U x ≠ U y) :=
  separation hG hA W hW subset_rfl hx hy hxy fun ⟨Q, hQ, _, hxQ, hyQ⟩ => h ⟨Q, hQ, hxQ, hyQ⟩

/-- **Remark after Theorem 3.18.** Two anchors in a common packet have equal velocities for every
element of `K`, for generic phases. -/
theorem remark_packet_equal (hG : IsCubicGirthFive G) (hA : IsMinimumSet G A) (W : HexWalk G A)
    (hW : W.Nonparallel) {Q : Finset V} (hQ : IsPacket G A Q) {x y : V} (hx : x ∈ Q)
    (hy : y ∈ Q) :
    Generic (fun φ : Phase G A => ∀ U ∈ Kspace G A (W.dir φ) (Tset G A), U x = U y) :=
  separation_of_packet hG hA W hW subset_rfl hQ (containsPacket_Tset hG hA hQ) hx hy

/-- **Remark after Theorem 3.18.** Locality fails on `K` for loads involving two anchors of one
packet: `w[x] - w[y]` vanishes on `K` for generic phases. -/
theorem remark_packet_load (hG : IsCubicGirthFive G) (hA : IsMinimumSet G A) (W : HexWalk G A)
    (hW : W.Nonparallel) {Q : Finset V} (hQ : IsPacket G A Q) {x y : V} (hx : x ∈ Q)
    (hy : y ∈ Q) (w : ℂ) :
    Generic (fun φ : Phase G A =>
      VanishesOn A (single x w - single y w) (Kspace G A (W.dir φ) (Tset G A))) := by
  refine (remark_packet_equal hG hA W hW hQ hx hy).mono fun φ h U hU => ?_
  rw [pairing_sub, pairing_single (hQ.subset hx), pairing_single (hQ.subset hy), h U hU,
    sub_self]

/-- **Remark after Theorem 3.18.** On `K = K(T)` the form `u_t · (U_a - U_x)` is non-zero for
generic phases unless `x` lies in a packet with two anchors of `N_t` (walks satisfying (4)
suffice). -/
theorem remark_outsider_T (hG : IsCubicGirthFive G) (hA : IsMinimumSet G A) (W : HexWalk G A)
    (hW : W.Nonparallel) {t a x : V} (ht : t ∈ Tset G A) (ha : a ∈ N G A t) (hx : x ∈ A)
    (hxN : x ∉ N G A t) (h : ¬ ∃ Q, IsPacket G A Q ∧ x ∈ Q ∧ 2 ≤ (Q ∩ N G A t).card) :
    Generic (fun φ : Phase G A =>
      ∃ U ∈ Kspace G A (W.dir φ) (Tset G A), ⟪W.dir φ t, U a - U x⟫_ℝ ≠ 0) :=
  outsider hG hA W hW subset_rfl ht ha hx hxN fun ⟨Q, hQ, _, hxQ, h2⟩ => h ⟨Q, hQ, hxQ, h2⟩

variable (G A) in
/-- The elements of `T` that are not sites of a packet. -/
noncomputable def packetFreeSet : Finset V := by
  classical exact (Tset G A).filter fun s => ¬ ∃ Q, IsPacket G A Q ∧
    ∃ a ∈ Q, ∃ b ∈ Q, a ≠ b ∧ G.Adj a s ∧ G.Adj b s

theorem mem_packetFreeSet {s : V} : s ∈ packetFreeSet G A ↔ s ∈ Tset G A ∧
    ¬ ∃ Q, IsPacket G A Q ∧ ∃ a ∈ Q, ∃ b ∈ Q, a ≠ b ∧ G.Adj a s ∧ G.Adj b s := by
  classical
  unfold packetFreeSet
  exact Finset.mem_filter

theorem packetFreeSet_subset : packetFreeSet G A ⊆ Tset G A := fun _ hs =>
  (mem_packetFreeSet.1 hs).1

/-- **Remark after Theorem 3.18.** `packetFreeSet` contains no packet. -/
theorem packetFreeSet_noPacket (hG : IsCubicGirthFive G) :
    ∀ Q, IsPacket G A Q → ¬ ContainsPacket G (packetFreeSet G A) Q := by
  intro Q hQ hQT
  obtain ⟨a, b, hab, hQab⟩ : ∃ a b, a ≠ b ∧ a ∈ Q ∧ b ∈ Q := by
    have h1 : 1 < Q.card := by rw [hQ.card]; norm_num
    obtain ⟨a, ha, b, hb, hab⟩ := Finset.one_lt_card.1 h1
    exact ⟨a, b, hab, ha, hb⟩
  obtain ⟨t, hat, hbt⟩ := hQ.site a hQab.1 b hQab.2 hab
  have ht := hQT a hQab.1 b hQab.2 hab t hat hbt
  exact (mem_packetFreeSet.1 ht).2 ⟨Q, hQ, a, hQab.1, b, hQab.2, hab, hat, hbt⟩

/-- **Remark after Theorem 3.18** (with Lemma 3.9): `packetFreeSet` is closed under mates. -/
theorem closedUnderMates_packetFreeSet (hG : IsCubicGirthFive G) (hA : IsMinimumSet G A) :
    ClosedUnderMates G A (packetFreeSet G A) := by
  classical
  intro t ht t' htt'
  refine mem_packetFreeSet.2 ⟨Finset.mem_filter.2 ⟨Finset.mem_univ _,
    htt'.2.1.1, le_of_eq htt'.2.1.2⟩, ?_⟩
  rintro ⟨Q, hQ, a, ha, b, hb, hab, hat', hbt'⟩
  rcases hQ.structure hG hA with hiso | ⟨_, hmates⟩
  · have h1 := (hiso a ha b hb hab t' hat' hbt').2
    rw [htt'.2.1.2] at h1
    exact one_ne_zero h1
  · -- the two anchors of `Q` other than `a, b`
    have hcard : ((Q.erase a).erase b).card = 2 := by
      rw [Finset.card_erase_of_mem (Finset.mem_erase.2 ⟨hab.symm, hb⟩),
        Finset.card_erase_of_mem ha, hQ.card]
    obtain ⟨c, d, hcd, hQcd⟩ := Finset.card_eq_two.1 hcard
    have hc : c ∈ (Q.erase a).erase b := by rw [hQcd]; simp
    have hd : d ∈ (Q.erase a).erase b := by rw [hQcd]; simp
    obtain ⟨hcb, hc'⟩ := Finset.mem_erase.1 hc
    obtain ⟨hca, hcQ⟩ := Finset.mem_erase.1 hc'
    obtain ⟨hdb, hd'⟩ := Finset.mem_erase.1 hd
    obtain ⟨hda, hdQ⟩ := Finset.mem_erase.1 hd'
    obtain ⟨s, hcs, hds⟩ := hQ.site c hcQ d hdQ hcd
    have hm : AreMates G A t' s := hmates a ha b hb c hcQ d hdQ hab (Ne.symm hca) (Ne.symm hda)
      (Ne.symm hcb) (Ne.symm hdb) hcd t' s hat' hbt' hcs hds
    have hts : t = s := (existsUnique_mate hG hA.1 htt'.2.1).unique htt'.symm hm
    apply (mem_packetFreeSet.1 ht).2
    exact ⟨Q, hQ, c, hcQ, d, hdQ, hcd, hts ▸ hcs, hts ▸ hds⟩

/-- **Remark after Theorem 3.18.** Omitting elements keeps the absence of packets. -/
theorem noPacket_mono {T' T'' : Finset V} (hsub : T'' ⊆ T')
    (hnp : ∀ Q, IsPacket G A Q → ¬ ContainsPacket G T' Q) :
    ∀ Q, IsPacket G A Q → ¬ ContainsPacket G T'' Q :=
  fun Q hQ hQT => hnp Q hQ fun a ha b hb hab t hat hbt => hsub (hQT a ha b hb hab t hat hbt)

/-- **Remark after Theorem 3.18.** Omitting whole components (further path components and
isolates) keeps closure under mates. -/
theorem closedUnderMates_filter_comp {T' : Finset V} (hcl : ClosedUnderMates G A T')
    (p : (forestGraph G A).ConnectedComponent → Prop) [DecidablePred p] :
    ClosedUnderMates G A (T'.filter fun s => p (comp G A s)) := by
  intro t ht t' htt'
  rw [Finset.mem_filter] at ht ⊢
  exact ⟨hcl t ht.1 t' htt', htt'.2.2.2 ▸ ht.2⟩

/-- **Remark after Theorem 3.18.** The defining rows of `K(T')` depend only on the phases of the
components that meet `T'`. -/
theorem Kspace_congr_phase (W : HexWalk G A) {T' : Finset V} {φ φ' : Phase G A}
    (h : ∀ t ∈ T', φ (comp G A t) = φ' (comp G A t)) :
    Kspace G A (W.dir φ) T' = Kspace G A (W.dir φ') T' := by
  ext U
  simp only [Kspace, Submodule.mem_mk, AddSubmonoid.mem_mk, AddSubsemigroup.mem_mk,
    Set.mem_setOf_eq]
  have hd : ∀ t ∈ T', W.dir φ t = W.dir φ' t := fun t ht => by
    unfold HexWalk.dir; rw [h t ht]
  constructor
  · rintro ⟨h1, h2⟩
    exact ⟨h1, fun t ht a ha b hb => by rw [← hd t ht]; exact h2 t ht a ha b hb⟩
  · rintro ⟨h1, h2⟩
    exact ⟨h1, fun t ht a ha b hb => by rw [hd t ht]; exact h2 t ht a ha b hb⟩

end FaithfulUnitDistance
