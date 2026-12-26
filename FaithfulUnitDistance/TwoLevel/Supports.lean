module

public import FaithfulUnitDistance.DenseWalk.Instance
public import FaithfulUnitDistance.Anchors.Defs
public import FaithfulUnitDistance.TwoLevel.Chart

@[expose] public section

/-!
# The two-level configuration supports Sections 6–7

For a minimum set without terminal packets and compatible walks, the two-level configuration of
Definition 5.1 gives, on every path component carrying the dense walk or its reflection, a
`DenseSetting` (Theorem 5.8 in the form used by Sections 6–7).

The data `tlData W` are those of Definition 5.1 (`TwoLevel.p0`), with the parameter space
`ℝ^Param` re-indexed by `Option (Fin |Param|)` (the field `TwoLevelData.ι` lives in `Type`); the
coordinate `none` is a dummy coordinate, used only as the value of `tlDir` at finsets that are not
packets. The field `extend` comes from (C1) (`chart_C1_extend`), `locality` from (C3)
(`chart_C3'`), `extend_load` from (C5) (`chart_C5_load`), `regular` from Proposition 5.5 (a).
-/

namespace FaithfulUnitDistance

open SimpleGraph Finset Complex
open scoped InnerProductSpace ComplexConjugate

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]

namespace TwoLevel

variable {A : Finset V}

/-! ### Path components -/

section Path

variable {m : ℕ} {s : ℕ → V}

theorem pc_not_mem (hP : IsPathComponent (G := G) A m s) {l : ℕ} (hl : l ≤ m) :
    s l ∉ A := by
  rcases lt_or_eq_of_le hl with h | rfl
  · exact (hP.adj l h).2.1
  · exact hP.terminal_last.1

theorem pc_fadj_pred (hP : IsPathComponent (G := G) A m s) {l : ℕ} (h0 : 0 < l)
    (hl : l ≤ m) : (forestGraph G A).Adj (s l) (s (l - 1)) := by
  have h := hP.adj (l - 1) (by omega)
  rw [Nat.sub_add_cancel h0] at h
  exact h.symm

theorem pc_exists_fadj (hP : IsPathComponent (G := G) A m s) {l : ℕ} (hl : l ≤ m) :
    ∃ w, (forestGraph G A).Adj (s l) w := by
  rcases lt_or_eq_of_le hl with h | rfl
  · exact ⟨_, hP.adj l h⟩
  · exact ⟨_, pc_fadj_pred hP (by have := hP.one_le; omega) le_rfl⟩

theorem pc_not_isPacketSite (hP : IsPathComponent (G := G) A m s) {l : ℕ}
    (hl : l ≤ m) : ¬ IsPacketSite G A (s l) := fun h => by
  obtain ⟨w, hw⟩ := pc_exists_fadj hP hl
  exact hw.2.2 (h.isIsolate.mem_of_adj hw.1)

theorem pc_isOutside (hP : IsPathComponent (G := G) A m s) {l : ℕ} (hl : l ≤ m) :
    IsOutside G A (s l) :=
  ⟨pc_not_mem hP hl, pc_not_isPacketSite hP hl⟩

theorem pc_comp_eq (hP : IsPathComponent (G := G) A m s) {l : ℕ} (hl : l ≤ m) :
    comp G A (s l) = comp G A (s 0) := by
  induction l with
  | zero => rfl
  | succ l ih =>
    rw [← ih (by omega)]
    exact (ConnectedComponent.connectedComponentMk_eq_of_adj (hP.adj l (by omega))).symm

theorem pc_ne_of_ne (hP : IsPathComponent (G := G) A m s) {l l' : ℕ} (hl : l ≤ m)
    (hl' : l' ≤ m) (h : l ≠ l') : s l ≠ s l' := fun e => h (hP.injOn l hl l' hl' e)

theorem pc_degree_le (hG : IsCubicGirthFive G) (hA : IsAnchorSet G A)
    (hP : IsPathComponent (G := G) A m s) {l : ℕ} (hl : l ≤ m) :
    (forestGraph G A).degree (s l) ≤ 2 := by
  have hsum := card_N_add_degree hG (pc_not_mem hP hl) (A := A)
  have hpos := (hA.N_nonempty hG (pc_not_mem hP hl)).card_pos
  omega

/-- The neighbours in `G - A` of a site of the path are sites of the path. -/
theorem pc_mem_of_fadj (hG : IsCubicGirthFive G) (hA : IsAnchorSet G A)
    (hP : IsPathComponent (G := G) A m s) {l : ℕ} (hl : l ≤ m) {w : V}
    (hw : (forestGraph G A).Adj (s l) w) : ∃ l' ≤ m, s l' = w := by
  have hm := hP.one_le
  have hw' : w ∈ (forestGraph G A).neighborFinset (s l) := (mem_neighborFinset _ _ _).2 hw
  have hdeg : ((forestGraph G A).neighborFinset (s l)).card = (forestGraph G A).degree (s l) :=
    card_neighborFinset_eq_degree _ _
  by_cases h0 : l = 0
  · subst h0
    have h1 : s 1 ∈ (forestGraph G A).neighborFinset (s 0) :=
      (mem_neighborFinset _ _ _).2 (hP.adj 0 (by omega))
    have hle : ((forestGraph G A).neighborFinset (s 0)).card ≤ 1 := by
      rw [hdeg, hP.terminal_zero.2]
    exact ⟨1, hm, (card_le_one.1 hle _ hw' _ h1).symm⟩
  by_cases hlm : l = m
  · subst hlm
    have h1 : s (l - 1) ∈ (forestGraph G A).neighborFinset (s l) :=
      (mem_neighborFinset _ _ _).2 (pc_fadj_pred hP (by omega) le_rfl)
    have hle : ((forestGraph G A).neighborFinset (s l)).card ≤ 1 := by
      rw [hdeg, hP.terminal_last.2]
    exact ⟨l - 1, by omega, (card_le_one.1 hle _ hw' _ h1).symm⟩
  · by_contra hne
    push_neg at hne
    have hw1 : w ≠ s (l - 1) := fun e => hne (l - 1) (by omega) e.symm
    have hw2 : w ≠ s (l + 1) := fun e => hne (l + 1) (by omega) e.symm
    have h12 : s (l - 1) ≠ s (l + 1) := pc_ne_of_ne hP (by omega) (by omega) (by omega)
    have hsub : ({w, s (l - 1), s (l + 1)} : Finset V) ⊆
        (forestGraph G A).neighborFinset (s l) := by
      intro v hv
      simp only [mem_insert, mem_singleton] at hv
      rcases hv with rfl | rfl | rfl
      · exact hw'
      · exact (mem_neighborFinset _ _ _).2 (pc_fadj_pred hP (by omega) hl)
      · exact (mem_neighborFinset _ _ _).2 (hP.adj l (by omega))
    have h3 := card_le_card hsub
    rw [card_eq_three.2 ⟨w, s (l - 1), s (l + 1), hw1, hw2, h12, rfl⟩, hdeg] at h3
    have := pc_degree_le hG hA hP hl
    omega

/-- The component of `s₀` consists of the sites of the path. -/
theorem pc_mem_of_comp_eq (hG : IsCubicGirthFive G) (hA : IsAnchorSet G A)
    (hP : IsPathComponent (G := G) A m s) {w : V} (h : comp G A (s 0) = comp G A w) :
    ∃ l ≤ m, s l = w := by
  have hr : (forestGraph G A).Reachable (s 0) w := ConnectedComponent.eq.1 h
  clear h
  rw [reachable_iff_reflTransGen] at hr
  induction hr with
  | refl => exact ⟨0, Nat.zero_le _, rfl⟩
  | tail _ hbc ih =>
    obtain ⟨l, hl, rfl⟩ := ih
    exact pc_mem_of_fadj hG hA hP hl hbc

theorem pc_card_N_inner (hG : IsCubicGirthFive G) (hA : IsAnchorSet G A)
    (hP : IsPathComponent (G := G) A m s) {l : ℕ} (h0 : 0 < l) (hlm : l < m) :
    (N G A (s l)).card = 1 := by
  have hsum := card_N_add_degree hG (pc_not_mem hP hlm.le) (A := A)
  have hpos := (hA.N_nonempty hG (pc_not_mem hP hlm.le)).card_pos
  have h2 : 2 ≤ (forestGraph G A).degree (s l) := by
    rw [← card_neighborFinset_eq_degree]
    have hne : s (l - 1) ≠ s (l + 1) := pc_ne_of_ne hP (by omega) (by omega) (by omega)
    calc 2 = ({s (l - 1), s (l + 1)} : Finset V).card := (card_pair hne).symm
      _ ≤ _ := card_le_card (by
        intro v hv
        simp only [mem_insert, mem_singleton] at hv
        rcases hv with rfl | rfl
        · exact (mem_neighborFinset _ _ _).2 (pc_fadj_pred hP h0 hlm.le)
        · exact (mem_neighborFinset _ _ _).2 (hP.adj l hlm))
  omega

/-- Along a path carrying the dense walk (or its reflection) the directions are
`u_{s_l} = u_{s_0} · w_l`. -/
theorem u_eq_walkVec {W : HexWalk G A} {ε : ℝ} (hC : W.CarriesDense m s ε) {l : ℕ}
    (hl : l ≤ m) : W.u (s l) = W.u (s 0) * walkVec (fun k => ε * denseSign m k) l := by
  induction l with
  | zero => simp [walkVec]
  | succ l ih =>
    rw [hC l (by omega), ih (by omega)]
    simp only [walkVec]
    ring

end Path

/-! ### The data of Definition 5.1 -/

/-- The re-indexing of the parameters. -/
noncomputable def gD : Param G A → Option (Fin (Fintype.card (Param G A))) :=
  fun p => some (Fintype.equivFin (Param G A) p)

theorem gD_injective : Function.Injective (gD (G := G) (A := A)) := fun _ _ h =>
  (Fintype.equivFin _).injective (Option.some_injective _ h)

open Classical in
/-- The coordinate of the direction of a packet. -/
noncomputable def tlDir (G : SimpleGraph V) [DecidableRel G.Adj] (A : Finset V) (Q : Finset V) :
    Option (Fin (Fintype.card (Param G A))) :=
  if h : IsIsolatePacket G A Q then gD (.inr (.inl ⟨Q, h⟩)) else none

theorem tlDir_of {Q : Finset V} (h : IsIsolatePacket G A Q) :
    tlDir G A Q = gD (.inr (.inl ⟨Q, h⟩)) := by
  classical
  unfold tlDir
  rw [dif_pos h]

/-- **The data of Definition 5.1** in the form of `TwoLevelData`. -/
noncomputable def tlData (W : HexWalk G A) : TwoLevelData G A where
  ι := Option (Fin (Fintype.card (Param G A)))
  fintype := inferInstance
  p0 y := p0 W (y ∘ gD)
  Ao := Acirc G A
  K y := Kcirc W (y ∘ gD)
  phase P := gD (.inl P)

theorem tlData_isTwoLevel (hG : IsCubicGirthFive G) (hA : IsMinimumSet G A)
    (hnt : ∀ Q, ¬ IsTerminalPacket G A Q) (W : HexWalk G A) : (tlData W).IsTwoLevel W := by
  classical
  have iso := fun {Q : Finset V} (hQ : IsPacket G A Q) => isIsolatePacket_of_isPacket hG hA hnt hQ
  refine ⟨?_, fun y a ha => p0_of_mem_Acirc W _ ha, ?_, tlDir G A,
    fun i => gD (.inr (.inr i)), ?_, ?_, fun C C' _ _ h => Sum.inl_injective (gD_injective h), ?_,
    fun i i' _ _ h => Sum.inr_injective (Sum.inr_injective (gD_injective h)), ?_⟩
  · ext a
    show a ∈ Acirc G A ↔ _
    rw [mem_Acirc, mem_filter]
    constructor
    · rintro ⟨ha, hc⟩
      exact ⟨ha, fun ⟨Q, hQ, haQ⟩ => hc ⟨Q, iso hQ, haQ⟩⟩
    · rintro ⟨ha, hc⟩
      exact ⟨ha, fun ⟨C, hC, haC⟩ => hc ⟨C, hC.1, haC⟩⟩
  · intro y v hv hnp
    have hnp' : ¬ IsPacketSite G A v := fun ⟨C, hC, hs⟩ => hnp ⟨C, hC.1, hs⟩
    show p0 W (y ∘ gD) v = _
    rw [p0_of_isOutside W _ ⟨hv, hnp'⟩]
    rfl
  · intro y Q hQ i hi j hj hij t hit hjt
    have hC : IsSiteOf G (⟨Q, iso hQ⟩ : Pk G A).1 t := ⟨i, hi, j, hj, hij, hit, hjt⟩
    show p0 W (y ∘ gD) t = _
    rw [tlDir_of (iso hQ), p0_of_isPacketSite W _ (isPacketSite_of_isSiteOf hC),
      zOf_eq_of_isSiteOf hG hA _ hC]
    rfl
  · intro y Q hQ i hi
    have hi' : i ∈ (⟨Q, iso hQ⟩ : Pk G A).1 := hi
    show p0 W (y ∘ gD) i = _
    rw [tlDir_of (iso hQ), p0_of_isCorner W _ (isCorner_of_mem hi'), vvec,
      zOf_eq_of_mem hG hA _ hi', mul_add, mul_one, mul_comm (rot _)]
    rfl
  · intro Q Q' hQ hQ' h
    rw [tlDir_of (iso hQ), tlDir_of (iso hQ')] at h
    exact congrArg Subtype.val (Sum.inl_injective (Sum.inr_injective (gD_injective h)))
  · intro C Q i _ hQ _
    show gD (.inl C) ≠ tlDir G A Q ∧ gD (.inl C) ≠ gD (.inr (.inr i)) ∧
      tlDir G A Q ≠ gD (.inr (.inr i))
    rw [tlDir_of (iso hQ)]
    exact ⟨fun h => Sum.inl_ne_inr (gD_injective h), fun h => Sum.inl_ne_inr (gD_injective h),
      fun h => Sum.inl_ne_inr (Sum.inr_injective (gD_injective h))⟩

theorem tlData_supportsDense (hG : IsCubicGirthFive G) (hA : IsMinimumSet G A)
    (hnt : ∀ Q, ¬ IsTerminalPacket G A Q) (W : HexWalk G A) (hW : W.Compatible) :
    (tlData W).SupportsDense W := by
  classical
  intro m s ε hε hP hC
  have hm := hP.one_le
  have hout0 : IsOutside G A (s 0) := pc_isOutside hP (Nat.zero_le _)
  obtain ⟨a, a', ha, hN0⟩ := card_eq_two.1 (card_N_of_isTerminal hG hP.terminal_zero)
  obtain ⟨b, b', hb, hNm⟩ := card_eq_two.1 (card_N_of_isTerminal hG hP.terminal_last)
  let ancIn : ℕ → V := fun l => if h : ∃ c, N G A (s l) = {c} then h.choose else s 0
  have hancIn : ∀ l, 0 < l → l < m → N G A (s l) = {ancIn l} := by
    intro l h0 hlm
    have h : ∃ c, N G A (s l) = {c} := card_eq_one.1 (pc_card_N_inner hG hA.1 hP h0 hlm)
    simp only [ancIn, dif_pos h]
    exact h.choose_spec
  have hsm : AreMates G A (s 0) (s m) :=
    ⟨hP.terminal_zero, hP.terminal_last, pc_ne_of_ne hP (Nat.zero_le _) le_rfl (by omega),
      (pc_comp_eq hP le_rfl).symm⟩
  have hpa : PiEdge G A (s 0) a a' := ⟨hP.terminal_zero, ha, hN0⟩
  have hpb : PiEdge G A (s m) b b' := ⟨hP.terminal_last, hb, hNm⟩
  -- the root of each component used in (C1)
  let r : (forestGraph G A).ConnectedComponent → V := fun P =>
    if P = comp G A (s 0) then s 0 else outRoot G A P
  have hr : ∀ P, (∃ s', IsOutside G A s' ∧ comp G A s' = P) →
      IsOutside G A (r P) ∧ comp G A (r P) = P := by
    intro P hP'
    by_cases h : P = comp G A (s 0)
    · simp only [r, if_pos h]
      exact ⟨hout0, h.symm⟩
    · simp only [r, if_neg h]
      exact outRoot_spec P hP'
  refine ⟨{
    A := A
    cubic := hG
    anchorSet := hA.1
    Ao := Acirc G A
    Ao_subset := Acirc_subset
    p0 := (tlData W).p0
    K := (tlData W).K
    φ := gD (.inl (comp G A (s 0)))
    m := m
    one_le_m := hm
    ε := ε
    ε_cases := hε
    base := W.u (s 0)
    norm_base := W.norm_u _ hout0.1
    s := s
    s_injOn := hP.injOn
    s_adj := fun l hl => (hP.adj l hl).1
    a := a
    a' := a'
    b := b
    b' := b'
    N_zero := hN0
    a_ne := ha
    N_last := hNm
    b_ne := hb
    ancIn := ancIn
    N_inner := hancIn
    N_subset := fun l hl c hc => mem_Acirc_of_mem_N hG (pc_not_isPacketSite hP hl) hc
    unit := fun y => p0_mem_unitSet hG hA W (y ∘ gD)
    Ao_zero := fun y v hv => p0_of_mem_Acirc W _ hv
    pos := fun y l hl => by
      show p0 W (y ∘ gD) (s l) = _
      rw [p0_of_isOutside W _ (pc_isOutside hP hl), HexWalk.dir, u_eq_walkVec hC hl]
      rw [pc_comp_eq hP hl]
      rfl
    T_phase := fun t ht hts => by
      by_cases hp : IsPacketSite G A t
      · obtain ⟨C, hCs⟩ := hp.exists_pk
        refine ⟨gD (.inr (.inl C)), fun h => Sum.inr_ne_inl (gD_injective h), 1, by simp,
          fun y => ?_⟩
        show p0 W (y ∘ gD) t = _
        rw [p0_of_isPacketSite W _ hp, zOf_eq_of_isSiteOf hG hA _ hCs, mul_one]
        rfl
      · have htA : t ∉ A := (mem_filter.1 ht).2.1
        refine ⟨gD (.inl (comp G A t)), fun h => ?_, W.u t, W.norm_u t htA, fun y => ?_⟩
        · obtain ⟨l, hl, hlt⟩ := pc_mem_of_comp_eq hG hA.1 hP
            (Sum.inl_injective (gD_injective h)).symm
          exact hts l hl hlt
        · show p0 W (y ∘ gD) t = _
          rw [p0_of_isOutside W _ ⟨htA, hp⟩]
          rfl
    regular := (isRegular_generic hG hA W hW.1).comp_injective gD gD_injective
    extend := (generic_sinNe.comp_injective gD gD_injective).mono fun y hy U hU η => by
      obtain ⟨q, hq, hqU, hqY⟩ := chart_C1_extend hG hA W hy hU r hr
        (fun P => if P = comp G A (s 0) then η else 0)
      refine ⟨q, hq, hqU, ?_⟩
      have h := hqY (comp G A (s 0)) ⟨s 0, hout0, rfl⟩
      simp only [r, if_pos rfl] at h
      show ⟪I * p0 W (y ∘ gD) (s 0), q (s 0)⟫_ℝ = η
      rw [p0_of_isOutside W _ hout0]
      exact h
    locality := fun w hw hspan => by
      have hspan' : w ∉ Submodule.span ℝ
          {termRow (W.u (s 0)) a a', termRow (W.u (s m)) b b'} := by
        rwa [show W.u (s 0) * walkVec (fun k => ε * denseSign m k) 0 = W.u (s 0) by
          simp [walkVec], ← u_eq_walkVec hC le_rfl] at hspan
      exact (chart_C3' hG hA hnt W hW hsm hpa hpb w hw hspan').comp_injective gD gD_injective
    extend_load := Generic.of_forall fun y U hU ξ hξ h => chart_C5_load hG hA W (y ∘ gD) hU hξ h
  }, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

end TwoLevel

/-- **The instance (target of the Section 5 lane).** For a minimum set without terminal packets
and compatible walks, the two-level configuration supports Sections 6–7 on every path component
that carries the dense walk or its reflection. -/
theorem twoLevel_supportsDense (hG : IsCubicGirthFive G) {A : Finset V} (hA : IsMinimumSet G A)
    (hnt : ∀ Q, ¬ IsTerminalPacket G A Q) (W : HexWalk G A) (hW : W.Compatible) :
    ∃ D : TwoLevelData G A, D.IsTwoLevel W ∧ D.SupportsDense W :=
  ⟨TwoLevel.tlData W, TwoLevel.tlData_isTwoLevel hG hA hnt W,
    TwoLevel.tlData_supportsDense hG hA hnt W hW⟩

end FaithfulUnitDistance
