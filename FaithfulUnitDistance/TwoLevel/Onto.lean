module

public import FaithfulUnitDistance.TwoLevel.Transfer

@[expose] public section

/-!
# Lemma 5.3 of the paper: the map `K(T°) → ⊕_C ℝ^{E_C}` is onto

`generic_onto`: **Lemma 5.3**. Let the walks satisfy (4) (`W.Nonparallel`). For generic
parameters the linear map `K(T°) → ⊕_C ℝ^{E_C}`, `U ↦ (X^C(U))_C`, is onto (`Onto W x`).

The proof follows the paper. A failure of surjectivity gives coefficients `γ_e`, not all zero,
such that the load `∑ γ_e z_C[r_e]` vanishes on `K(T°)`, hence a dependence `(22)` (`OntoDep`).
The labels are the elements of `T°` and one label `z_C` per packet (`ontoΛ`), whose anchors are the
third anchors of `C` and whose coefficient at `r_e` is `-γ_e` (`ontoCoef`). For generic parameters
the directions are pairwise non-parallel, so at an active anchor all three incidences are active
(`OntoDep.tri`); no isolate in `T°` is active at three anchors (Lemma 3.3 (c) and Lemma 3.4); the
active labels in `T°` form a graph with a cycle; and Lemma 3.6 (`circuit`) excludes it. The
check of hypothesis (ii) of Lemma 3.6 for a label of `T°` and a label `z_C` is
`not_two_third` (a pendant anchor has no neighbour in `T°` other than its site; the other anchor
of a terminal of a loop path is no third anchor).

With Lemma 5.3, Proposition 5.5 holds unconditionally:

* `isRegular_generic`, `linearIndependent_rowsK_generic`: **Proposition 5.5 (a)**.
* `transfer_b`, `transfer_b'`: **Proposition 5.5 (b)** (with and without further parameters).

## Deviations from the paper

* Lemma 3.6 is applied to the label system `ontoΛ`, whose labels are numbered by
  `Fin |T°| ⊕ Fin |𝒞|` (the label type of `LabelSystem` lives in `Type`); the phases of the labels
  `z_C` are the coordinates `ψ_C` of the parameter space, via the injective map `gP`.
* "Two different labels `z_C`, `z_{C'}` are never active at the same anchor" and the check of (ii)
  hold for all anchors of the labels, not only for active ones.
-/

set_option linter.unusedSectionVars false

namespace FaithfulUnitDistance

namespace TwoLevel

open SimpleGraph Finset Complex
open scoped InnerProductSpace ComplexConjugate

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
  {A : Finset V}

/-! ### The label system -/

section Labels

variable (G A)

/-- The elements of `T°`, numbered. -/
noncomputable def labT (l : Fin (Tcirc G A).card) : V := ((Tcirc G A).equivFin.symm l).1

/-- The packets, numbered. -/
noncomputable def pkE : Pk G A ≃ Fin (Fintype.card (Pk G A)) := Fintype.equivFin _

/-- The labels of Lemma 5.3: the elements of `T°` and the packets. -/
abbrev OL := Fin (Tcirc G A).card ⊕ Fin (Fintype.card (Pk G A))

/-- The label system of Lemma 5.3: the elements of `T°` with their anchors, and one label `z_C`
per packet, whose anchors are the third anchors of `C`. -/
noncomputable abbrev ontoΛ : LabelSystem V (Fin (Fintype.card (Pk G A))) where
  L := OL G A
  src := Sum.elim (fun l => .inl (labT G A l)) (fun j => .inr j)
  src_inj := by
    rintro (l | j) (l' | j') h
    · simp only [Sum.elim_inl, Sum.inl.injEq] at h
      exact congrArg Sum.inl ((Tcirc G A).equivFin.symm.injective (Subtype.ext h))
    · simp at h
    · simp at h
    · simp only [Sum.elim_inr, Sum.inr.injEq] at h
      exact congrArg Sum.inr h
  nbr := Sum.elim (fun l => N G A (labT G A l))
    (fun j => (siteSet G A ((pkE G A).symm j)).image (third G A))

/-- The coordinates of the parameters used by Lemma 3.6: the phases and the angles `ψ_C`. -/
noncomputable def gP : (forestGraph G A).ConnectedComponent ⊕ Fin (Fintype.card (Pk G A)) → Param G A :=
  Sum.elim Sum.inl (fun j => Sum.inr (Sum.inl ((pkE G A).symm j)))

theorem gP_injective : Function.Injective (gP G A) := by
  rintro (P | j) (P' | j') h
  · simp only [gP, Sum.elim_inl, Sum.inl.injEq] at h
    rw [h]
  · simp [gP] at h
  · simp [gP] at h
  · simp only [gP, Sum.elim_inr, Sum.inr.injEq, Sum.inl.injEq] at h
    rw [(pkE G A).symm.injective h]

end Labels

theorem labT_mem (l : Fin (Tcirc G A).card) : labT G A l ∈ Tcirc G A :=
  ((Tcirc G A).equivFin.symm l).2

theorem labT_injective : Function.Injective (labT G A) :=
  fun _ _ h => (Tcirc G A).equivFin.symm.injective (Subtype.ext h)

theorem labT_equivFin {t : V} (ht : t ∈ Tcirc G A) :
    labT G A ((Tcirc G A).equivFin ⟨t, ht⟩) = t := by
  simp [labT]

theorem sum_labT {M : Type*} [AddCommMonoid M] (f : V → M) :
    ∑ l, f (labT G A l) = ∑ t ∈ Tcirc G A, f t := by
  rw [← Finset.sum_coe_sort (Tcirc G A)]
  exact Equiv.sum_comp (Tcirc G A).equivFin.symm (fun s => f s.1)

/-! ### Dependences -/

/-- The coefficient of the label `z_C` at the anchor `a` (before the sign). -/
noncomputable def zcoef (γ : V → ℝ) (C : Pk G A) (a : V) : ℝ :=
  ∑ t ∈ siteSet G A C, if third G A t = a then γ t else 0

/-- The coefficients of the labels of `ontoΛ`. -/
noncomputable def ontoCoef (c : V → V → ℝ) (γ : V → ℝ) : OL G A → V → ℝ :=
  Sum.elim (fun l a => c (labT G A l) a) (fun j a => - zcoef γ ((pkE G A).symm j) a)

theorem zcoef_third (hG : IsCubicGirthFive G) (hA : IsMinimumSet G A) (γ : V → ℝ)
    {C : Pk G A} {t : V} (ht : IsSiteOf G C.1 t) : zcoef γ C (third G A t) = γ t := by
  unfold zcoef
  rw [Finset.sum_eq_single t]
  · simp
  · intro t' ht' hne
    rw [if_neg]
    intro h
    exact hne (third_inj hG hA (mem_siteSet.1 ht') ht h)
  · intro h
    exact absurd (mem_siteSet.2 ht) h

theorem zcoef_eq_zero (γ : V → ℝ) {C : Pk G A} {a : V}
    (ha : a ∉ (siteSet G A C).image (third G A)) : zcoef γ C a = 0 := by
  refine Finset.sum_eq_zero fun t ht => ?_
  rw [if_neg]
  intro h
  exact ha (mem_image.2 ⟨t, ht, h⟩)

/-- The site of `C` whose third anchor is `a` (junk `a`). -/
noncomputable def siteOf (C : Pk G A) (a : V) : V :=
  if h : ∃ t ∈ siteSet G A C, third G A t = a then h.choose else a

theorem siteOf_spec {C : Pk G A} {a : V} (h : a ∈ (siteSet G A C).image (third G A)) :
    siteOf C a ∈ siteSet G A C ∧ third G A (siteOf C a) = a := by
  have h' : ∃ t ∈ siteSet G A C, third G A t = a := mem_image.1 h
  unfold siteOf
  rw [dif_pos h']
  exact h'.choose_spec

/-- A dependence `(22)`, with coefficients `c t a` for `t ∈ T°` and `γ` on the packet sites. -/
structure OntoDep (W : HexWalk G A) (x : Param G A → ℝ) (c : V → V → ℝ) (γ : V → ℝ) : Prop where
  row : ∀ t ∈ Tcirc G A, ∑ a ∈ N G A t, c t a = 0
  anchor : ∀ a ∈ Acirc G A,
    ∑ t ∈ (Tcirc G A).filter (fun t => a ∈ N G A t), c t a • W.dir (phase x) t =
      ∑ t ∈ (PS G A).filter (fun t => third G A t = a), γ t • zOf x t

variable (G A) in
/-- An active anchor. -/
def IsActive (c : V → V → ℝ) (γ : V → ℝ) (a : V) : Prop :=
  (∃ t ∈ Tcirc G A, a ∈ N G A t ∧ c t a ≠ 0) ∨
    ∃ s, IsPacketSite G A s ∧ third G A s = a ∧ γ s ≠ 0

theorem card_neighborFinset_three (hG : IsCubicGirthFive G) (v : V) :
    (G.neighborFinset v).card = 3 := by
  rw [SimpleGraph.card_neighborFinset_eq_degree]
  exact hG.cubic v

section Dep

variable {W : HexWalk G A} {x : Param G A → ℝ} {c : V → V → ℝ} {γ : V → ℝ}

theorem IsActive.mem_Acirc (hG : IsCubicGirthFive G) (hA : IsMinimumSet G A) {a : V}
    (ha : IsActive G A c γ a) : a ∈ Acirc G A := by
  rcases ha with ⟨t, ht, hat, -⟩ | ⟨s, hs, rfl, -⟩
  · exact mem_Acirc_of_mem_N hG (Tcirc.not_isPacketSite ht) hat
  · exact third_mem_Acirc' hG hA hs

/-- **(3.8) for Lemma 5.3.** At an active anchor all three incidences are active: every
neighbour is an element of `T°` that is active at it, or the packet site whose third anchor it
is, with `γ ≠ 0`. -/
theorem OntoDep.tri (hG : IsCubicGirthFive G) (hA : IsMinimumSet G A) (h : OntoDep W x c γ)
    (hpar : ∀ t ∈ Tset G A, ∀ t' ∈ Tset G A, t ≠ t' →
      cross (W.dir (phase x) t) (W.dir (phase x) t') ≠ 0)
    (hparz : ∀ t ∈ Tcirc G A, ∀ C : Pk G A, cross (W.dir (phase x) t) (zdir x C) ≠ 0)
    {a : V} (ha : IsActive G A c γ a) (w : V) (hw : G.Adj a w) :
    (w ∈ Tcirc G A ∧ a ∈ N G A w ∧ c w a ≠ 0) ∨
      (IsPacketSite G A w ∧ third G A w = a ∧ γ w ≠ 0) := by
  classical
  have haA := ha.mem_Acirc hG hA
  set S₁ := (Tcirc G A).filter (fun t => a ∈ N G A t) with hS₁
  set S₂ := (PS G A).filter (fun t => third G A t = a) with hS₂
  have hdisj : Disjoint S₁ S₂ := by
    rw [Finset.disjoint_left]
    intro t h1 h2
    exact Tcirc.not_isPacketSite (mem_filter.1 h1).1 (mem_PS.1 (mem_filter.1 h2).1)
  let d : V → ℂ := fun w => if IsPacketSite G A w then zOf x w else W.dir (phase x) w
  let wt : V → ℝ := fun w => if IsPacketSite G A w then -γ w else c w a
  have hd1 : ∀ w ∈ S₁, d w = W.dir (phase x) w ∧ wt w = c w a := fun w hw => by
    have := Tcirc.not_isPacketSite (mem_filter.1 hw).1
    simp [d, wt, this]
  have hd2 : ∀ w ∈ S₂, d w = zOf x w ∧ wt w = -γ w := fun w hw => by
    have := mem_PS.1 (mem_filter.1 hw).1
    simp [d, wt, this]
  have hanc : ∑ t ∈ S₁, c t a • W.dir (phase x) t = ∑ t ∈ S₂, γ t • zOf x t := h.anchor a haA
  have e1 : ∑ w ∈ S₁, wt w • d w = ∑ t ∈ S₁, c t a • W.dir (phase x) t :=
    Finset.sum_congr rfl fun w hw => by rw [(hd1 w hw).1, (hd1 w hw).2]
  have e2 : ∑ w ∈ S₂, wt w • d w = ∑ t ∈ S₂, (-γ t) • zOf x t :=
    Finset.sum_congr rfl fun w hw => by rw [(hd2 w hw).1, (hd2 w hw).2]
  have hsum : ∑ w ∈ S₁ ∪ S₂, wt w • d w = 0 := by
    rw [Finset.sum_union hdisj, e1, e2, hanc, ← Finset.sum_add_distrib]
    exact Finset.sum_eq_zero fun _ _ => by rw [neg_smul, add_neg_cancel]
  have hdne : ∀ s ∈ S₁ ∪ S₂, d s ≠ 0 := by
    intro s hs
    rcases Finset.mem_union.1 hs with h1 | h2
    · rw [(hd1 s h1).1]
      refine ne_zero_of_norm_ne_zero ?_
      rw [norm_dir W _ (Tcirc.notMem_anchor (mem_filter.1 h1).1)]
      norm_num
    · rw [(hd2 s h2).1]
      refine ne_zero_of_norm_ne_zero ?_
      rw [norm_zOf]
      norm_num
  have hpar' : ∀ s ∈ S₁ ∪ S₂, ∀ s' ∈ S₁ ∪ S₂, s ≠ s' → cross (d s) (d s') ≠ 0 := by
    intro s hs s' hs' hss
    rcases Finset.mem_union.1 hs with h1 | h2 <;> rcases Finset.mem_union.1 hs' with h1' | h2'
    · rw [(hd1 s h1).1, (hd1 s' h1').1]
      exact hpar s (Tcirc_subset (mem_filter.1 h1).1) s' (Tcirc_subset (mem_filter.1 h1').1) hss
    · rw [(hd1 s h1).1, (hd2 s' h2').1]
      obtain ⟨C, hC⟩ := (mem_PS.1 (mem_filter.1 h2').1).exists_pk
      rw [zOf_eq_of_isSiteOf hG hA x hC]
      exact hparz s (mem_filter.1 h1).1 C
    · rw [(hd2 s h2).1, (hd1 s' h1').1, cross_swap]
      obtain ⟨C, hC⟩ := (mem_PS.1 (mem_filter.1 h2).1).exists_pk
      rw [zOf_eq_of_isSiteOf hG hA x hC, neg_ne_zero]
      exact hparz s' (mem_filter.1 h1').1 C
    · exact absurd (third_inj' hG hA (mem_PS.1 (mem_filter.1 h2).1) (mem_PS.1 (mem_filter.1 h2').1)
        ((mem_filter.1 h2).2.trans (mem_filter.1 h2').2.symm)) hss
  have hne : ∃ s ∈ S₁ ∪ S₂, wt s ≠ 0 := by
    rcases ha with ⟨t, ht, hat, hct⟩ | ⟨s, hs, hsa, hγs⟩
    · have h1 : t ∈ S₁ := mem_filter.2 ⟨ht, hat⟩
      exact ⟨t, mem_union_left _ h1, by rw [(hd1 t h1).2]; exact hct⟩
    · have h2 : s ∈ S₂ := mem_filter.2 ⟨mem_PS.2 hs, hsa⟩
      exact ⟨s, mem_union_right _ h2, by rw [(hd2 s h2).2]; exact neg_ne_zero.2 hγs⟩
  have h3 := three_le_card_active (S₁ ∪ S₂) d wt hdne hpar' hsum hne
  have hsub : (S₁ ∪ S₂).filter (fun s => wt s ≠ 0) ⊆ G.neighborFinset a := by
    intro s hs
    rcases Finset.mem_union.1 (mem_filter.1 hs).1 with h1 | h2
    · exact (SimpleGraph.mem_neighborFinset _ _ _).2 (mem_N.1 (mem_filter.1 h1).2).1.symm
    · obtain ⟨C, hC⟩ := (mem_PS.1 (mem_filter.1 h2).1).exists_pk
      have := adj_third hG hA hC
      rw [(mem_filter.1 h2).2] at this
      exact (SimpleGraph.mem_neighborFinset _ _ _).2 this
  have heq := Finset.eq_of_subset_of_card_le hsub
    (by rw [card_neighborFinset_three hG a]; exact h3)
  have hw' : w ∈ (S₁ ∪ S₂).filter (fun s => wt s ≠ 0) := by
    rw [heq]; exact (SimpleGraph.mem_neighborFinset _ _ _).2 hw
  obtain ⟨hwS, hwt⟩ := mem_filter.1 hw'
  rcases Finset.mem_union.1 hwS with h1 | h2
  · left
    rw [(hd1 w h1).2] at hwt
    exact ⟨(mem_filter.1 h1).1, (mem_filter.1 h1).2, hwt⟩
  · right
    rw [(hd2 w h2).2] at hwt
    exact ⟨mem_PS.1 (mem_filter.1 h2).1, (mem_filter.1 h2).2, neg_ne_zero.1 hwt⟩

end Dep

/-- **Check of (ii) of Lemma 3.6 for a label of `T°` and a label `z_C`.** Two anchors of an
element of `T°` are never both third anchors of packet sites. -/
theorem not_two_third (hG : IsCubicGirthFive G) (hA : IsMinimumSet G A) {t a b : V}
    (ht : t ∈ Tcirc G A) (ha : a ∈ N G A t) (hb : b ∈ N G A t) (hab : a ≠ b) {C C' : Pk G A}
    (ha' : a ∈ (siteSet G A C).image (third G A)) (hb' : b ∈ (siteSet G A C').image (third G A)) :
    False := by
  obtain ⟨s, hs, rfl⟩ := mem_image.1 ha'
  obtain ⟨s', hs', rfl⟩ := mem_image.1 hb'
  have h1 := isThirdAnchorOf_third hG hA (mem_siteSet.1 hs)
  have htA : G.Adj (third G A s) t := (mem_N.1 ha).1.symm
  have hts : t ≠ s := fun h =>
    Tcirc.not_isPacketSite ht (h ▸ isPacketSite_of_isSiteOf (mem_siteSet.1 hs))
  rcases h1.pendant_or_loop_ordinary hG hA with hP | ⟨u, u', hu, hu', hus, hu's, hm, hord, hord'⟩
  · have hinn := hP t htA hts
    have hT := (mem_Tcirc.1 ht).1
    have h2 := hinn.2
    have h3 := hT.2
    omega
  · have hsA : G.Adj (third G A s) s := adj_third hG hA (mem_siteSet.1 hs)
    have hthird : IsThirdAnchor G A (third G A s') :=
      ⟨C'.1, s', isThirdAnchorOf_third hG hA (mem_siteSet.1 hs')⟩
    rcases hG.adj_eq_of_three hsA hu hu' (Ne.symm hus) (Ne.symm hu's) hm.2.2.1 htA with h | h | h
    · exact hts h
    · subst h
      exact (hord (third G A s') hb (Ne.symm hab)).2 hthird
    · subst h
      exact (hord' (third G A s') hb (Ne.symm hab)).2 hthird

/-! ### The circuit condition -/

/-- The conclusion of Lemma 3.6 for the label system `ontoΛ` at the parameters `x`. -/
def CircFree (W : HexWalk G A) (x : Param G A → ℝ) : Prop :=
  ∀ (c : (ontoΛ G A).L → V → ℝ) (k : ℕ) (xs : Fin (k + 3) → V) (es gs : Fin (k + 3) → (ontoΛ G A).L),
    Function.Injective xs → Function.Injective es →
    (∀ i, ((ontoΛ G A).nbr (es i)).filter (fun a => c (es i) a ≠ 0) = {xs i, xs (i + 1)}) →
    (∀ i, c (es i) (xs i) + c (es i) (xs (i + 1)) = 0) →
    (∀ i, univ.filter (fun l => xs i ∈ (ontoΛ G A).nbr l ∧ c l (xs i) ≠ 0) =
      {es (i - 1), es i, gs i}) →
    (∀ i, gs i ≠ es (i - 1) ∧ gs i ≠ es i) →
    (∀ i, ∑ l ∈ univ.filter (fun l => xs i ∈ (ontoΛ G A).nbr l),
      c l (xs i) • (ontoΛ G A).dir W (fun C => (x ∘ gP G A) (.inl C))
        (fun j => (x ∘ gP G A) (.inr j)) l = 0) →
    (∀ i j, i ≠ j → ∀ l l', l ≠ l' →
      xs i ∈ (ontoΛ G A).nbr l → xs i ∈ (ontoΛ G A).nbr l' → xs j ∈ (ontoΛ G A).nbr l →
      xs j ∈ (ontoΛ G A).nbr l' →
      c l (xs i) ≠ 0 → c l' (xs i) ≠ 0 → c l (xs j) ≠ 0 → c l' (xs j) ≠ 0 → False) →
    False

/-- **Lemma 3.6** for the labels of Lemma 5.3. -/
theorem generic_circFree (hG : IsCubicGirthFive G) (hA : IsMinimumSet G A) (W : HexWalk G A)
    (hW : W.Nonparallel) : Generic (fun x : Param G A → ℝ => CircFree W x) := by
  have hT : ∀ l t, (ontoΛ G A).src l = .inl t → InT G A t := by
    rintro (l | j) t h
    · simp only [Sum.elim_inl, Sum.inl.injEq] at h
      rw [← h]
      exact (mem_Tcirc.1 (labT_mem l)).1
    · simp at h
  exact (circuit hG hA W hW (ontoΛ G A) hT).comp_injective (gP G A) (gP_injective G A)

/-- For generic parameters the directions `u_t`, `t ∈ T°`, are not parallel to the `z_C`. -/
theorem generic_cross_zdir (W : HexWalk G A) :
    Generic (fun x : Param G A → ℝ =>
      ∀ t ∈ Tcirc G A, ∀ C : Pk G A, cross (W.dir (phase x) t) (zdir x C) ≠ 0) := by
  classical
  have h := Generic.finset_forall ((Tcirc G A) ×ˢ (univ : Finset (Pk G A)))
    (R := fun p (x : Param G A → ℝ) =>
      Real.sin (x (.inr (.inl p.2)) - (x (.inl (comp G A p.1)) + arg (W.u p.1))) ≠ 0)
    (fun p _ => Generic.of_analytic
      (An.rsin (An.sub (An.coord _) (An.add (An.coord _) (An.const _))))
      ⟨Sum.elim (fun _ => 0) (Sum.elim (fun _ => Real.pi / 2 + arg (W.u p.1)) (fun _ => 0)),
        by simp⟩)
  refine h.mono fun x hx t ht C => ?_
  have h' := hx (t, C) (mem_product.2 ⟨ht, mem_univ _⟩)
  rw [W.dir_eq_exp _ (Tcirc.notMem_anchor ht), zdir, psi, cross_exp]
  exact h'

/-! ### Lemma 5.3 at fixed parameters -/

section Fixed

variable {W : HexWalk G A} {x : Param G A → ℝ} {c : V → V → ℝ} {γ : V → ℝ}

theorem ontoΛ_dir_inl (l : Fin (Tcirc G A).card) :
    (ontoΛ G A).dir W (fun C => (x ∘ gP G A) (.inl C)) (fun j => (x ∘ gP G A) (.inr j))
      (Sum.inl l) = W.dir (phase x) (labT G A l) := rfl

theorem ontoΛ_dir_inr (j : Fin (Fintype.card (Pk G A))) :
    (ontoΛ G A).dir W (fun C => (x ∘ gP G A) (.inl C)) (fun j => (x ∘ gP G A) (.inr j))
      (Sum.inr j) = zdir x ((pkE G A).symm j) := rfl

theorem sum_PS (hG : IsCubicGirthFive G) (hA : IsMinimumSet G A) {M : Type*} [AddCommMonoid M]
    (f : V → M) : ∑ t ∈ PS G A, f t = ∑ C : Pk G A, ∑ t ∈ siteSet G A C, f t := by
  classical
  have hPS : PS G A = (univ : Finset (Pk G A)).biUnion (siteSet G A) := by
    ext t
    simp only [mem_PS, mem_biUnion, mem_univ, true_and, mem_siteSet]
    constructor
    · intro ht
      exact ht.exists_pk
    · rintro ⟨C, hC⟩
      exact isPacketSite_of_isSiteOf hC
  rw [hPS, Finset.sum_biUnion]
  intro C _ C' _ hne
  refine Finset.disjoint_left.2 fun t h h' => hne ?_
  exact Pk.eq_of_isSiteOf hG hA (mem_siteSet.1 h) (mem_siteSet.1 h')

/-- The second condition of `(22)` at an anchor of `A°`, for the labels of `ontoΛ`. -/
theorem OntoDep.anchor_sum (hG : IsCubicGirthFive G) (hA : IsMinimumSet G A)
    (h : OntoDep W x c γ) {a : V} (ha : a ∈ Acirc G A) :
    ∑ l ∈ univ.filter (fun l => a ∈ (ontoΛ G A).nbr l),
      ontoCoef c γ l a • (ontoΛ G A).dir W (fun C => (x ∘ gP G A) (.inl C))
        (fun j => (x ∘ gP G A) (.inr j)) l = 0 := by
  classical
  rw [Finset.sum_filter, Fintype.sum_sum_type]
  have hT : ∑ l : Fin (Tcirc G A).card, (if a ∈ (ontoΛ G A).nbr (Sum.inl l) then
      ontoCoef c γ (Sum.inl l) a • (ontoΛ G A).dir W (fun C => (x ∘ gP G A) (.inl C))
        (fun j => (x ∘ gP G A) (.inr j)) (Sum.inl l) else 0) =
      ∑ t ∈ (Tcirc G A).filter (fun t => a ∈ N G A t), c t a • W.dir (phase x) t := by
    rw [Finset.sum_filter]
    exact sum_labT (fun t => if a ∈ N G A t then c t a • W.dir (phase x) t else 0)
  have hZ : ∑ j : Fin (Fintype.card (Pk G A)), (if a ∈ (ontoΛ G A).nbr (Sum.inr j) then
      ontoCoef c γ (Sum.inr j) a • (ontoΛ G A).dir W (fun C => (x ∘ gP G A) (.inl C))
        (fun j => (x ∘ gP G A) (.inr j)) (Sum.inr j) else 0) =
      -∑ t ∈ (PS G A).filter (fun t => third G A t = a), γ t • zOf x t := by
    have e1 : ∀ j : Fin (Fintype.card (Pk G A)),
        (if a ∈ (ontoΛ G A).nbr (Sum.inr j) then
          ontoCoef c γ (Sum.inr j) a • (ontoΛ G A).dir W (fun C => (x ∘ gP G A) (.inl C))
            (fun j => (x ∘ gP G A) (.inr j)) (Sum.inr j) else 0) =
        -(zcoef γ ((pkE G A).symm j) a • zdir x ((pkE G A).symm j)) := by
      intro j
      rw [ontoΛ_dir_inr]
      split_ifs with hj
      · simp only [ontoCoef, Sum.elim_inr, neg_smul]
      · have : a ∉ (siteSet G A ((pkE G A).symm j)).image (third G A) := hj
        rw [zcoef_eq_zero γ this, zero_smul, neg_zero]
    rw [Finset.sum_congr rfl (fun j _ => e1 j), Finset.sum_neg_distrib,
      Equiv.sum_comp (pkE G A).symm (fun C => zcoef γ C a • zdir x C), Finset.sum_filter,
      sum_PS hG hA]
    congr 1
    refine Finset.sum_congr rfl fun C _ => ?_
    rw [zcoef, Finset.sum_smul]
    refine Finset.sum_congr rfl fun t ht => ?_
    rw [zOf_eq_of_isSiteOf hG hA x (mem_siteSet.1 ht)]
    split_ifs <;> simp
  rw [hT, hZ, h.anchor a ha, add_neg_cancel]

/-- **Lemma 5.3 at fixed parameters**: there is no dependence `(22)` with `γ ≠ 0`. -/
theorem OntoDep.false (hG : IsCubicGirthFive G) (hA : IsMinimumSet G A) (h : OntoDep W x c γ)
    (hpar : ∀ t ∈ Tset G A, ∀ t' ∈ Tset G A, t ≠ t' →
      cross (W.dir (phase x) t) (W.dir (phase x) t') ≠ 0)
    (hparz : ∀ t ∈ Tcirc G A, ∀ C : Pk G A, cross (W.dir (phase x) t) (zdir x C) ≠ 0)
    (hcirc : CircFree W x) {t₀ : V} (ht₀ : IsPacketSite G A t₀) (hγ₀ : γ t₀ ≠ 0) : False := by
  classical
  have htri := fun {a : V} (ha : IsActive G A c γ a) => h.tri hG hA hpar hparz ha
  have hdeg3 := card_neighborFinset_three hG
  -- active anchors are rigid
  have hrigid : ∀ a, IsActive G A c γ a → IsRigid G A a := by
    intro a ha
    refine ⟨Acirc_subset (ha.mem_Acirc hG hA), fun w hw => ?_⟩
    rcases htri ha w hw with ⟨hwT, -, -⟩ | ⟨hws, -, -⟩
    · exact (mem_Tcirc.1 hwT).1
    · exact ⟨hws.isIsolate.1, by rw [hws.isIsolate.2]; exact Nat.zero_le _⟩
  -- an active anchor has an active neighbour in `T°` other than any given vertex
  have hother : ∀ a, IsActive G A c γ a → ∀ t₁, ∃ w, G.Adj a w ∧ w ≠ t₁ ∧ w ∈ Tcirc G A ∧
      a ∈ N G A w ∧ c w a ≠ 0 := by
    intro a ha t₁
    have hcard : 1 < ((G.neighborFinset a).erase t₁).card := by
      have := Finset.pred_card_le_card_erase (s := G.neighborFinset a) (a := t₁)
      rw [hdeg3 a] at this
      omega
    obtain ⟨w₁, hw₁, w₂, hw₂, hne⟩ := Finset.one_lt_card.1 hcard
    have hadj : ∀ w ∈ (G.neighborFinset a).erase t₁, G.Adj a w := fun w hw =>
      (SimpleGraph.mem_neighborFinset _ _ _).1 (mem_erase.1 hw).2
    rcases htri ha w₁ (hadj w₁ hw₁) with h1 | h1
    · exact ⟨w₁, hadj w₁ hw₁, (mem_erase.1 hw₁).1, h1⟩
    rcases htri ha w₂ (hadj w₂ hw₂) with h2 | h2
    · exact ⟨w₂, hadj w₂ hw₂, (mem_erase.1 hw₂).1, h2⟩
    exact absurd (third_inj' hG hA h1.1 h2.1 (h1.2.1.trans h2.2.1.symm)) hne
  -- no isolate in `T°` is active at all three anchors
  have hfull : ∀ t ∈ Tcirc G A, IsIsolate G A t → ∃ a ∈ N G A t, c t a = 0 := by
    intro t ht hiso
    by_contra hall
    push_neg at hall
    have hrig : ∀ a ∈ N G A t, IsRigid G A a := fun a ha => hrigid a (Or.inl ⟨t, ht, ha, hall a ha⟩)
    obtain ⟨r, hr⟩ : (N G A t).Nonempty :=
      Finset.card_pos.1 (by rw [card_N_of_isIsolate hG hiso]; norm_num)
    obtain ⟨v, hv, hsrc⟩ := locks_c hG hA hiso hr (fun a ha _ => hrig a ha)
      (Finset.card_le_one.2 (fun w hw _ _ => by
        obtain ⟨hw1, hw2⟩ := Finset.mem_filter.1 hw
        have h1 := ((hrig r hr).2 w ((SimpleGraph.mem_neighborFinset _ _ _).1 hw1)).2
        have h2 := hw2.2
        exact absurd h2 (by omega)))
    let I : V → V → Prop := fun t a => c t a ≠ 0
    have hreach : ∀ w, PropReach G A I {v} w → ∃ t' ∈ Tcirc G A, w ∈ N G A t' ∧ c t' w ≠ 0 := by
      intro w hw
      induction hw with
      | base h =>
        rw [Set.mem_singleton_iff] at h
        subst h
        exact ⟨t, ht, hv, hall _ hv⟩
      | step _ hout hwN _ _ _ hIw _ =>
        exact ⟨_, hout.2.1.mem_Tcirc, hwN, hIw⟩
    have hnostop : {p : V × V | IsStop G A I {v} p.1 p.2} = ∅ := by
      ext ⟨t', w⟩
      simp only [Set.mem_setOf_eq, Set.mem_empty_iff_false, iff_false]
      rintro ⟨hw, hout, w', hw'N, hw'ne, hbad⟩
      rcases htri (Or.inl (hreach w hw)) t' hout.1 with ⟨ht'T, hwN, hcw⟩ | ⟨hps, -, -⟩
      · have hcard := card_N_of_isTerminal hG hout.2.1
        have hpair : N G A t' = {w, w'} := by
          symm
          apply Finset.eq_of_subset_of_card_le
          · intro z hz
            simp only [Finset.mem_insert, Finset.mem_singleton] at hz
            rcases hz with rfl | rfl
            · exact hwN
            · exact hw'N
          · simp [hcard, Finset.card_pair (Ne.symm hw'ne)]
        have hrow := h.row t' ht'T
        rw [hpair, Finset.sum_pair (Ne.symm hw'ne)] at hrow
        have hcw' : c t' w' ≠ 0 := by
          intro h0; rw [h0, add_zero] at hrow; exact hcw hrow
        have hrw' : IsRigid G A w' := hrigid w' (Or.inl ⟨t', ht'T, hw'N, hcw'⟩)
        rcases hbad with h | h | h
        · exact h hrw'
        · exact h hcw
        · exact h hcw'
      · have h1 := hps.isIsolate.2
        have h2 := hout.2.1.2
        omega
    have := propagation_card_sources hG hA I (R₀ := {v})
      (fun w hw => by rw [Set.mem_singleton_iff] at hw; subst hw; exact hsrc)
    rw [hnostop, Set.ncard_empty, Set.ncard_singleton] at this
    omega
  -- every active label of `T°` is active at exactly two anchors
  have hedge : ∀ t ∈ Tcirc G A, ∀ a ∈ N G A t, c t a ≠ 0 →
      ((N G A t).filter (fun b => c t b ≠ 0)).card = 2 := by
    intro t ht a ha hca
    have hsum : ∑ b ∈ (N G A t).filter (fun b => c t b ≠ 0), c t b = 0 := by
      rw [Finset.sum_filter_ne_zero]; exact h.row t ht
    have hle : ((N G A t).filter (fun b => c t b ≠ 0)).card ≤ (N G A t).card :=
      Finset.card_filter_le _ _
    have hdegt := card_N_add_degree hG (mem_Tcirc.1 ht).1.1 (A := A)
    have hmemS : a ∈ (N G A t).filter (fun b => c t b ≠ 0) := Finset.mem_filter.2 ⟨ha, hca⟩
    have hne1 : ((N G A t).filter (fun b => c t b ≠ 0)).card ≠ 1 := by
      intro h1
      obtain ⟨b, hb⟩ := Finset.card_eq_one.1 h1
      rw [hb, Finset.sum_singleton] at hsum
      rw [hb, Finset.mem_singleton] at hmemS
      exact hca (by rw [hmemS]; exact hsum)
    have hne3 : ((N G A t).filter (fun b => c t b ≠ 0)).card ≠ 3 := by
      intro h3
      have heq : (N G A t).filter (fun b => c t b ≠ 0) = N G A t :=
        Finset.eq_of_subset_of_card_le (Finset.filter_subset _ _) (by omega)
      have hiso : IsIsolate G A t := ⟨(mem_Tcirc.1 ht).1.1, by omega⟩
      obtain ⟨b, hb, hcb⟩ := hfull t ht hiso
      have : b ∈ (N G A t).filter (fun b => c t b ≠ 0) := by rw [heq]; exact hb
      exact (Finset.mem_filter.1 this).2 hcb
    have hpos : 0 < ((N G A t).filter (fun b => c t b ≠ 0)).card :=
      Finset.card_pos.2 ⟨a, hmemS⟩
    omega
  -- the graph of the active labels of `T°`
  let act : Fin (Tcirc G A).card → Finset V :=
    fun l => (N G A (labT G A l)).filter (fun b => c (labT G A l) b ≠ 0)
  have hcardL : ∀ l a, a ∈ act l → (act l).card = 2 := by
    intro l a ha
    obtain ⟨ha1, ha2⟩ := Finset.mem_filter.1 ha
    exact hedge _ (labT_mem l) a ha1 ha2
  have hdegL : ∀ l a, a ∈ act l → ∃ l', l' ≠ l ∧ a ∈ act l' := by
    intro l a ha
    obtain ⟨ha1, ha2⟩ := Finset.mem_filter.1 ha
    obtain ⟨w, -, hwne, hwT, haw, hcw⟩ :=
      hother a (Or.inl ⟨labT G A l, labT_mem l, ha1, ha2⟩) (labT G A l)
    refine ⟨(Tcirc G A).equivFin ⟨w, hwT⟩, fun he => hwne ?_, ?_⟩
    · rw [← labT_equivFin hwT, he]
    · show a ∈ (N G A (labT G A _)).filter _
      rw [labT_equivFin hwT]
      exact Finset.mem_filter.2 ⟨haw, hcw⟩
  have hinter : ∀ l l' a b, l ≠ l' → a ≠ b → a ∈ N G A (labT G A l) → b ∈ N G A (labT G A l) →
      a ∈ N G A (labT G A l') → b ∈ N G A (labT G A l') → False := by
    intro l l' a b hll hab ha hb ha' hb'
    have hne : labT G A l ≠ labT G A l' := fun h => hll (labT_injective h)
    have h1 := card_N_inter_le_one (A := A) hG hne
    have hsub : ({a, b} : Finset V) ⊆ N G A (labT G A l) ∩ N G A (labT G A l') := by
      intro z hz
      simp only [Finset.mem_insert, Finset.mem_singleton] at hz
      rcases hz with rfl | rfl
      · exact Finset.mem_inter.2 ⟨ha, ha'⟩
      · exact Finset.mem_inter.2 ⟨hb, hb'⟩
    have := Finset.card_le_card hsub
    rw [Finset.card_pair hab] at this
    omega
  have hsimpleL : ∀ l l' a b, a ≠ b → a ∈ act l → b ∈ act l → a ∈ act l' → b ∈ act l' →
      l = l' := by
    intro l l' a b hab ha hb ha' hb'
    by_contra hll
    exact hinter l l' a b hll hab (Finset.mem_filter.1 ha).1 (Finset.mem_filter.1 hb).1
      (Finset.mem_filter.1 ha').1 (Finset.mem_filter.1 hb').1
  -- a first active label of `T°`, at the third anchor of `t₀`
  obtain ⟨w₀, -, -, hw₀T, haw₀, hcw₀⟩ :=
    hother (third G A t₀) (Or.inr ⟨t₀, ht₀, rfl, hγ₀⟩) t₀
  have h0 : third G A t₀ ∈ act ((Tcirc G A).equivFin ⟨w₀, hw₀T⟩) := by
    show third G A t₀ ∈ (N G A (labT G A _)).filter _
    rw [labT_equivFin hw₀T]
    exact Finset.mem_filter.2 ⟨haw₀, hcw₀⟩
  obtain ⟨k, xs, es, hxs, hes, hcyc⟩ := exists_label_cycle act hcardL hdegL hsimpleL h0
  have hactx : ∀ i, IsActive G A c γ (xs i) := by
    intro i
    have : xs i ∈ act (es i) := by rw [hcyc i]; simp
    exact Or.inl ⟨labT G A (es i), labT_mem _, (Finset.mem_filter.1 this).1,
      (Finset.mem_filter.1 this).2⟩
  -- the labels of `ontoΛ`, their vertices
  let vtx : V → OL G A → V := fun a => Sum.elim (labT G A) (fun j => siteOf ((pkE G A).symm j) a)
  have hcard3 : ∀ i, (univ.filter (fun l : OL G A => xs i ∈ (ontoΛ G A).nbr l ∧
      ontoCoef c γ l (xs i) ≠ 0)).card = 3 := by
    intro i
    rw [← hdeg3 (xs i)]
    apply Finset.card_nbij (vtx (xs i))
    · rintro (l | j) hl
      · have hl' : xs i ∈ N G A (labT G A l) := (Finset.mem_filter.1 hl).2.1
        exact (SimpleGraph.mem_neighborFinset _ _ _).2 (mem_N.1 hl').1.symm
      · have hl' : xs i ∈ (siteSet G A ((pkE G A).symm j)).image (third G A) :=
          (Finset.mem_filter.1 hl).2.1
        obtain ⟨hs1, hs2⟩ := siteOf_spec hl'
        have := adj_third hG hA (mem_siteSet.1 hs1)
        rw [hs2] at this
        exact (SimpleGraph.mem_neighborFinset _ _ _).2 this
    · rintro (l | j) hl (l' | j') hl' he
      · exact congrArg Sum.inl (labT_injective he)
      · exfalso
        have hl'' : xs i ∈ (siteSet G A ((pkE G A).symm j')).image (third G A) :=
          (Finset.mem_filter.1 (Finset.mem_coe.1 hl')).2.1
        have hs := (siteOf_spec hl'').1
        have he' : labT G A l = siteOf ((pkE G A).symm j') (xs i) := he
        rw [← he'] at hs
        exact Tcirc.not_isPacketSite (labT_mem l) (isPacketSite_of_isSiteOf (mem_siteSet.1 hs))
      · exfalso
        have hl'' : xs i ∈ (siteSet G A ((pkE G A).symm j)).image (third G A) :=
          (Finset.mem_filter.1 (Finset.mem_coe.1 hl)).2.1
        have hs := (siteOf_spec hl'').1
        have he' : siteOf ((pkE G A).symm j) (xs i) = labT G A l' := he
        rw [he'] at hs
        exact Tcirc.not_isPacketSite (labT_mem l') (isPacketSite_of_isSiteOf (mem_siteSet.1 hs))
      · have h1 : xs i ∈ (siteSet G A ((pkE G A).symm j)).image (third G A) :=
          (Finset.mem_filter.1 (Finset.mem_coe.1 hl)).2.1
        have h2 : xs i ∈ (siteSet G A ((pkE G A).symm j')).image (third G A) :=
          (Finset.mem_filter.1 (Finset.mem_coe.1 hl')).2.1
        have he' : siteOf ((pkE G A).symm j) (xs i) = siteOf ((pkE G A).symm j') (xs i) := he
        have hs1 := (siteOf_spec h1).1
        have hs2 := (siteOf_spec h2).1
        rw [he'] at hs1
        have := Pk.eq_of_isSiteOf hG hA (mem_siteSet.1 hs1) (mem_siteSet.1 hs2)
        exact congrArg Sum.inr ((pkE G A).symm.injective this)
    · intro w hw
      have hw' := (SimpleGraph.mem_neighborFinset _ _ _).1 (Finset.mem_coe.1 hw)
      rcases htri (hactx i) w hw' with ⟨hwT, hxw, hcw⟩ | ⟨hws, hthird, hγw⟩
      · refine ⟨Sum.inl ((Tcirc G A).equivFin ⟨w, hwT⟩), Finset.mem_coe.2
          (Finset.mem_filter.2 ⟨Finset.mem_univ _, ?_⟩), labT_equivFin hwT⟩
        show xs i ∈ N G A (labT G A _) ∧ c (labT G A _) (xs i) ≠ 0
        rw [labT_equivFin hwT]
        exact ⟨hxw, hcw⟩
      · obtain ⟨C, hC⟩ := hws.exists_pk
        have hmem : xs i ∈ (siteSet G A ((pkE G A).symm (pkE G A C))).image (third G A) := by
          rw [Equiv.symm_apply_apply]
          exact mem_image.2 ⟨w, mem_siteSet.2 hC, hthird⟩
        refine ⟨Sum.inr (pkE G A C), Finset.mem_coe.2
          (Finset.mem_filter.2 ⟨Finset.mem_univ _, hmem, ?_⟩), ?_⟩
        · show -zcoef γ ((pkE G A).symm (pkE G A C)) (xs i) ≠ 0
          rw [Equiv.symm_apply_apply, ← hthird, zcoef_third hG hA γ hC]
          exact neg_ne_zero.2 hγw
        · show siteOf ((pkE G A).symm (pkE G A C)) (xs i) = w
          have hsp := siteOf_spec hmem
          rw [Equiv.symm_apply_apply] at hsp ⊢
          exact third_inj hG hA (mem_siteSet.1 hsp.1) hC (hsp.2.trans hthird.symm)
  have hmem1 : ∀ i, (Sum.inl (es (i - 1)) : OL G A) ∈ univ.filter (fun l : OL G A =>
      xs i ∈ (ontoΛ G A).nbr l ∧ ontoCoef c γ l (xs i) ≠ 0) := by
    intro i
    have : xs i ∈ act (es (i - 1)) := by rw [hcyc (i - 1), sub_add_cancel]; simp
    exact Finset.mem_filter.2 ⟨Finset.mem_univ _, (Finset.mem_filter.1 this).1,
      (Finset.mem_filter.1 this).2⟩
  have hmem2 : ∀ i, (Sum.inl (es i) : OL G A) ∈ univ.filter (fun l : OL G A =>
      xs i ∈ (ontoΛ G A).nbr l ∧ ontoCoef c γ l (xs i) ≠ 0) := by
    intro i
    have : xs i ∈ act (es i) := by rw [hcyc i]; simp
    exact Finset.mem_filter.2 ⟨Finset.mem_univ _, (Finset.mem_filter.1 this).1,
      (Finset.mem_filter.1 this).2⟩
  have hgs : ∀ i, ∃ g, g ≠ (Sum.inl (es (i - 1)) : OL G A) ∧ g ≠ Sum.inl (es i) ∧
      univ.filter (fun l : OL G A => xs i ∈ (ontoΛ G A).nbr l ∧ ontoCoef c γ l (xs i) ≠ 0) =
        {Sum.inl (es (i - 1)), Sum.inl (es i), g} :=
    fun i => exists_eq_triple (hcard3 i) (hmem1 i) (hmem2 i)
      (fun h => fin_sub_one_ne i (hes (Sum.inl_injective h)))
  choose gs hgs1 hgs2 hgs3 using hgs
  -- Lemma 3.6 excludes the cycle
  refine hcirc (ontoCoef c γ) k xs (fun i => Sum.inl (es i)) gs hxs
    (fun i j h => hes (Sum.inl_injective h)) (fun i => hcyc i) ?_ hgs3
    (fun i => ⟨hgs1 i, hgs2 i⟩) ?_ ?_
  · intro i
    have hrow := h.row _ (labT_mem (es i))
    have hc' : (N G A (labT G A (es i))).filter (fun b => c (labT G A (es i)) b ≠ 0) =
        {xs i, xs (i + 1)} := hcyc i
    rw [← Finset.sum_filter_ne_zero, hc',
      Finset.sum_pair (hxs.ne (fin_add_one_ne i).symm)] at hrow
    exact hrow
  · intro i
    have hxi : xs i ∈ act (es i) := by rw [hcyc i]; simp
    exact h.anchor_sum hG hA (mem_Acirc_of_mem_N hG (Tcirc.not_isPacketSite (labT_mem (es i)))
      (Finset.mem_filter.1 hxi).1)
  · intro i j hij l l' hll' hil hil' hjl hjl' _ _ _ _
    have hxij : xs i ≠ xs j := fun h => hij (hxs h)
    rcases l with l | p <;> rcases l' with l' | p'
    · exact hinter l l' (xs i) (xs j) (fun h => hll' (congrArg Sum.inl h)) hxij hil hjl hil' hjl'
    · exact not_two_third hG hA (labT_mem l) hil hjl hxij hil' hjl'
    · exact not_two_third hG hA (labT_mem l') hil' hjl' hxij hil hjl
    · apply hll'
      have h1 : xs i ∈ (siteSet G A ((pkE G A).symm p)).image (third G A) := hil
      have h2 : xs i ∈ (siteSet G A ((pkE G A).symm p')).image (third G A) := hil'
      obtain ⟨s, hs, hsx⟩ := mem_image.1 h1
      obtain ⟨s', hs', hsx'⟩ := mem_image.1 h2
      have hss := third_inj hG hA (mem_siteSet.1 hs) (mem_siteSet.1 hs') (hsx.trans hsx'.symm)
      rw [hss] at hs
      exact congrArg Sum.inr ((pkE G A).symm.injective
        (Pk.eq_of_isSiteOf hG hA (mem_siteSet.1 hs) (mem_siteSet.1 hs')))

/-- **Lemma 5.3 at fixed parameters.** If the directions are pairwise non-parallel and the
conclusion of Lemma 3.6 holds for `ontoΛ`, then `U ↦ X(U)` is onto. -/
theorem onto_of_circFree (hG : IsCubicGirthFive G) (hA : IsMinimumSet G A) (W : HexWalk G A)
    (x : Param G A → ℝ)
    (hpar : ∀ t ∈ Tset G A, ∀ t' ∈ Tset G A, t ≠ t' →
      cross (W.dir (phase x) t) (W.dir (phase x) t') ≠ 0)
    (hparz : ∀ t ∈ Tcirc G A, ∀ C : Pk G A, cross (W.dir (phase x) t) (zdir x C) ≠ 0)
    (hcirc : CircFree W x) : Onto W x := by
  classical
  let Φ : KT W x →ₗ[ℝ] ({t // t ∈ PS G A} → ℝ) :=
    { toFun := fun U t => Xc x U.1 t.1
      map_add' := fun U U' => by
        funext t
        show Xc x (U.1 + U'.1) t.1 = Xc x U.1 t.1 + Xc x U'.1 t.1
        rw [Xc_add]
        rfl
      map_smul' := fun r U => by
        funext t
        show Xc x (r • U.1) t.1 = r • Xc x U.1 t.1
        rw [Xc_smul]
        rfl }
  suffices hsurj : Function.Surjective Φ by
    intro f
    obtain ⟨U, hU⟩ := hsurj (fun t => f t.1)
    exact ⟨U.1, U.2, fun t ht => congrFun hU ⟨t, mem_PS.2 ht⟩⟩
  rw [← LinearMap.range_eq_top]
  by_contra hne
  obtain ⟨F, hF0, hle⟩ := Submodule.exists_le_ker_of_lt_top _ (lt_top_iff_ne_top.2 hne)
  let γ : V → ℝ := fun t =>
    if h : t ∈ PS G A then F (fun s => if (⟨t, h⟩ : {t // t ∈ PS G A}) = s then 1 else 0) else 0
  have hF : ∀ g : {t // t ∈ PS G A} → ℝ, F g = ∑ s, g s * γ s.1 := by
    intro g
    rw [LinearMap.pi_apply_eq_sum_univ F g]
    refine Finset.sum_congr rfl fun s _ => ?_
    simp only [γ, dif_pos s.2, smul_eq_mul]
  have hγ0 : ∃ t, IsPacketSite G A t ∧ γ t ≠ 0 := by
    by_contra hall
    push_neg at hall
    apply hF0
    refine LinearMap.ext fun g => ?_
    rw [hF g, LinearMap.zero_apply]
    exact Finset.sum_eq_zero fun s _ => by rw [hall s.1 (mem_PS.1 s.2), mul_zero]
  obtain ⟨t₀, ht₀, hγ₀⟩ := hγ0
  have hvan : ∀ U ∈ KT W x, ∑ t ∈ PS G A, γ t * Xc x U t = 0 := by
    intro U hU
    have h1 := hle (LinearMap.mem_range_self Φ ⟨U, hU⟩)
    rw [LinearMap.mem_ker, hF] at h1
    rw [← Finset.sum_coe_sort (PS G A)]
    refine Eq.trans ?_ h1
    refine Finset.sum_congr rfl fun s _ => ?_
    rw [mul_comm]
    rfl
  -- the load `∑ γ_e z_C[r_e]`
  let L : V → ℂ := ∑ t ∈ PS G A, Pi.single (third G A t) (γ t • zOf x t)
  have hLpair : ∀ U, pairing (Acirc G A) L U = ∑ t ∈ PS G A, γ t * Xc x U t := by
    intro U
    rw [pairing_sum_left]
    refine Finset.sum_congr rfl fun t ht => ?_
    rw [pairing_single_left, if_pos (third_mem_Acirc' hG hA (mem_PS.1 ht)),
      real_inner_smul_left]
    rfl
  have hvanL : VanishesOn (Acirc G A) L (KT W x) := fun U hU => by
    rw [hLpair]; exact hvan U hU
  obtain ⟨c, hc1, hc2⟩ := (vanishesOn_Kspace_iff (G := G) (A := Acirc G A) (W.dir (phase x))
    (Tcirc G A) (fun t ht hA' => Tcirc.notMem_anchor ht (Acirc_subset hA')) L).1 hvanL
  have hLa : ∀ a, L a = ∑ t ∈ (PS G A).filter (fun t => third G A t = a), γ t • zOf x t := by
    intro a
    simp only [L, Finset.sum_apply, Finset.sum_filter]
    refine Finset.sum_congr rfl fun t _ => ?_
    by_cases ht : third G A t = a
    · subst ht
      simp
    · rw [if_neg ht, Pi.single_eq_of_ne (Ne.symm ht)]
  have hdep : OntoDep W x c γ := by
    refine ⟨fun t ht => ?_, fun a ha => ?_⟩
    · rw [← N_Acirc hG (Tcirc.not_isPacketSite ht)]
      exact hc1 t ht
    · rw [← hLa a, ← hc2 a ha]
      refine Finset.sum_congr (Finset.filter_congr fun t ht => ?_) fun _ _ => rfl
      rw [N_Acirc hG (Tcirc.not_isPacketSite ht)]
  exact hdep.false hG hA hpar hparz hcirc ht₀ hγ₀

end Fixed

/-! ### Lemma 5.3 -/

/-- **Lemma 5.3.** Let the walks satisfy (4). For generic phases and directions `z_C` the map
`K(T°) → ⊕_C ℝ^{E_C}`, `U ↦ (X^C(U))_C`, is onto. -/
theorem generic_onto (hG : IsCubicGirthFive G) (hA : IsMinimumSet G A) (W : HexWalk G A)
    (hW : W.Nonparallel) : Generic (fun x : Param G A → ℝ => Onto W x) := by
  have h1 := generic_circFree hG hA W hW
  have h2 : Generic (fun x : Param G A → ℝ => ∀ t ∈ Tset G A, ∀ t' ∈ Tset G A, t ≠ t' →
      cross (W.dir (phase x) t) (W.dir (phase x) t') ≠ 0) :=
    (W.generic_cross_ne hW).comp_injective Sum.inl Sum.inl_injective
  have h3 := generic_cross_zdir (G := G) (A := A) W
  exact ((h1.and h2).and h3).mono fun x hx => onto_of_circFree hG hA W x hx.1.2 hx.2 hx.1.1

/-! ### Proposition 5.5 -/

/-- **Proposition 5.5 (a)**: for generic parameters the rows of `K°` are linearly independent. -/
theorem linearIndependent_rowsK_generic (hG : IsCubicGirthFive G) (hA : IsMinimumSet G A)
    (W : HexWalk G A) (hW : W.Nonparallel) :
    Generic (fun x => LinearIndependent ℝ (rowsK W x)) :=
  linearIndependent_rowsK_generic_of hG hA W hW (generic_onto hG hA W hW)

/-- **Proposition 5.5 (a)**: for generic parameters `p₀` is a regular point. -/
theorem isRegular_generic (hG : IsCubicGirthFive G) (hA : IsMinimumSet G A)
    (W : HexWalk G A) (hW : W.Nonparallel) :
    Generic (fun x => IsRegular G (p0 W x)) :=
  isRegular_generic_of hG hA W hW (generic_onto hG hA W hW)

/-- **Proposition 5.5 (b)**, with further parameters `ϑ ∈ ℝ^ι`: a load on `A°` that depends
analytically on the parameters, does not depend on the shapes, and for generic parameters does not
vanish on `K(T°)`, does not vanish on `K°` for generic parameters. -/
theorem transfer_b {ι : Type*} [Fintype ι] (hG : IsCubicGirthFive G)
    (hA : IsMinimumSet G A) (W : HexWalk G A) (hW : W.Nonparallel)
    (L : (Param G A ⊕ ι → ℝ) → V → ℂ) (hL : An L)
    (hLs : ∀ y (θ : V → ℝ), L (Sum.elim (withShape (parX y) θ) (fun i => y (.inr i))) = L y)
    (h : Generic (fun y => ¬ VanishesOn (Acirc G A) (L y) (KT W (parX y)))) :
    Generic (fun y => ¬ VanishesOn (Acirc G A) (L y) (Kcirc W (parX y))) :=
  transfer_b_of hG hA W hW (generic_onto hG hA W hW) L hL hLs h

/-- **Proposition 5.5 (b)** without further parameters. -/
theorem transfer_b' (hG : IsCubicGirthFive G) (hA : IsMinimumSet G A) (W : HexWalk G A)
    (hW : W.Nonparallel) (L : (Param G A → ℝ) → V → ℂ) (hL : An L)
    (hLs : ∀ x θ, L (withShape x θ) = L x)
    (h : Generic (fun x => ¬ VanishesOn (Acirc G A) (L x) (KT W x))) :
    Generic (fun x => ¬ VanishesOn (Acirc G A) (L x) (Kcirc W x)) :=
  transfer_b'_of hG hA W hW (generic_onto hG hA W hW) L hL hLs h

end TwoLevel

end FaithfulUnitDistance
