module

public import FaithfulUnitDistance.Collapsed.LocSparse

@[expose] public section

/-!
# Removal of a path component (Lemma 3.16 of the paper)

* `path_combinatorics`: the counting part of the proof of Lemma 3.16. The graph `L` of the
  active labels is given by its set of edges `E` (terminals, among them the two mates `e, f`);
  its vertices of degree three form a set `X` to which Lemma 3.14 applies, and the counting of
  the paper leaves a twin diamond, which contradicts compatibility, or a configuration with
  `|X| = 4`, which contradicts Lemma 3.14.
* `path_obstruction`: the special load (17) with two non-zero coefficients is not a
  combination of the rows of `T' \ {e, f}` (the paper's contradiction from (17)).
* `remove_path`: **Lemma 3.16**, in the generic form described below.

**Formulation.** As in `remove_isolate`: the parameters are `x : (components ⊕ κ) → ℝ`, the
phases are `fun C => x (Sum.inl C)`, and the load does not depend on the coordinate of the
component of `e, f`. The set `T'` consists of terminals (the paper's "set of terminals").

**Deviations from the paper.** "Almost all phases of `e, f`" is replaced by "a dense set of
phases" (`Generic.slice_update`), and the spanning argument for the spaces `D_w` by the dual
statement `core_removal` with three phases (see `LocBasic`). The paper's sentence "since the
phases of the components other than that of `e, f` are generic, `e'` and `f'` belong to the same
component" is the generic condition `generic_rot`: for terminals `s, s'` of different components,
`ρ u_s` and `u_{s'}` are not parallel, where `ρ = u_f \bar u_e` is the rotation from `u_e` to
`u_f`.
-/

namespace FaithfulUnitDistance

open SimpleGraph Finset Complex
open scoped InnerProductSpace ComplexConjugate

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
  {A : Finset V}

/-! ## Helpers -/

theorem cdet_mul_self (n ρ : ℂ) : cdet n (ρ * n) = Complex.normSq n * ρ.im := by
  simp only [cdet, Complex.mul_re, Complex.mul_im, Complex.normSq_apply]; ring

/-- The sign of the shift from `e` to `f` read off from `u_f = ± ρ u_e`. -/
theorem pos_iff_rho {u : V → ℂ} {e f : V} {ρ : ℂ} (hu : u e ≠ 0)
    (h : u f = ρ * u e ∨ u f = -(ρ * u e)) : IsPosShift u e f ↔ (ρ = ω ∨ ρ = -ω) := by
  unfold IsPosShift
  constructor
  · rintro (h1 | h1) <;> rcases h with h | h
    · exact Or.inl (mul_right_cancel₀ hu (h.symm.trans h1))
    · right
      have h2 : (-ρ) * u e = ω * u e := by rw [neg_mul, ← h, h1]
      rw [← mul_right_cancel₀ hu h2, neg_neg]
    · right
      apply mul_right_cancel₀ hu
      rw [← h, h1, neg_mul]
    · left
      exact mul_right_cancel₀ hu (neg_injective (h.symm.trans h1))
  · rintro (rfl | rfl)
    · exact h
    · rcases h with h | h
      · right; rw [h, neg_mul]
      · left; rw [h, neg_mul, neg_neg]

/-- A two-element set containing `x` is `{x, y}`. -/
theorem exists_eq_pair_of_card_two {E : Finset V} (h : E.card = 2) {x : V} (hx : x ∈ E) :
    ∃ y, y ≠ x ∧ E = {x, y} := by
  obtain ⟨p, q, hpq, hE⟩ := Finset.card_eq_two.1 h
  rw [hE] at hx
  simp only [Finset.mem_insert, Finset.mem_singleton] at hx
  rcases hx with rfl | rfl
  · exact ⟨q, Ne.symm hpq, hE⟩
  · exact ⟨p, hpq, by rw [hE, Finset.pair_comm]⟩

/-- An anchor whose three neighbours are terminals with anchors in `S` has three different
partners in `S`; if `S` has only three other elements, every one of them is a partner. -/
theorem partners (hG : IsCubicGirthFive G) {x : V} (hx : x ∈ A) {S : Finset V}
    (h : ∀ t, G.Adj x t → IsTerminal G A t ∧ N G A t ⊆ S) :
    3 ≤ (S.erase x).card ∧
      ((S.erase x).card = 3 → ∀ q ∈ S, q ≠ x → ∃ t, G.Adj x t ∧ PiEdge G A t x q) := by
  have hc : (G.neighborFinset x).card = 3 := by
    rw [SimpleGraph.card_neighborFinset_eq_degree, hG.cubic x]
  obtain ⟨t₁, t₂, t₃, h12, h13, h23, hnb⟩ := Finset.card_eq_three.1 hc
  have hadj : ∀ t ∈ ({t₁, t₂, t₃} : Finset V), G.Adj x t := fun t ht => by
    rw [← hnb, SimpleGraph.mem_neighborFinset] at ht; exact ht
  have ha1 := hadj t₁ (by simp)
  have ha2 := hadj t₂ (by simp)
  have ha3 := hadj t₃ (by simp)
  obtain ⟨y₁, hxy₁, hN₁⟩ := loc_exists_N_eq_pair hG (h t₁ ha1).1 (loc_mem_N_iff.2 ⟨ha1.symm, hx⟩)
  obtain ⟨y₂, hxy₂, hN₂⟩ := loc_exists_N_eq_pair hG (h t₂ ha2).1 (loc_mem_N_iff.2 ⟨ha2.symm, hx⟩)
  obtain ⟨y₃, hxy₃, hN₃⟩ := loc_exists_N_eq_pair hG (h t₃ ha3).1 (loc_mem_N_iff.2 ⟨ha3.symm, hx⟩)
  have p1 : PiEdge G A t₁ x y₁ := ⟨(h t₁ ha1).1, hxy₁, hN₁⟩
  have p2 : PiEdge G A t₂ x y₂ := ⟨(h t₂ ha2).1, hxy₂, hN₂⟩
  have p3 : PiEdge G A t₃ x y₃ := ⟨(h t₃ ha3).1, hxy₃, hN₃⟩
  have hy12 : y₁ ≠ y₂ := fun hy => h12 (PiEdge.unique hG p1 (by rw [hy]; exact p2))
  have hy13 : y₁ ≠ y₃ := fun hy => h13 (PiEdge.unique hG p1 (by rw [hy]; exact p3))
  have hy23 : y₂ ≠ y₃ := fun hy => h23 (PiEdge.unique hG p2 (by rw [hy]; exact p3))
  have hyS : ∀ {t y : V}, G.Adj x t → x ≠ y → N G A t = {x, y} → y ∈ S.erase x :=
    fun ht hxy hN => Finset.mem_erase.2 ⟨Ne.symm hxy, (h _ ht).2 (by rw [hN]; simp)⟩
  have hsub : ({y₁, y₂, y₃} : Finset V) ⊆ S.erase x := by
    intro y hy
    simp only [Finset.mem_insert, Finset.mem_singleton] at hy
    rcases hy with rfl | rfl | rfl
    · exact hyS ha1 hxy₁ hN₁
    · exact hyS ha2 hxy₂ hN₂
    · exact hyS ha3 hxy₃ hN₃
  have hc3 : ({y₁, y₂, y₃} : Finset V).card = 3 :=
    Finset.card_eq_three.2 ⟨_, _, _, hy12, hy13, hy23, rfl⟩
  refine ⟨hc3.symm.trans_le (Finset.card_le_card hsub), fun h3 q hq hqx => ?_⟩
  have heq := Finset.eq_of_subset_of_card_le hsub (by rw [h3, hc3])
  have hq' : q ∈ ({y₁, y₂, y₃} : Finset V) := by rw [heq]; exact Finset.mem_erase.2 ⟨hqx, hq⟩
  simp only [Finset.mem_insert, Finset.mem_singleton] at hq'
  rcases hq' with rfl | rfl | rfl
  · exact ⟨t₁, ha1, p1⟩
  · exact ⟨t₂, ha2, p2⟩
  · exact ⟨t₃, ha3, p3⟩

/-- Four anchors every two of which are joined by an edge of `Π` form a packet. -/
theorem packet_of_sites (hG : IsCubicGirthFive G) {Q : Finset V} (hQA : Q ⊆ A)
    (hcard : Q.card = 4) (hs : ∀ a ∈ Q, ∀ b ∈ Q, a ≠ b → ∃ t, PiEdge G A t a b) :
    IsPacket G A Q := by
  refine ⟨hQA, hcard, fun a ha b hb hab => ?_, ?_⟩
  · obtain ⟨t, ht⟩ := hs a ha b hb hab
    exact ⟨t, ht.adj_left, ht.adj_right⟩
  · intro a ha b hb c hc d hd t hab hcd hat hbt hct hdt
    obtain ⟨s, hs'⟩ := hs a ha b hb hab
    have hts : t = s := hG.common_neighbour_unique hab hat hbt hs'.adj_left hs'.adj_right
    subst hts
    rw [← hs'.2.2]
    exact locN_eq_pair hG hs'.1 (loc_mem_N_iff.2 ⟨hct.symm, hQA hc⟩) (loc_mem_N_iff.2 ⟨hdt.symm, hQA hd⟩) hcd

/-- If every two elements of `Q` are joined by an edge of `Π` that lies in `T'`, then `T'`
contains the packet `Q`. -/
theorem containsPacket_of_sites (hG : IsCubicGirthFive G) {T' Q : Finset V}
    (hs : ∀ a ∈ Q, ∀ b ∈ Q, a ≠ b → ∃ t ∈ T', PiEdge G A t a b) : ContainsPacket G T' Q := by
  intro a ha b hb hab t hat hbt
  obtain ⟨s, hsT, hs'⟩ := hs a ha b hb hab
  have hts : t = s := hG.common_neighbour_unique hab hat hbt hs'.adj_left hs'.adj_right
  rw [hts]
  exact hsT

/-- A symmetric relation on four elements, given on the six pairs. -/
theorem forall_pairs_four {P : V → V → Prop} (hsymm : ∀ a b, P a b → P b a) {x y z w : V}
    (hxy : P x y) (hxz : P x z) (hxw : P x w) (hyz : P y z) (hyw : P y w) (hzw : P z w) :
    ∀ a ∈ ({x, y, z, w} : Finset V), ∀ b ∈ ({x, y, z, w} : Finset V), a ≠ b → P a b := by
  intro a ha b hb hab
  simp only [Finset.mem_insert, Finset.mem_singleton] at ha hb
  rcases ha with rfl | rfl | rfl | rfl <;> rcases hb with rfl | rfl | rfl | rfl <;>
    first | exact absurd rfl hab | assumption | (apply hsymm; assumption)

/-- The rows of two mates `e, f` are independent modulo the other rows. -/
theorem two_rows_indep {u : V → ℂ} {T'' : Finset V} {e f i j k l : V} {ρ : ℂ}
    (h : RowsIndep G A u (insert e (insert f T''))) (he : e ∉ insert f T'') (hf : f ∉ T'')
    (hNe : N G A e = {i, j}) (hNf : N G A f = {k, l}) (hij : i ≠ j) (hkl : k ≠ l)
    (hρ : u f = ρ * u e) {α β : ℝ}
    (hmem : muPath i j k l ρ (α • u e, β • u e) ∈ combSpace G A u T'') : α = 0 ∧ β = 0 := by
  classical
  set ce : V → ℝ := fun d => if d = i then α else -α with hce
  set cf : V → ℝ := fun d => if d = k then β else -β with hcf
  have hre : rowLoad (u e) (N G A e) ce = single i (α • u e) - single j (α • u e) := by
    rw [hNe, rowLoad_pair hij (by simp [hce, Ne.symm hij])]; simp [hce]
  have hrf : rowLoad (u f) (N G A f) cf = single k (β • u f) - single l (β • u f) := by
    rw [hNf, rowLoad_pair hkl (by simp [hcf, Ne.symm hkl])]; simp [hcf]
  have hse : ∑ d ∈ N G A e, ce d = 0 := by
    rw [hNe, Finset.sum_pair hij]; simp [hce, Ne.symm hij]
  have hsf : ∑ d ∈ N G A f, cf d = 0 := by
    rw [hNf, Finset.sum_pair hkl]; simp [hcf, Ne.symm hkl]
  have hμ : muPath i j k l ρ (α • u e, β • u e) =
      rowLoad (u e) (N G A e) ce + rowLoad (u f) (N G A f) cf := by
    rw [hre, hrf, muPath_apply, hρ, mul_smul_comm]
    abel
  have hm2 : rowLoad (u e) (N G A e) ce + rowLoad (u f) (N G A f) cf ∈ combSpace G A u T'' := by
    rw [← hμ]; exact hmem
  have hfrow : rowLoad (u f) (N G A f) cf ∈ combSpace G A u (insert f T'') := by
    rw [hrf, single_smul', single_smul', ← smul_sub]
    exact Submodule.smul_mem _ _ (pair_row_mem (Finset.mem_insert_self f T'')
      (by rw [hNf]; simp) (by rw [hNf]; simp) hkl)
  have h1 : rowLoad (u e) (N G A e) ce ∈ combSpace G A u (insert f T'') := by
    have := Submodule.sub_mem _ (combSpace_le_insert hf hm2) hfrow
    rwa [add_sub_cancel_right] at this
  have hα := h.coeff_insert he hse h1 i (by rw [hNe]; simp)
  have hα' : α = 0 := by simpa [hce] using hα
  have hce0 : rowLoad (u e) (N G A e) ce = 0 := by
    rw [hre, hα', zero_smul, single_zero', single_zero', sub_self]
  rw [hce0, zero_add] at hm2
  have hRI2 : RowsIndep G A u (insert f T'') := h.mono (Finset.subset_insert _ _)
  have hβ := hRI2.coeff_insert hf hsf hm2 k (by rw [hNf]; simp)
  exact ⟨hα', by simpa [hcf] using hβ⟩

/-- For terminals of different components, `ρ u_s` and `u_{s'}` are not parallel for generic
phases. -/
theorem generic_rot (W : HexWalk G A) {κ : Type*} [Fintype κ] {T'' : Finset V}
    (hT'' : T'' ⊆ Tset G A) {ρ : ℂ} (hρ : ρ ≠ 0) :
    Generic (fun x : ((forestGraph G A).ConnectedComponent ⊕ κ) → ℝ =>
      ∀ s ∈ T'', ∀ s' ∈ T'', comp G A s ≠ comp G A s' →
        cdet (ρ * W.dir (fun C => x (Sum.inl C)) s) (W.dir (fun C => x (Sum.inl C)) s') ≠ 0) := by
  classical
  refine Generic.finset_forall T'' fun s hs => Generic.finset_forall T'' fun s' hs' => ?_
  have hsT : InT G A s := (Finset.mem_filter.1 (hT'' hs)).2
  have hsT' : InT G A s' := (Finset.mem_filter.1 (hT'' hs')).2
  by_cases hC : comp G A s = comp G A s'
  · exact Generic.of_forall fun x h => absurd hC h
  · refine (generic_cdet_ne (κ := κ) hC (mul_ne_zero hρ (W.loc_u_ne_zero hsT.1))
      (W.loc_u_ne_zero hsT'.1)).mono fun x hx _ => ?_
    unfold HexWalk.dir
    rw [mul_left_comm ρ]
    exact hx

/-! ## The counting part of Lemma 3.16 -/

/-- **The counting in the proof of Lemma 3.16.** `E` is the set of edges of the graph `L` of active
labels, `deg d` the degree of the anchor `d` in `L`. The hypotheses are the facts on `L` derived
from the dependence (17): degrees two and three, degree two only at anchors of exactly one of
`e, f`, at most one such anchor for each of `e, f` (`hHe`, `hHf`), and the equal shifts (18) at
the second edges `e', f'` of the vertices of degree two (`hmate`). -/
theorem path_combinatorics (hG : IsCubicGirthFive G) (hA : IsMinimumSet G A) (W : HexWalk G A)
    (hW : W.Compatible) {T' : Finset V} (hterm : ∀ s ∈ T', IsTerminal G A s)
    (hcl : ClosedUnderMates G A T') (hnp : ∀ Q, IsPacket G A Q → ¬ ContainsPacket G T' Q)
    {e f : V} (hef : AreMates G A e f) {E : Finset V} (hE : E ⊆ T') (heE : e ∈ E) (hfE : f ∈ E)
    (deg : V → ℕ) (hdeg_def : ∀ d, (E.filter fun s => d ∈ N G A s).card = deg d)
    (hdeg : ∀ d ∈ A, (∃ s ∈ E, d ∈ N G A s) → deg d = 3 ∨
      (deg d = 2 ∧ ((d ∈ N G A e ∧ d ∉ N G A f) ∨ (d ∈ N G A f ∧ d ∉ N G A e))))
    (hHe : ∀ d₁ d₂, deg d₁ = 2 → deg d₂ = 2 → d₁ ∈ N G A e → d₂ ∈ N G A e →
      d₁ ∉ N G A f → d₂ ∉ N G A f → d₁ = d₂)
    (hHf : ∀ d₁ d₂, deg d₁ = 2 → deg d₂ = 2 → d₁ ∈ N G A f → d₂ ∈ N G A f →
      d₁ ∉ N G A e → d₂ ∉ N G A e → d₁ = d₂)
    (hmate : ∀ u v e' f', u ∈ N G A e → u ∉ N G A f → v ∈ N G A f → v ∉ N G A e →
      (E.filter fun s => u ∈ N G A s) = {e, e'} → (E.filter fun s => v ∈ N G A s) = {f, f'} →
      e' ≠ e → f' ≠ f → AreMates G A e' f' ∧ (IsPosShift W.u e f ↔ IsPosShift W.u e' f')) :
    False := by
  classical
  have hne_ef : e ≠ f := hef.2.2.1
  have hET : ∀ s ∈ E, IsTerminal G A s := fun s hs => hterm s (hE hs)
  -- the active anchors
  obtain ⟨𝒜, h𝒜⟩ : ∃ 𝒜 : Finset V, 𝒜 = A.filter fun d => ∃ s ∈ E, d ∈ N G A s := ⟨_, rfl⟩
  have mem𝒜 : ∀ d, d ∈ 𝒜 ↔ d ∈ A ∧ ∃ s ∈ E, d ∈ N G A s := fun d => by
    rw [h𝒜, Finset.mem_filter]
  have hN𝒜 : ∀ s ∈ E, N G A s ⊆ 𝒜 := fun s hs d hd =>
    (mem𝒜 d).2 ⟨(loc_mem_N_iff.1 hd).2, s, hs, hd⟩
  have hdeg𝒜 : ∀ d ∈ 𝒜, deg d = 3 ∨
      (deg d = 2 ∧ ((d ∈ N G A e ∧ d ∉ N G A f) ∨ (d ∈ N G A f ∧ d ∉ N G A e))) :=
    fun d hd => hdeg d ((mem𝒜 d).1 hd).1 ((mem𝒜 d).1 hd).2
  -- at a vertex of degree three all neighbours are labels
  have hfull : ∀ d ∈ A, deg d = 3 → ∀ t, G.Adj d t → t ∈ E := by
    intro d hd h3 t ht
    have hsub : (E.filter fun s => d ∈ N G A s) ⊆ G.neighborFinset d := by
      intro s hs
      rw [SimpleGraph.mem_neighborFinset]
      exact (loc_mem_N_iff.1 (Finset.mem_filter.1 hs).2).1.symm
    have heq := Finset.eq_of_subset_of_card_le hsub (by
      rw [SimpleGraph.card_neighborFinset_eq_degree, hG.cubic d, hdeg_def, h3])
    have ht' : t ∈ G.neighborFinset d := by rw [SimpleGraph.mem_neighborFinset]; exact ht
    rw [← heq] at ht'
    exact (Finset.mem_filter.1 ht').1
  -- the vertices of degree three and two
  obtain ⟨X, hXdef⟩ : ∃ X : Finset V, X = 𝒜.filter fun d => deg d = 3 := ⟨_, rfl⟩
  obtain ⟨H, hHdef⟩ : ∃ H : Finset V, H = 𝒜.filter fun d => ¬ deg d = 3 := ⟨_, rfl⟩
  have memX : ∀ d, d ∈ X ↔ d ∈ 𝒜 ∧ deg d = 3 := fun d => by rw [hXdef, Finset.mem_filter]
  have memH : ∀ d, d ∈ H ↔ d ∈ 𝒜 ∧ deg d = 2 ∧
      ((d ∈ N G A e ∧ d ∉ N G A f) ∨ (d ∈ N G A f ∧ d ∉ N G A e)) := by
    intro d
    rw [hHdef, Finset.mem_filter]
    constructor
    · rintro ⟨hd, h3⟩
      rcases hdeg𝒜 d hd with h | h
      · exact absurd h h3
      · exact ⟨hd, h⟩
    · rintro ⟨hd, h2, -⟩
      exact ⟨hd, by omega⟩
  have hcardXH : X.card + H.card = 𝒜.card := by
    rw [hXdef, hHdef]; exact Finset.card_filter_add_card_filter_not _
  have hXA : ∀ x ∈ X, x ∈ A := fun x hx => ((mem𝒜 x).1 ((memX x).1 hx).1).1
  have hX𝒜 : ∀ x ∈ X, x ∈ 𝒜 := fun x hx => ((memX x).1 hx).1
  have hXfull : ∀ x ∈ X, ∀ t, G.Adj x t → t ∈ E := fun x hx =>
    hfull x (hXA x hx) ((memX x).1 hx).2
  have hXrig : ∀ x ∈ X, IsRigid G A x ∧ ∀ w, G.Adj x w → IsTerminal G A w := fun x hx =>
    ⟨⟨hXA x hx, fun w hw => ⟨(hET w (hXfull x hx w hw)).1, le_of_eq (hET w (hXfull x hx w hw)).2⟩⟩,
      fun w hw => hET w (hXfull x hx w hw)⟩
  have hXnp : ∀ Q, Q ⊆ X → ¬ IsPacket G A Q := fun Q hQX hQ =>
    hnp Q hQ fun a ha b hb hab t hat hbt => hE (hXfull a (hQX ha) t hat)
  -- double counting of the incidences of `L`
  have hdc : 2 * E.card = 3 * X.card + 2 * H.card := by
    have h : ∑ s ∈ E, (𝒜.filter fun d => d ∈ N G A s).card =
        ∑ d ∈ 𝒜, (E.filter fun s => d ∈ N G A s).card :=
      Finset.sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow (fun s d => d ∈ N G A s)
    have h1 : ∀ s ∈ E, (𝒜.filter fun d => d ∈ N G A s).card = 2 := by
      intro s hs
      rw [Finset.filter_mem_eq_inter, Finset.inter_eq_right.2 (hN𝒜 s hs),
        card_N_of_isTerminal hG (hET s hs)]
    rw [Finset.sum_congr rfl h1, Finset.sum_const, smul_eq_mul] at h
    have h2 : ∑ d ∈ 𝒜, (E.filter fun s => d ∈ N G A s).card = 3 * X.card + 2 * H.card := by
      simp only [hdeg_def]
      rw [← Finset.sum_filter_add_sum_filter_not 𝒜 (fun d => deg d = 3), ← hXdef, ← hHdef,
        Finset.sum_congr rfl (fun d hd => ((memX d).1 hd).2),
        Finset.sum_congr rfl (fun d hd => ((memH d).1 hd).2.1)]
      simp only [Finset.sum_const, smul_eq_mul]
      ring
    omega
  -- at most `|X|` edges inside `X` (Lemma 3.14), the others meet `H`
  have hinner : (E.filter fun s => N G A s ⊆ X) ⊆ innerEdges G A X := fun s hs =>
    mem_innerEdges.2 ⟨hET s (Finset.mem_filter.1 hs).1, (Finset.mem_filter.1 hs).2⟩
  have hL315 := card_innerEdges_le hG hA hXrig hXnp
  have hout : (E.filter fun s => ¬ N G A s ⊆ X) ⊆
      H.biUnion fun d => E.filter fun s => d ∈ N G A s := by
    intro s hs
    obtain ⟨hsE, hsX⟩ := Finset.mem_filter.1 hs
    obtain ⟨d, hdN, hdX⟩ := Finset.not_subset.1 hsX
    have hd𝒜 := hN𝒜 s hsE hdN
    refine Finset.mem_biUnion.2 ⟨d, ?_, Finset.mem_filter.2 ⟨hsE, hdN⟩⟩
    rw [hHdef, Finset.mem_filter]
    exact ⟨hd𝒜, fun h3 => hdX ((memX d).2 ⟨hd𝒜, h3⟩)⟩
  have hbu : (H.biUnion fun d => E.filter fun s => d ∈ N G A s).card ≤ 2 * H.card := by
    refine Finset.card_biUnion_le.trans ?_
    rw [Finset.sum_congr rfl (fun d hd => (hdeg_def d).trans ((memH d).1 hd).2.1),
      Finset.sum_const, smul_eq_mul, mul_comm]
  have hEcard : E.card ≤ X.card + 2 * H.card := by
    have := Finset.card_filter_add_card_filter_not (s := E) (fun s => N G A s ⊆ X)
    have h1 := (Finset.card_le_card hinner).trans hL315
    have h2 := (Finset.card_le_card hout).trans hbu
    omega
  -- `|H| ≤ 2`
  have hHsub : H ⊆ (H.filter fun d => d ∈ N G A e) ∪ (H.filter fun d => d ∈ N G A f) := by
    intro d hd
    obtain ⟨-, -, h⟩ := (memH d).1 hd
    rcases h with ⟨h1, -⟩ | ⟨h1, -⟩
    · exact Finset.mem_union_left _ (Finset.mem_filter.2 ⟨hd, h1⟩)
    · exact Finset.mem_union_right _ (Finset.mem_filter.2 ⟨hd, h1⟩)
  have hnotf : ∀ d ∈ H, d ∈ N G A e → d ∉ N G A f := by
    intro d hd hde
    rcases ((memH d).1 hd).2.2 with ⟨_, h⟩ | ⟨_, h⟩
    · exact h
    · exact absurd hde h
  have hnote : ∀ d ∈ H, d ∈ N G A f → d ∉ N G A e := by
    intro d hd hdf
    rcases ((memH d).1 hd).2.2 with ⟨_, h⟩ | ⟨_, h⟩
    · exact absurd hdf h
    · exact h
  have hHe1 : (H.filter fun d => d ∈ N G A e).card ≤ 1 := by
    rw [Finset.card_le_one]
    intro d₁ h₁ d₂ h₂
    obtain ⟨h₁H, h₁e⟩ := Finset.mem_filter.1 h₁
    obtain ⟨h₂H, h₂e⟩ := Finset.mem_filter.1 h₂
    exact hHe d₁ d₂ ((memH d₁).1 h₁H).2.1 ((memH d₂).1 h₂H).2.1 h₁e h₂e
      (hnotf d₁ h₁H h₁e) (hnotf d₂ h₂H h₂e)
  have hHf1 : (H.filter fun d => d ∈ N G A f).card ≤ 1 := by
    rw [Finset.card_le_one]
    intro d₁ h₁ d₂ h₂
    obtain ⟨h₁H, h₁f⟩ := Finset.mem_filter.1 h₁
    obtain ⟨h₂H, h₂f⟩ := Finset.mem_filter.1 h₂
    exact hHf d₁ d₂ ((memH d₁).1 h₁H).2.1 ((memH d₂).1 h₂H).2.1 h₁f h₂f
      (hnote d₁ h₁H h₁f) (hnote d₂ h₂H h₂f)
  have hHunion := (Finset.card_le_card hHsub).trans (Finset.card_union_le _ _)
  -- `L` has at least three vertices, and at least four if `X ≠ ∅`
  have h𝒜3 : 3 ≤ 𝒜.card := by
    obtain ⟨i, j, hij, hNe⟩ := Finset.card_eq_two.1 (card_N_of_isTerminal hG hef.1)
    have hd : ∃ d ∈ N G A f, d ∉ N G A e := by
      by_contra hc
      push Not at hc
      have hsub : N G A f ⊆ N G A e := fun d hd => hc d hd
      have heq := Finset.eq_of_subset_of_card_le hsub (by
        rw [card_N_of_isTerminal hG hef.1, card_N_of_isTerminal hG hef.2.1])
      exact hne_ef (PiEdge.unique hG ⟨hef.1, hij, hNe⟩ ⟨hef.2.1, hij, heq.trans hNe⟩)
    obtain ⟨d, hdf, hde⟩ := hd
    have hsub : insert d (N G A e) ⊆ 𝒜 :=
      Finset.insert_subset (hN𝒜 f hfE hdf) (hN𝒜 e heE)
    have := Finset.card_le_card hsub
    rw [Finset.card_insert_of_notMem hde, card_N_of_isTerminal hG hef.1] at this
    omega
  have hX0 : X.card = 0 ∨ 4 ≤ 𝒜.card := by
    rcases Finset.eq_empty_or_nonempty X with h | ⟨x, hx⟩
    · left; rw [h]; rfl
    · right
      have h := (partners hG (hXA x hx) (S := 𝒜) fun t ht =>
        ⟨hET t (hXfull x hx t ht), hN𝒜 t (hXfull x hx t ht)⟩).1
      rw [Finset.card_erase_of_mem (hX𝒜 x hx)] at h
      omega
  have hnum : H.card = 2 ∧ (X.card = 2 ∨ X.card = 4) := by omega
  obtain ⟨hH2, hX24⟩ := hnum
  -- the vertices `u, v` of degree two
  obtain ⟨u, hu⟩ : (H.filter fun d => d ∈ N G A e).Nonempty := by
    rw [← Finset.card_pos]; omega
  obtain ⟨v, hv⟩ : (H.filter fun d => d ∈ N G A f).Nonempty := by
    rw [← Finset.card_pos]; omega
  obtain ⟨huH, hue⟩ := Finset.mem_filter.1 hu
  obtain ⟨hvH, hvf⟩ := Finset.mem_filter.1 hv
  have huf : u ∉ N G A f := hnotf u huH hue
  have hve : v ∉ N G A e := hnote v hvH hvf
  have hu2 : deg u = 2 := ((memH u).1 huH).2.1
  have hv2 : deg v = 2 := ((memH v).1 hvH).2.1
  have huv : u ≠ v := fun h => hve (h ▸ hue)
  have huX : u ∉ X := fun h => by have := ((memX u).1 h).2; omega
  have hvX : v ∉ X := fun h => by have := ((memX v).1 h).2; omega
  have hHuv : ∀ w ∈ H, w = u ∨ w = v := by
    intro w hw
    by_contra hc
    push Not at hc
    have hsub : ({u, v, w} : Finset V) ⊆ H := by
      intro a ha
      simp only [Finset.mem_insert, Finset.mem_singleton] at ha
      rcases ha with rfl | rfl | rfl
      · exact huH
      · exact hvH
      · exact hw
    have := Finset.card_le_card hsub
    rw [Finset.card_eq_three.2 ⟨u, v, w, huv, Ne.symm hc.1, Ne.symm hc.2, rfl⟩] at this
    omega
  have htoX : ∀ w ∈ 𝒜, w ≠ u → w ≠ v → w ∈ X := by
    intro w hw hwu hwv
    by_contra hwX
    have hwH : w ∈ H := by
      rw [hHdef, Finset.mem_filter]
      exact ⟨hw, fun h3 => hwX ((memX w).2 ⟨hw, h3⟩)⟩
    rcases hHuv w hwH with h | h
    · exact hwu h
    · exact hwv h
  -- the labels at `u` and `v`
  have hlab : ∀ d t, deg d = 2 → t ∈ E → d ∈ N G A t →
      ∃ t', t' ≠ t ∧ (E.filter fun s => d ∈ N G A s) = {t, t'} := fun d t h2 htE hdt =>
    exists_eq_pair_of_card_two ((hdeg_def d).trans h2) (Finset.mem_filter.2 ⟨htE, hdt⟩)
  obtain ⟨e', he'e, hEu⟩ := hlab u e hu2 heE hue
  obtain ⟨f', hf'f, hEv⟩ := hlab v f hv2 hfE hvf
  obtain ⟨hm', hshift⟩ := hmate u v e' f' hue huf hvf hve hEu hEv he'e hf'f
  have he'E : e' ∈ E ∧ u ∈ N G A e' := by
    have : e' ∈ E.filter fun s => u ∈ N G A s := by rw [hEu]; simp
    exact Finset.mem_filter.1 this
  have hf'E : f' ∈ E ∧ v ∈ N G A f' := by
    have : f' ∈ E.filter fun s => v ∈ N G A s := by rw [hEv]; simp
    exact Finset.mem_filter.1 this
  have hlabu : ∀ s ∈ E, u ∈ N G A s → s = e ∨ s = e' := by
    intro s hs hus
    have : s ∈ E.filter fun s => u ∈ N G A s := Finset.mem_filter.2 ⟨hs, hus⟩
    rw [hEu] at this
    simpa using this
  have hlabv : ∀ s ∈ E, v ∈ N G A s → s = f ∨ s = f' := by
    intro s hs hvs
    have : s ∈ E.filter fun s => v ∈ N G A s := Finset.mem_filter.2 ⟨hs, hvs⟩
    rw [hEv] at this
    simpa using this
  have he'f : e' ≠ f := fun h => huf (h ▸ he'E.2)
  have hf'e : f' ≠ e := fun h => hve (h ▸ hf'E.2)
  have he'f' : e' ≠ f' := hm'.2.2.1
  -- the other anchors of `e, e', f, f'`
  obtain ⟨we, hu_we, hNe'⟩ := loc_exists_N_eq_pair hG hef.1 hue
  obtain ⟨we', hu_we', hNe''⟩ := loc_exists_N_eq_pair hG (hET e' he'E.1) he'E.2
  obtain ⟨wf, hv_wf, hNf'⟩ := loc_exists_N_eq_pair hG hef.2.1 hvf
  obtain ⟨wf', hv_wf', hNf''⟩ := loc_exists_N_eq_pair hG (hET f' hf'E.1) hf'E.2
  have hwe𝒜 : we ∈ 𝒜 := hN𝒜 e heE (by rw [hNe']; simp)
  have hwe'𝒜 : we' ∈ 𝒜 := hN𝒜 e' he'E.1 (by rw [hNe'']; simp)
  have hwf𝒜 : wf ∈ 𝒜 := hN𝒜 f hfE (by rw [hNf']; simp)
  have hwf'𝒜 : wf' ∈ 𝒜 := hN𝒜 f' hf'E.1 (by rw [hNf'']; simp)
  have hwe_v : we ≠ v := fun h => hve (by rw [hNe', h]; simp)
  have hwe'_v : we' ≠ v := by
    intro h
    have hv' : v ∈ N G A e' := by rw [hNe'', h]; simp
    rcases hlabv e' he'E.1 hv' with h1 | h1
    · exact he'f h1
    · exact he'f' h1
  have hwf_u : wf ≠ u := fun h => huf (by rw [hNf', h]; simp)
  have hwf'_u : wf' ≠ u := by
    intro h
    have hu' : u ∈ N G A f' := by rw [hNf'', h]; simp
    rcases hlabu f' hf'E.1 hu' with h1 | h1
    · exact hf'e h1
    · exact he'f' h1.symm
  have hweX : we ∈ X := htoX we hwe𝒜 (Ne.symm hu_we) hwe_v
  have hwe'X : we' ∈ X := htoX we' hwe'𝒜 (Ne.symm hu_we') hwe'_v
  have hwfX : wf ∈ X := htoX wf hwf𝒜 hwf_u (Ne.symm hv_wf)
  have hwf'X : wf' ∈ X := htoX wf' hwf'𝒜 hwf'_u (Ne.symm hv_wf')
  have pe : PiEdge G A e u we := ⟨hef.1, hu_we, hNe'⟩
  have pe' : PiEdge G A e' u we' := ⟨hET e' he'E.1, hu_we', hNe''⟩
  have pf : PiEdge G A f v wf := ⟨hef.2.1, hv_wf, hNf'⟩
  have pf' : PiEdge G A f' v wf' := ⟨hET f' hf'E.1, hv_wf', hNf''⟩
  have hwe_we' : we ≠ we' := fun h => he'e (PiEdge.unique hG pe (by rw [h]; exact pe')).symm
  have hwf_wf' : wf ≠ wf' := fun h => hf'f (PiEdge.unique hG pf (by rw [h]; exact pf')).symm
  have huA : u ∈ A := (loc_mem_N_iff.1 hue).2
  have hvA : v ∈ A := (loc_mem_N_iff.1 hvf).2
  rcases hX24 with hX2 | hX4
  · -- `|X| = 2`: a twin diamond
    have hXeq : ∀ w ∈ X, w = we ∨ w = we' := by
      intro w hw
      by_contra hc
      push Not at hc
      have hsub : ({we, we', w} : Finset V) ⊆ X := by
        intro a ha
        simp only [Finset.mem_insert, Finset.mem_singleton] at ha
        rcases ha with rfl | rfl | rfl
        · exact hweX
        · exact hwe'X
        · exact hw
      have := Finset.card_le_card hsub
      rw [Finset.card_eq_three.2 ⟨we, we', w, hwe_we', Ne.symm hc.1, Ne.symm hc.2, rfl⟩] at this
      omega
    have hff : (wf = we ∧ wf' = we') ∨ (wf = we' ∧ wf' = we) := by
      rcases hXeq wf hwfX with h1 | h1 <;> rcases hXeq wf' hwf'X with h2 | h2
      · exact absurd (h1.trans h2.symm) hwf_wf'
      · exact Or.inl ⟨h1, h2⟩
      · exact Or.inr ⟨h1, h2⟩
      · exact absurd (h1.trans h2.symm) hwf_wf'
    have h𝒜4 : 𝒜.card = 4 := by omega
    obtain ⟨t₀, ht₀adj, ht₀⟩ := (partners hG (hXA we hweX) (S := 𝒜) fun t ht =>
      ⟨hET t (hXfull we hweX t ht), hN𝒜 t (hXfull we hweX t ht)⟩).2
      (by rw [Finset.card_erase_of_mem hwe𝒜, h𝒜4]) we' hwe'𝒜 (Ne.symm hwe_we')
    have ht₀T : t₀ ∈ T' := hE (hXfull we hweX t₀ ht₀adj)
    have hvy : ∃ s ∈ T', PiEdge G A s v we := by
      rcases hff with ⟨h1, -⟩ | ⟨-, h2⟩
      · exact ⟨f, hE hfE, by rw [← h1]; exact pf⟩
      · exact ⟨f', hE hf'E.1, by rw [← h2]; exact pf'⟩
    have hvz : ∃ s ∈ T', PiEdge G A s v we' := by
      rcases hff with ⟨-, h2⟩ | ⟨h1, -⟩
      · exact ⟨f', hE hf'E.1, by rw [← h2]; exact pf'⟩
      · exact ⟨f, hE hfE, by rw [← h1]; exact pf⟩
    have hweA : we ∈ A := hXA we hweX
    have hwe'A : we' ∈ A := hXA we' hwe'X
    have huv' : ¬ ∃ t, PiEdge G A t u v := by
      rintro ⟨t, ht⟩
      have hQA : ({u, v, we, we'} : Finset V) ⊆ A := by
        intro a ha
        simp only [Finset.mem_insert, Finset.mem_singleton] at ha
        rcases ha with rfl | rfl | rfl | rfl <;> assumption
      have hQc : ({u, v, we, we'} : Finset V).card = 4 := by
        rw [Finset.card_insert_of_notMem (by simp [huv, hu_we, hu_we']),
          Finset.card_insert_of_notMem (by simp [Ne.symm hwe_v, Ne.symm hwe'_v]),
          Finset.card_pair hwe_we']
      have hQ : IsPacket G A {u, v, we, we'} :=
        packet_of_sites hG hQA hQc (forall_pairs_four (P := fun a b => ∃ t, PiEdge G A t a b)
          (fun a b ⟨t, h⟩ => ⟨t, h.symm⟩) ⟨t, ht⟩ ⟨e, pe⟩ ⟨e', pe'⟩
          (let ⟨s, _, h⟩ := hvy; ⟨s, h⟩) (let ⟨s, _, h⟩ := hvz; ⟨s, h⟩) ⟨t₀, ht₀⟩)
      rcases hQ.structure hG hA with hiso | ⟨_, hmates⟩
      · have h0 := (hiso u (by simp) we (by simp) hu_we e pe.adj_left pe.adj_right).2
        rw [hef.1.2] at h0
        exact one_ne_zero h0
      · have htt₀ : AreMates G A t t₀ := hmates u (by simp) v (by simp) we (by simp) we'
          (by simp) huv hu_we hu_we' (Ne.symm hwe_v) (Ne.symm hwe'_v) hwe_we' t t₀
          ht.adj_left ht.adj_right ht₀.adj_left ht₀.adj_right
        have htT : t ∈ T' := hcl t₀ ht₀T t htt₀.symm
        exact hnp _ hQ (containsPacket_of_sites hG (forall_pairs_four
          (P := fun a b => ∃ s ∈ T', PiEdge G A s a b)
          (fun a b ⟨s, hs, h⟩ => ⟨s, hs, h.symm⟩) ⟨t, htT, ht⟩ ⟨e, hE heE, pe⟩
          ⟨e', hE he'E.1, pe'⟩ hvy hvz ⟨t₀, ht₀T, ht₀⟩))
    have td : IsTwinDiamond G A u v we we' e e' f f' := by
      refine ⟨⟨huA, hvA, hweA, hwe'A⟩,
        ⟨huv, hu_we, hu_we', Ne.symm hwe_v, Ne.symm hwe'_v, hwe_we'⟩, pe, pe', ?_,
        ⟨hef, hm'⟩, ⟨t₀, ht₀⟩, huv'⟩
      rcases hff with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact Or.inl ⟨by rw [← h1]; exact pf, by rw [← h2]; exact pf'⟩
      · exact Or.inr ⟨by rw [← h1]; exact pf, by rw [← h2]; exact pf'⟩
    exact iff_not_self (hshift.symm.trans (hW.2 u v we we' e e' f f' td))
  · -- `|X| = 4`: impossible by Lemma 3.14
    obtain ⟨B, hBdef⟩ : ∃ B : Finset V, B = {e, e', f, f'} := ⟨_, rfl⟩
    have memB : ∀ s, s ∈ B ↔ s = e ∨ s = e' ∨ s = f ∨ s = f' := fun s => by
      rw [hBdef]; simp
    have hBE : B ⊆ E := by
      intro s hs
      rcases (memB s).1 hs with rfl | rfl | rfl | rfl
      · exact heE
      · exact he'E.1
      · exact hfE
      · exact hf'E.1
    have hBcard : B.card = 4 := by
      rw [hBdef, Finset.card_insert_of_notMem (by simp [Ne.symm he'e, hne_ef, Ne.symm hf'e]),
        Finset.card_insert_of_notMem (by simp [he'f, he'f']), Finset.card_pair (Ne.symm hf'f)]
    -- every element of `B` meets `{u, v}` and has exactly one anchor in `X`
    have hBuv : ∀ s ∈ B, ∃ p w, (p = u ∨ p = v) ∧ w ∈ X ∧ N G A s = {p, w} := by
      intro s hs
      rcases (memB s).1 hs with rfl | rfl | rfl | rfl
      · exact ⟨u, we, Or.inl rfl, hweX, hNe'⟩
      · exact ⟨u, we', Or.inl rfl, hwe'X, hNe''⟩
      · exact ⟨v, wf, Or.inr rfl, hwfX, hNf'⟩
      · exact ⟨v, wf', Or.inr rfl, hwf'X, hNf''⟩
    have hpX : ∀ p, (p = u ∨ p = v) → p ∉ X := by
      rintro p (rfl | rfl)
      · exact huX
      · exact hvX
    have hBnot : ∀ s ∈ B, ¬ N G A s ⊆ X := by
      intro s hs hsub
      obtain ⟨p, w, hp, -, hN⟩ := hBuv s hs
      exact hpX p hp (hsub (by rw [hN]; simp))
    have hBone : ∀ s ∈ B, (X.filter fun x => x ∈ N G A s).card = 1 := by
      intro s hs
      obtain ⟨p, w, hp, hw, hN⟩ := hBuv s hs
      rw [Finset.card_eq_one]
      refine ⟨w, ?_⟩
      ext x
      rw [Finset.mem_filter, hN, Finset.mem_singleton, Finset.mem_insert, Finset.mem_singleton]
      constructor
      · rintro ⟨hx, rfl | rfl⟩
        · exact absurd hx (hpX _ hp)
        · rfl
      · rintro rfl
        exact ⟨hw, Or.inr rfl⟩
    -- the other edges of `L` join two elements of `X`
    have hEB : ∀ s ∈ E, s ∉ B → N G A s ⊆ X := by
      intro s hs hsB d hd
      refine htoX d (hN𝒜 s hs hd) ?_ ?_
      · rintro rfl
        rcases hlabu s hs hd with h | h
        · exact hsB ((memB s).2 (Or.inl h))
        · exact hsB ((memB s).2 (Or.inr (Or.inl h)))
      · rintro rfl
        rcases hlabv s hs hd with h | h
        · exact hsB ((memB s).2 (Or.inr (Or.inr (Or.inl h))))
        · exact hsB ((memB s).2 (Or.inr (Or.inr (Or.inr h))))
    -- equality in Lemma 3.14
    have hEcard8 : E.card = 8 := by omega
    have hsd : E \ B ⊆ innerEdges G A X := by
      intro s hs
      obtain ⟨hsE, hsB⟩ := Finset.mem_sdiff.1 hs
      exact mem_innerEdges.2 ⟨hET s hsE, hEB s hsE hsB⟩
    have hinner4 : (innerEdges G A X).card = X.card := by
      have h1 := Finset.card_le_card hsd
      rw [Finset.card_sdiff_of_subset hBE, hEcard8, hBcard] at h1
      omega
    -- the number of edges of `B` at the elements of `X`
    have hsumℓ : ∑ x ∈ X, (B.filter fun s => x ∈ N G A s).card = 4 := by
      have h : ∑ s ∈ B, (X.filter fun x => x ∈ N G A s).card =
          ∑ x ∈ X, (B.filter fun s => x ∈ N G A s).card :=
        Finset.sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow (fun s x => x ∈ N G A s)
      rw [← h, Finset.sum_congr rfl hBone, Finset.sum_const, smul_eq_mul, hBcard]
    have hmateB : ∀ s ∈ B, ∀ m, AreMates G A s m → m ∈ B := by
      intro s hs m hm
      rcases (memB s).1 hs with rfl | rfl | rfl | rfl
      · rw [unique_mate hG hA.1 hm hef]; exact (memB _).2 (Or.inr (Or.inr (Or.inl rfl)))
      · rw [unique_mate hG hA.1 hm hm']; exact (memB _).2 (Or.inr (Or.inr (Or.inr rfl)))
      · rw [unique_mate hG hA.1 hm hef.symm]; exact (memB _).2 (Or.inl rfl)
      · rw [unique_mate hG hA.1 hm hm'.symm]; exact (memB _).2 (Or.inr (Or.inl rfl))
    -- no element of `X` has exactly one edge leaving `X` (Lemma 3.14)
    have hℓ1 : ∀ x ∈ X, (B.filter fun s => x ∈ N G A s).card ≠ 1 := by
      intro x hx h1
      obtain ⟨s, hs⟩ := Finset.card_eq_one.1 h1
      have hs' : s ∈ B.filter fun s => x ∈ N G A s := by rw [hs]; simp
      obtain ⟨hsB, hxs⟩ := Finset.mem_filter.1 hs'
      have hadj : G.Adj x s := (loc_mem_N_iff.1 hxs).1.symm
      have hone : ∀ s', G.Adj x s' → ¬ N G A s' ⊆ X → s' = s := by
        intro s' hs'adj hs'X
        have hs'E := hXfull x hx s' hs'adj
        have hs'B : s' ∈ B := by
          by_contra h
          exact hs'X (hEB s' hs'E h)
        have : s' ∈ B.filter fun s => x ∈ N G A s :=
          Finset.mem_filter.2 ⟨hs'B, loc_mem_N_iff.2 ⟨hs'adj.symm, hXA x hx⟩⟩
        rw [hs] at this
        exact Finset.mem_singleton.1 this
      obtain ⟨m, hm, -⟩ := existsUnique_mate hG hA.1 (hET s (hBE hsB))
      exact hBnot m (hmateB s hsB m hm)
        (innerEdges_mate hG hA hXrig hXnp hinner4 hx hadj (hBnot s hsB) hone hm)
    -- a vertex `x₃` with at least two edges of `B`, two vertices `x₁, x₂` with none
    obtain ⟨x₃, hx₃, hx₃0⟩ := Finset.exists_ne_zero_of_sum_ne_zero (s := X)
      (f := fun x => (B.filter fun s => x ∈ N G A s).card) (by rw [hsumℓ]; norm_num)
    have hx₃2 : 2 ≤ (B.filter fun s => x₃ ∈ N G A s).card := by
      have := hℓ1 x₃ hx₃; omega
    have hpos : 2 * (X.filter fun x => ¬ (B.filter fun s => x ∈ N G A s).card = 0).card ≤ 4 := by
      calc 2 * (X.filter fun x => ¬ (B.filter fun s => x ∈ N G A s).card = 0).card
          = ∑ x ∈ X.filter fun x => ¬ (B.filter fun s => x ∈ N G A s).card = 0, 2 := by
            rw [Finset.sum_const, smul_eq_mul, mul_comm]
        _ ≤ ∑ x ∈ X.filter fun x => ¬ (B.filter fun s => x ∈ N G A s).card = 0,
            (B.filter fun s => x ∈ N G A s).card := by
            refine Finset.sum_le_sum fun x hx => ?_
            obtain ⟨hxX, hx0⟩ := Finset.mem_filter.1 hx
            have := hℓ1 x hxX
            omega
        _ ≤ ∑ x ∈ X, (B.filter fun s => x ∈ N G A s).card :=
            Finset.sum_le_sum_of_subset (Finset.filter_subset _ _)
        _ = 4 := hsumℓ
    have hzero : 1 < (X.filter fun x => (B.filter fun s => x ∈ N G A s).card = 0).card := by
      have := Finset.card_filter_add_card_filter_not (s := X)
        (fun x => (B.filter fun s => x ∈ N G A s).card = 0)
      omega
    obtain ⟨x₁, hx₁, x₂, hx₂, hx₁₂⟩ := Finset.one_lt_card.1 hzero
    obtain ⟨hx₁X, hx₁0⟩ := Finset.mem_filter.1 hx₁
    obtain ⟨hx₂X, hx₂0⟩ := Finset.mem_filter.1 hx₂
    have hx₁₃ : x₃ ≠ x₁ := fun h => hx₃0 (h ▸ hx₁0)
    have hx₂₃ : x₃ ≠ x₂ := fun h => hx₃0 (h ▸ hx₂0)
    -- the neighbours of `x₁, x₂` are edges inside `X`
    have hnbr0 : ∀ x ∈ X, (B.filter fun s => x ∈ N G A s).card = 0 →
        ∀ t, G.Adj x t → t ∉ B ∧ IsTerminal G A t ∧ N G A t ⊆ X := by
      intro x hx h0 t ht
      have htE := hXfull x hx t ht
      have htB : t ∉ B := by
        intro htB
        have : t ∈ B.filter fun s => x ∈ N G A s :=
          Finset.mem_filter.2 ⟨htB, loc_mem_N_iff.2 ⟨ht.symm, hXA x hx⟩⟩
        rw [Finset.card_eq_zero.1 h0] at this
        exact Finset.notMem_empty t this
      exact ⟨htB, hET t htE, hEB t htE htB⟩
    have hpart : ∀ x ∈ X, (B.filter fun s => x ∈ N G A s).card = 0 → ∀ q ∈ X, q ≠ x →
        ∃ t, G.Adj x t ∧ PiEdge G A t x q := by
      intro x hx h0
      exact (partners hG (hXA x hx) (S := X) fun t ht =>
        ⟨(hnbr0 x hx h0 t ht).2.1, (hnbr0 x hx h0 t ht).2.2⟩).2
        (by rw [Finset.card_erase_of_mem hx, hX4])
    obtain ⟨t₁, ht₁adj, ht₁⟩ := hpart x₁ hx₁X hx₁0 x₃ hx₃ hx₁₃
    obtain ⟨t₂, ht₂adj, ht₂⟩ := hpart x₂ hx₂X hx₂0 x₃ hx₃ hx₂₃
    have ht₁B := (hnbr0 x₁ hx₁X hx₁0 t₁ ht₁adj).1
    have ht₂B := (hnbr0 x₂ hx₂X hx₂0 t₂ ht₂adj).1
    obtain ⟨s₁, hs₁, s₂, hs₂, hs₁₂⟩ := Finset.one_lt_card.1 (by omega :
      1 < (B.filter fun s => x₃ ∈ N G A s).card)
    obtain ⟨hs₁B, hx₃s₁⟩ := Finset.mem_filter.1 hs₁
    obtain ⟨hs₂B, hx₃s₂⟩ := Finset.mem_filter.1 hs₂
    have ht₁₂ : t₁ ≠ t₂ := PiEdge.ne_of_mem ht₁ ht₂.mem_left (Ne.symm hx₁₂) (Ne.symm hx₂₃)
    rcases eq_of_adj_of_three hG ht₁.adj_right ht₂.adj_right (loc_mem_N_iff.1 hx₃s₁).1.symm ht₁₂
        (fun h => ht₁B (h ▸ hs₁B)) (fun h => ht₂B (h ▸ hs₁B)) (loc_mem_N_iff.1 hx₃s₂).1.symm with
      h | h | h
    · exact ht₁B (h ▸ hs₂B)
    · exact ht₂B (h ▸ hs₂B)
    · exact hs₁₂ h.symm

end FaithfulUnitDistance
