module

public import FaithfulUnitDistance.Examples.KPrime

@[expose] public section

/-!
# An isolate packet (Proposition 10.3 of the paper)

**Proposition 10.3.** There is a connected cubic graph of girth five with `340` vertices that
has a minimum set with an isolate packet.

The graph `G` of the paper is built from the subdivided `K₄` (vertices `c₁, …, c₄` of degree three
and `t₁, …, t₆` of degree two), a vertex `r_i` adjacent to `t_i`, two vertices `w_i, w_i'`
adjacent to `r_i`, and two copies of `K'` joined by their vertices `k` to each of `w_i, w_i'`.
We encode it with `attach` (see `Examples.Attach`):

* `WG = attach ⊥ (fun _ : Fin 2 => ()) KP 12` on `Unit ⊕ (Fin 2 × Fin 13)`: the vertex `w` and its
  two copies of `K'` (`27` vertices);
* `BG = attach ⊥ (fun _ : Fin 2 => ()) WG (inl ())` on `Unit ⊕ (Fin 2 × WV)`: the vertex `r_i`,
  the vertices `w_i, w_i'` and their four copies of `K'` (`55` vertices);
* `PG = attach CoreG tv BG (inl ())` on `Fin 10 ⊕ (Fin 6 × BV)`, where `CoreG` is the subdivided
  `K₄` on `Fin 10` (`c_l = l` for `l < 4`, `t_i = tv i = i + 4`).

The minimum set `A` is `AP`: the vertices `c_l`, the vertices `r_i`, and the copies of
`B₀ = {0, 4, 5, 10}`; its packet is `{c₁, c₂, c₃, c₄}`.

The lower bound `|A'| ≥ 106` for every anchor set `A'` follows the local counting of the paper:
`W_bound` (a vertex `w` with its two copies of `K'`: at least `8` anchors, and `9` unless `w`
has two sites as neighbours there), `B_bound` (a block of `55` vertices: at least `17`, and `18`
if `r_i` is not an anchor) and `PG_card_le` (the count with `j`, `S` and `τ`).

Deviations from the paper: none in the argument. The statement records in addition that the
graph has a cycle of length five, so that its girth is exactly five.
-/

namespace FaithfulUnitDistance.Examples

open SimpleGraph Finset

/-! ## Doubling a rooted graph -/

section Double

variable {X : Type*} [Fintype X] [DecidableEq X] {H : SimpleGraph X} [DecidableRel H.Adj]
  {x₀ : X}

/-- A new vertex joined to the root of two copies of `H` is the root of a graph in which all
other vertices keep degree three. -/
theorem double_degree (hH : ∀ x, H.degree x = if x = x₀ then 2 else 3) :
    ∀ v, (attach (⊥ : SimpleGraph Unit) (fun _ : Fin 2 => ()) H x₀).degree v =
      if v = Sum.inl () then 2 else 3 := by
  rintro (⟨⟩ | ⟨i, x⟩)
  · rw [attach_degree_inl, bot_degree]
    simp
  · rw [attach_degree_inr, hH]
    split_ifs <;> simp_all

end Double

theorem noTriangle_bot {V : Type*} : NoTriangle (⊥ : SimpleGraph V) := fun _ _ _ h => h.elim

theorem noQuadrilateral_bot {V : Type*} : NoQuadrilateral (⊥ : SimpleGraph V) :=
  fun _ _ _ _ h => h.elim

theorem isAnchorSet_bot {V : Type*} [Fintype V] [DecidableEq V] (A : Finset V) :
    IsAnchorSet (⊥ : SimpleGraph V) A :=
  ⟨fun _ _ _ _ h => h.elim, isAcyclic_bot.anti fun _ _ h => h.1,
    fun v => by rw [forest_degree_eq_zero (⊥ : SimpleGraph V) fun w h => h.elim]; omega⟩

theorem isAnchorSet_restr_block {Y I X : Type*} [Fintype Y] [Fintype I] [Fintype X]
    [DecidableEq Y] [DecidableEq I] [DecidableEq X] {C : SimpleGraph Y} [DecidableRel C.Adj]
    {ι : I → Y} {H : SimpleGraph X} [DecidableRel H.Adj] {x₀ : X} {A : Finset (Y ⊕ (I × X))}
    (hA : IsAnchorSet (attach C ι H x₀) A) (i : I) :
    IsAnchorSet H (restr A fun x => Sum.inr (i, x)) :=
  isAnchorSet_restr hA _ (fun x x' h => by simpa using h) (fun x x' => by simp)

/-! ## The graphs -/

/-- The vertices of `W`: the vertex `w` and two copies of `K'`. -/
abbrev WV := Unit ⊕ (Fin 2 × Fin 13)

/- Named instances keep the instance terms small (the default `synthInstance.maxSize` is
exceeded by the nested sums otherwise). -/
instance instDecidableEqWV : DecidableEq WV :=
  inferInstanceAs (DecidableEq (Unit ⊕ (Fin 2 × Fin 13)))

/-- `W`: the vertex `w` joined to the vertices `k` of two copies of `K'`. -/
abbrev WG : SimpleGraph WV := attach ⊥ (fun _ : Fin 2 => ()) KP 12

instance instDecidableRelWG : DecidableRel WG.Adj :=
  inferInstanceAs (DecidableRel (attach ⊥ (fun _ : Fin 2 => ()) KP 12).Adj)

/-- The vertices of a block: `r`, and two copies of `W`. -/
abbrev BV := Unit ⊕ (Fin 2 × WV)

instance instDecidableEqBV : DecidableEq BV := inferInstanceAs (DecidableEq (Unit ⊕ (Fin 2 × WV)))

/-- A block: the vertex `r` joined to the vertices `w` of two copies of `W`. -/
abbrev BG : SimpleGraph BV := attach ⊥ (fun _ : Fin 2 => ()) WG (Sum.inl ())

instance instDecidableRelBG : DecidableRel BG.Adj :=
  inferInstanceAs (DecidableRel (attach ⊥ (fun _ : Fin 2 => ()) WG (Sum.inl ())).Adj)

/-- Adjacency lists of the subdivided `K₄`: `c_l = l` for `l < 4`, and `t_i = i + 4` subdivides
the edge `{0,1}, {0,2}, {0,3}, {1,2}, {1,3}, {2,3}` for `i = 0, …, 5`. -/
def coreNbrs : Fin 10 → List (Fin 10)
  | 0 => [4, 5, 6]
  | 1 => [4, 7, 8]
  | 2 => [5, 7, 9]
  | 3 => [6, 8, 9]
  | 4 => [0, 1]
  | 5 => [0, 2]
  | 6 => [0, 3]
  | 7 => [1, 2]
  | 8 => [1, 3]
  | 9 => [2, 3]

/-- The subdivided `K₄`. -/
def CoreG : SimpleGraph (Fin 10) where
  Adj a b := b ∈ coreNbrs a
  symm := ⟨by decide⟩
  loopless := ⟨by decide⟩

instance : DecidableRel CoreG.Adj := fun a b => inferInstanceAs (Decidable (b ∈ coreNbrs a))

/-- The vertex `t_i` of the subdivided `K₄`. -/
def tv (i : Fin 6) : Fin 10 := ⟨i.val + 4, by omega⟩

/-- The vertices of `G`. -/
abbrev PV := Fin 10 ⊕ (Fin 6 × BV)

instance instDecidableEqPV : DecidableEq PV := inferInstanceAs (DecidableEq (Fin 10 ⊕ (Fin 6 × BV)))

/-- The graph `G` of Proposition 10.3. -/
abbrev PG : SimpleGraph PV := attach CoreG tv BG (Sum.inl ())

instance instDecidableRelPG : DecidableRel PG.Adj :=
  inferInstanceAs (DecidableRel (attach CoreG tv BG (Sum.inl ())).Adj)

theorem card_PV : Fintype.card PV = 340 := by
  simp only [PV, BV, WV, Fintype.card_sum, Fintype.card_prod, Fintype.card_fin,
    Fintype.card_unit]

/-! ## `G` is connected, cubic, of girth five -/

theorem CoreG_degree : ∀ y, CoreG.degree y = if y.val < 4 then 3 else 2 := by decide

theorem card_filter_tv : ∀ y : Fin 10,
    (univ.filter (tv · = y)).card = if y.val < 4 then 0 else 1 := by decide

theorem WG_degree : ∀ v, WG.degree v = if v = Sum.inl () then 2 else 3 :=
  double_degree KP_degree

theorem BG_degree : ∀ v, BG.degree v = if v = Sum.inl () then 2 else 3 :=
  double_degree WG_degree

theorem PG_degree : ∀ v, PG.degree v = 3 := by
  rintro (y | ⟨i, b⟩)
  · rw [attach_degree_inl, CoreG_degree, card_filter_tv]
    split_ifs <;> rfl
  · rw [attach_degree_inr, BG_degree]
    split_ifs <;> simp_all

theorem CoreG_noTriangle : NoTriangle CoreG := by unfold NoTriangle; decide

theorem CoreG_noQuadrilateral : NoQuadrilateral CoreG := by unfold NoQuadrilateral; decide

theorem PG_noShortCycles : NoShortCycles PG := by
  have hW3 : NoTriangle WG := noTriangle_attach _ _ _ _ noTriangle_bot KP_noTriangle
  have hW4 : NoQuadrilateral WG := noQuadrilateral_attach _ _ _ _ noQuadrilateral_bot
    KP_noQuadrilateral
  have hB3 : NoTriangle BG := noTriangle_attach _ _ _ _ noTriangle_bot hW3
  have hB4 : NoQuadrilateral BG := noQuadrilateral_attach _ _ _ _ noQuadrilateral_bot hW4
  exact noShortCycles_of (noTriangle_attach _ _ _ _ CoreG_noTriangle hB3)
    (noQuadrilateral_attach _ _ _ _ CoreG_noQuadrilateral hB4)

theorem CoreG_connected : CoreG.Connected := by
  have : Nonempty (Fin 10) := ⟨0⟩
  have a : ∀ {u v : Fin 10}, v ∈ coreNbrs u → CoreG.Reachable u v := fun h => Adj.reachable h
  have h : ∀ x, CoreG.Reachable 0 x := by
    intro x
    fin_cases x
    · rfl
    · exact (a (v := 4) (by decide)).trans (a (by decide))
    · exact (a (v := 5) (by decide)).trans (a (by decide))
    · exact (a (v := 6) (by decide)).trans (a (by decide))
    · exact a (by decide)
    · exact a (by decide)
    · exact a (by decide)
    · exact (a (v := 4) (by decide)).trans ((a (v := 1) (by decide)).trans (a (by decide)))
    · exact (a (v := 4) (by decide)).trans ((a (v := 1) (by decide)).trans (a (by decide)))
    · exact (a (v := 5) (by decide)).trans ((a (v := 2) (by decide)).trans (a (by decide)))
  exact Connected.mk fun u v => (h u).symm.trans (h v)

theorem PG_connected : PG.Connected :=
  connected_attach _ _ _ _ CoreG_connected <|
    connected_attach _ _ _ _ connected_bot_unit <|
      connected_attach _ _ _ _ connected_bot_unit KP_connected

theorem PG_isCubicGirthFive : IsCubicGirthFive PG :=
  ⟨PG_connected, PG_degree, PG_noShortCycles⟩

/-- The embedding of `K'` as the first copy of `K'` in the first block. -/
def kpToPG : KP →g PG :=
  (blockHom CoreG tv BG (Sum.inl ()) 0).comp <|
    (blockHom ⊥ (fun _ : Fin 2 => ()) WG (Sum.inl ()) 0).comp
      (blockHom ⊥ (fun _ : Fin 2 => ()) KP 12 0)

theorem kpToPG_injective : Function.Injective kpToPG := by
  intro x x' h
  have h' : (Sum.inr (0, Sum.inr (0, Sum.inr (0, x))) : PV) =
      Sum.inr (0, Sum.inr (0, Sum.inr (0, x'))) := h
  simpa using h'

/-- A cycle of length five in `G`. -/
theorem PG_fiveCycle : ∃ (v : PV) (c : PG.Walk v v), c.IsCycle ∧ c.length = 5 :=
  ⟨_, KP_fiveCycle.map kpToPG,
    (Walk.isCycle_map_iff_of_injective kpToPG_injective).mpr KP_fiveCycle_isCycle,
    by rw [Walk.length_map, KP_fiveCycle_length]⟩

/-! ## The minimum set -/

/-- The anchors in `W`: the copies of `B₀`. -/
def AW : Finset WV := liftSet (I := Fin 2) ∅ B₀

/-- The anchors in a block: `r` and the anchors of the two copies of `W`. -/
def AB : Finset BV := liftSet (I := Fin 2) {()} AW

/-- The anchors `c_l` of the subdivided `K₄`. -/
def AC : Finset (Fin 10) := {0, 1, 2, 3}

/-- The minimum set `A` of Proposition 10.3. -/
def AP : Finset PV := liftSet (I := Fin 6) AC AB

theorem card_AP : AP.card = 106 := by
  rw [AP, card_liftSet, AB, card_liftSet, AW, card_liftSet, card_B₀]
  decide

theorem AW_isAnchorSet : IsAnchorSet WG AW :=
  isAnchorSet_liftSet _ _ _ _ (isAnchorSet_bot _) KP_B₀_isAnchorSet
    (fun _ h => by simp at h)
    (fun _ y _ => by
      rw [forest_degree_eq_zero (⊥ : SimpleGraph Unit) fun w h => h.elim]
      simp)
    (fun _ _ _ => by simp [KP_B₀_forest_degree_twelve])

theorem inl_not_mem_AW : (Sum.inl () : WV) ∉ AW := by simp [AW]

theorem AB_isAnchorSet : IsAnchorSet BG AB :=
  isAnchorSet_liftSet _ _ _ _ (isAnchorSet_bot _) AW_isAnchorSet
    (fun _ _ => inl_not_mem_AW)
    (fun _ y hy => by simp at hy)
    (fun _ _ h => by simp at h)

theorem CoreG_AC_isAnchorSet : IsAnchorSet CoreG AC := by
  refine ⟨by decide, isAcyclic_bot.anti ?_, by decide⟩
  intro u v h
  revert u v
  decide

theorem inl_mem_AB : (Sum.inl () : BV) ∈ AB := by simp [AB]

theorem AP_isAnchorSet : IsAnchorSet PG AP :=
  isAnchorSet_liftSet _ _ _ _ CoreG_AC_isAnchorSet AB_isAnchorSet
    (fun i h => absurd h (by revert i; decide))
    (fun h => absurd inl_mem_AB h)
    (fun h => absurd inl_mem_AB h)

/-! ### The lower bound -/

theorem card_restr_unit {V : Type*} [Fintype V] [DecidableEq V] (A : Finset V) (f : Unit → V) :
    (restr A f).card = if f () ∈ A then 1 else 0 := by
  rw [card_restr, Fintype.sum_unique]

/-- A vertex `w` with its two copies of `K'` contains at least eight anchors, and nine if `w` or
one of its neighbours `k` is an anchor. -/
theorem W_bound {A : Finset WV} (hA : IsAnchorSet WG A) :
    8 ≤ A.card ∧
      (Sum.inl () ∈ A ∨ Sum.inr (0, 12) ∈ A ∨ Sum.inr (1, 12) ∈ A → 9 ≤ A.card) := by
  have hsplit := card_split A
  rw [Fin.sum_univ_two, card_restr_unit] at hsplit
  have h0 := KP.card_le_of_isAnchorSet (isAnchorSet_restr_block hA 0)
  have h1 := KP.card_le_of_isAnchorSet (isAnchorSet_restr_block hA 1)
  simp only [mem_restr] at h0 h1
  refine ⟨by split_ifs at hsplit <;> omega, fun h => ?_⟩
  rcases h with h | h | h
  · simp only [h, ite_true] at hsplit; omega
  · have := h0.2 h; split_ifs at hsplit <;> omega
  · have := h1.2 h; split_ifs at hsplit <;> omega

/-- A block of `55` vertices contains at least `17` anchors, and `18` if `r` is not an anchor. -/
theorem B_bound {A : Finset BV} (hA : IsAnchorSet BG A) :
    17 + (if Sum.inl () ∈ A then 0 else 1) ≤ A.card := by
  have hsplit := card_split A
  rw [Fin.sum_univ_two, card_restr_unit] at hsplit
  have hW : ∀ s : Fin 2, 8 ≤ (restr A fun x => Sum.inr (s, x)).card ∧
      (Sum.inl () ∉ A → 9 ≤ (restr A fun x => Sum.inr (s, x)).card) := by
    intro s
    have h := W_bound (isAnchorSet_restr_block hA s)
    refine ⟨h.1, fun hr => h.2 ?_⟩
    simp only [mem_restr]
    by_contra hn
    simp only [not_or] at hn
    obtain ⟨hw, hk₀, hk₁⟩ := hn
    have h3 := three_le_forest_degree BG (v := Sum.inr (s, Sum.inl ())) (a := Sum.inl ())
      (b := Sum.inr (s, Sum.inr (0, 12))) (c := Sum.inr (s, Sum.inr (1, 12))) hw
      (by simp) (by simp) (by simp) hr hk₀ hk₁ (by simp) (by simp) (by simp)
    have := hA.2.2 (Sum.inr (s, Sum.inl ()))
    omega
  have h0 := hW 0
  have h1 := hW 1
  split_ifs at hsplit ⊢ with hr
  · omega
  · have := h0.2 hr; have := h1.2 hr; omega

/-- The vertex `c_l` of the subdivided `K₄`. -/
def cv (l : Fin 4) : Fin 10 := Fin.castLE (by norm_num) l

/-- The two vertices `c_l` adjacent to `t_i`. -/
def ends : Fin 6 → Finset (Fin 4)
  | 0 => {0, 1}
  | 1 => {0, 2}
  | 2 => {0, 3}
  | 3 => {1, 2}
  | 4 => {1, 3}
  | 5 => {2, 3}

theorem card_ends : ∀ i, (ends i).card = 2 := by decide

/-- Every `c_l` has three neighbours `t_i`, all with `l ∈ ends i`. -/
theorem three_tv : ∀ l : Fin 4, ∃ i₁ i₂ i₃ : Fin 6, i₁ ≠ i₂ ∧ i₁ ≠ i₃ ∧ i₂ ≠ i₃ ∧
    CoreG.Adj (cv l) (tv i₁) ∧ CoreG.Adj (cv l) (tv i₂) ∧ CoreG.Adj (cv l) (tv i₃) ∧
    l ∈ ends i₁ ∧ l ∈ ends i₂ ∧ l ∈ ends i₃ := by decide

theorem tv_injective : Function.Injective tv := by decide

theorem cv_injective : Function.Injective cv := by decide

theorem cv_ne_tv : ∀ l i, cv l ≠ tv i := by decide

/-- Sum of block bounds. -/
theorem sum_bound {n : ℕ} (c : ℕ) (f : Fin n → ℕ) (P : Fin n → Prop) [DecidablePred P]
    (h : ∀ i, c + (if P i then 0 else 1) ≤ f i) :
    c * n + (univ.filter fun i => ¬ P i).card ≤ ∑ i, f i := by
  calc c * n + (univ.filter fun i => ¬ P i).card = ∑ i, (c + if P i then 0 else 1) := by
        rw [sum_add_distrib, card_filter]
        simp only [sum_const, card_univ, Fintype.card_fin, smul_eq_mul]
        rw [mul_comm]
        congr 1
        exact sum_congr rfl fun i _ => by by_cases hp : P i <;> simp [hp]
    _ ≤ ∑ i, f i := sum_le_sum fun i _ => h i

/-- **The count in the subdivided `K₄`.** Let the subdivided `K₄` sit in `G` via `e`, and let
`r i` be a neighbour of `t_i`. With `S` the set of sites `c_l`, `τ` the number of anchors `t_i`
and `j` the number of sites `r_i`, we have `τ ≤ j` and `|S| ≤ 2τ`; hence the anchors in the
subdivided `K₄` together with the sites `r_i` number at least four. -/
theorem core_count {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {A : Finset V} (hA : IsAnchorSet G A) (e : Fin 10 → V)
    (he : Function.Injective e) (hadj : ∀ a b, CoreG.Adj a b → G.Adj (e a) (e b))
    (r : Fin 6 → V) (hr : ∀ i, G.Adj (e (tv i)) (r i)) :
    4 ≤ (restr A e).card + (univ.filter fun i => r i ∉ A).card := by
  set Cr := restr A e
  set R := univ.filter fun i : Fin 6 => r i ∉ A
  set T := univ.filter fun i : Fin 6 => tv i ∈ Cr
  set S := univ.filter fun l : Fin 4 => cv l ∉ Cr
  -- `τ ≤ j`: an anchor `t_i` forces `r_i` to be a site
  have hTR : T ⊆ R := by
    intro i hi
    simp only [T, R, mem_filter, mem_univ, true_and, Cr, mem_restr] at hi ⊢
    intro hri
    exact hA.1 _ hi _ hri (hr i)
  -- `|S| ≤ 2τ`: a site `c_l` has a neighbour `t_i` in `A`
  have hST : S ⊆ T.biUnion ends := by
    intro l hl
    simp only [S, mem_filter, mem_univ, true_and, Cr, mem_restr] at hl
    obtain ⟨i₁, i₂, i₃, h12, h13, h23, a₁, a₂, a₃, e₁, e₂, e₃⟩ := three_tv l
    rw [mem_biUnion]
    by_contra hn
    simp only [not_exists, not_and] at hn
    have hT : ∀ i, l ∈ ends i → e (tv i) ∉ A := fun i hi hiA =>
      hn i (by simp [T, Cr, hiA]) hi
    have h3 := three_le_forest_degree G (v := e (cv l)) (a := e (tv i₁))
      (b := e (tv i₂)) (c := e (tv i₃)) hl (hadj _ _ a₁) (hadj _ _ a₂) (hadj _ _ a₃)
      (hT _ e₁) (hT _ e₂) (hT _ e₃) (he.ne (tv_injective.ne h12))
      (he.ne (tv_injective.ne h13)) (he.ne (tv_injective.ne h23))
    have := hA.2.2 (e (cv l))
    omega
  have hS2 : S.card ≤ 2 * T.card := by
    calc S.card ≤ (T.biUnion ends).card := card_le_card hST
      _ ≤ ∑ i ∈ T, (ends i).card := card_biUnion_le
      _ = 2 * T.card := by
        rw [sum_congr rfl fun i _ => card_ends i, sum_const, smul_eq_mul, mul_comm]
  have hS4 : S.card ≤ 4 := by simpa using card_le_univ S
  -- the anchors of the subdivided `K₄`
  have hCr : (4 - S.card) + T.card ≤ Cr.card := by
    have h4 := card_filter_add_card_filter_not (s := (univ : Finset (Fin 4)))
      (fun l => cv l ∈ Cr)
    rw [card_univ, Fintype.card_fin] at h4
    have hdisj : Disjoint ((univ.filter fun l => cv l ∈ Cr).map ⟨cv, cv_injective⟩)
        (T.map ⟨tv, tv_injective⟩) := by
      rw [Finset.disjoint_left]
      intro x hx hx'
      simp only [mem_map, Function.Embedding.coeFn_mk] at hx hx'
      obtain ⟨l, -, rfl⟩ := hx
      obtain ⟨i, -, hi⟩ := hx'
      exact cv_ne_tv l i hi.symm
    have hsub : ((univ.filter fun l => cv l ∈ Cr).map ⟨cv, cv_injective⟩).disjUnion
        (T.map ⟨tv, tv_injective⟩) hdisj ⊆ Cr := by
      intro x hx
      simp only [mem_disjUnion, mem_map, mem_filter, mem_univ, true_and,
        Function.Embedding.coeFn_mk, T] at hx
      rcases hx with ⟨l, hl, rfl⟩ | ⟨i, hi, rfl⟩
      · exact hl
      · exact hi
    have := card_le_card hsub
    rw [card_disjUnion, card_map, card_map] at this
    have hSc : S.card = (univ.filter fun l : Fin 4 => ¬ cv l ∈ Cr).card := rfl
    omega
  have hTR' := card_le_card hTR
  omega

/-- **The count.** Every anchor set of `G` has at least `106` elements. -/
theorem PG_card_le {A : Finset PV} (hA : IsAnchorSet PG A) : 106 ≤ A.card := by
  have hsplit := card_split A
  have hB : ∀ i, 17 + (if Sum.inr (i, Sum.inl ()) ∈ A then 0 else 1) ≤
      (restr A fun x => Sum.inr (i, x)).card := by
    intro i
    have := B_bound (isAnchorSet_restr_block hA i)
    simpa only [mem_restr] using this
  have hsum := sum_bound 17 _ _ hB
  have hc := core_count hA Sum.inl Sum.inl_injective (fun _ _ h => h)
    (fun i => Sum.inr (i, Sum.inl ())) (fun i => by simp [tv])
  beta_reduce at hsum hc
  omega

theorem AP_isMinimumSet : IsMinimumSet PG AP :=
  ⟨AP_isAnchorSet, fun _ hB => card_AP ▸ PG_card_le hB⟩

/-! ## The isolate packet -/

/-- The packet `{c₁, c₂, c₃, c₄}`. -/
def QP : Finset PV := {Sum.inl 0, Sum.inl 1, Sum.inl 2, Sum.inl 3}

theorem mem_QP {a : PV} : a ∈ QP ↔ ∃ l : Fin 4, a = Sum.inl (cv l) := by
  simp only [QP, mem_insert, mem_singleton]
  constructor
  · rintro (rfl | rfl | rfl | rfl)
    exacts [⟨0, rfl⟩, ⟨1, rfl⟩, ⟨2, rfl⟩, ⟨3, rfl⟩]
  · rintro ⟨l, rfl⟩
    revert l
    decide

/-- A common neighbour of two vertices `c_l` lies in the subdivided `K₄`. -/
theorem PG_adj_cv {l : Fin 4} {t : PV} (h : PG.Adj (Sum.inl (cv l)) t) :
    ∃ y, t = Sum.inl y ∧ CoreG.Adj (cv l) y := by
  rcases t with y | ⟨i, b⟩
  · exact ⟨y, rfl, h⟩
  · exact absurd ((attach_adj_inl_inr _ _ _ _).mp h).1 (cv_ne_tv l i).symm

theorem core_site : ∀ l m : Fin 4, l ≠ m → ∃ y, CoreG.Adj (cv l) y ∧ CoreG.Adj (cv m) y := by
  decide

theorem core_distinct : ∀ l m n o : Fin 4, ∀ y : Fin 10, l ≠ m → n ≠ o → CoreG.Adj (cv l) y →
    CoreG.Adj (cv m) y → CoreG.Adj (cv n) y → CoreG.Adj (cv o) y →
    (l = n ∧ m = o) ∨ (l = o ∧ m = n) := by
  decide

theorem core_isolate : ∀ l m : Fin 4, ∀ y : Fin 10, l ≠ m → CoreG.Adj (cv l) y →
    CoreG.Adj (cv m) y → y ∉ AC ∧ (∀ z, CoreG.Adj y z → z ∈ AC) ∧ ∃ i, tv i = y := by
  decide

theorem QP_isIsolatePacket : IsIsolatePacket PG AP QP := by
  refine ⟨⟨?_, by decide, ?_, ?_⟩, ?_⟩
  · intro a ha
    obtain ⟨l, rfl⟩ := mem_QP.mp ha
    simp only [AP, inl_mem_liftSet]
    revert l
    decide
  · intro a ha b hb hab
    obtain ⟨l, rfl⟩ := mem_QP.mp ha
    obtain ⟨m, rfl⟩ := mem_QP.mp hb
    obtain ⟨y, h1, h2⟩ := core_site l m (fun h => hab (by rw [h]))
    exact ⟨Sum.inl y, h1, h2⟩
  · intro a ha b hb c hc d hd t hab hcd hat hbt hct hdt
    obtain ⟨l, rfl⟩ := mem_QP.mp ha
    obtain ⟨m, rfl⟩ := mem_QP.mp hb
    obtain ⟨n, rfl⟩ := mem_QP.mp hc
    obtain ⟨o, rfl⟩ := mem_QP.mp hd
    obtain ⟨y, rfl, hy⟩ := PG_adj_cv hat
    rcases core_distinct l m n o y (fun h => hab (by rw [h])) (fun h => hcd (by rw [h])) hy hbt
      hct hdt with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · rfl
    · exact pair_comm _ _
  · intro a ha b hb hab t hat hbt
    obtain ⟨l, rfl⟩ := mem_QP.mp ha
    obtain ⟨m, rfl⟩ := mem_QP.mp hb
    obtain ⟨y, rfl, hy⟩ := PG_adj_cv hat
    obtain ⟨hyA, hz, i, rfl⟩ := core_isolate l m y (fun h => hab (by rw [h])) hy hbt
    refine ⟨by simpa [AP] using hyA, forest_degree_eq_zero _ ?_⟩
    rintro (z | ⟨j, b⟩) h
    · simpa [AP] using hz z h
    · obtain ⟨-, rfl⟩ := h
      simp [AP, AB]

/-! ## Proposition 10.3 -/

/-- **Proposition 10.3.** There is a connected cubic graph of girth five with `340` vertices that
has a minimum set with an isolate packet. -/
theorem packet_example :
    ∃ (V : Type) (_ : Fintype V) (_ : DecidableEq V) (G : SimpleGraph V)
      (_ : DecidableRel G.Adj),
      Fintype.card V = 340 ∧ IsCubicGirthFive G ∧
        (∃ (v : V) (c : G.Walk v v), c.IsCycle ∧ c.length = 5) ∧
        ∃ A Q : Finset V, IsMinimumSet G A ∧ IsIsolatePacket G A Q :=
  ⟨PV, inferInstance, inferInstance, PG, inferInstance, card_PV, PG_isCubicGirthFive,
    PG_fiveCycle, AP, QP, AP_isMinimumSet, QP_isIsolatePacket⟩

end FaithfulUnitDistance.Examples
