module

public import FaithfulUnitDistance.Examples.PacketExample

@[expose] public section

/-!
# An isolate packet with a marker (the example after Proposition 10.3)

Let `D` be the graph consisting of a vertex `d`, its two neighbours, and four copies of `K'`, two
of them joined by their vertices `k` to each neighbour of `d`; this is the block `BG` with
`d = inl ()`. In the graph `G` of Proposition 10.3, replace `w₁, w₁'` and their four copies of
`K'` by a path `(w, x, y, w')` with `w, w'` adjacent to `r₁`, and join each vertex of the path to
the vertex `d` of a new copy of `D`. The result is a connected cubic graph of girth five with
`510` vertices. The set `A` consisting of `c₁, …, c₄`, of `r₁, …, r₆`, of the four new vertices `d`
and of the copies of `B₀` is a minimum set with `158` elements, `c₁, …, c₄` form an isolate packet,
and `r₁` is a marker with the loop path `(w, x, y, w')`.

Encoding: `LoopG` is the cycle `(r₁, w, x, y, w')` on `Fin 5` (`r₁ = 0`); the marker block is
`MG = attach LoopG Fin.succ BG (inl ())` (`225` vertices); `CG' = attach CoreG (fun _ => t₁) MG
(inl 0)` is the subdivided `K₄` with the marker block at `t₁`; and
`QG = attach CG' tv' BG (inl ())` attaches the five ordinary blocks at `t₂, …, t₆`.

The lower bound follows the paper: a copy of `D` contains at least `17` anchors, and `18` if
`d` is a site (`B_bound`); the cycle formed by `r₁` and the path contains an anchor, and for a
vertex of the path in the anchor set the adjacent `d` is a site, so the marker block contains at
least `69` anchors, and `70` if `r₁` is a site (`M_bound`); the count in the subdivided `K₄` ends
as before (`core_count`).

The paper's notion of a marker (a third anchor whose two neighbours other than the isolate are
the two terminals of one path component) is stated here directly: `r₁` is an anchor adjacent to
an isolate `t₁` and to two mates `w, w'` (`QG_marker`).
-/

namespace FaithfulUnitDistance.Examples

open SimpleGraph Finset

/-! ## The graph -/

/-- Adjacency lists of the cycle `(r₁, w, x, y, w')` on `Fin 5`, `r₁ = 0`. -/
def loopNbrs : Fin 5 → List (Fin 5)
  | 0 => [1, 4]
  | 1 => [0, 2]
  | 2 => [1, 3]
  | 3 => [2, 4]
  | 4 => [3, 0]

/-- The cycle formed by `r₁` and the loop path. -/
def LoopG : SimpleGraph (Fin 5) where
  Adj a b := b ∈ loopNbrs a
  symm := ⟨by decide⟩
  loopless := ⟨by decide⟩

instance : DecidableRel LoopG.Adj := fun a b => inferInstanceAs (Decidable (b ∈ loopNbrs a))

/-- The vertices of the marker block. -/
abbrev MV := Fin 5 ⊕ (Fin 4 × BV)

instance instDecidableEqMV : DecidableEq MV := inferInstanceAs (DecidableEq (Fin 5 ⊕ (Fin 4 × BV)))

/-- The marker block: the cycle `(r₁, w, x, y, w')` and a copy of `D` at every path vertex. -/
abbrev MG : SimpleGraph MV := attach LoopG Fin.succ BG (Sum.inl ())

instance instDecidableRelMG : DecidableRel MG.Adj :=
  inferInstanceAs (DecidableRel (attach LoopG Fin.succ BG (Sum.inl ())).Adj)

/-- The vertices of the subdivided `K₄` with the marker block. -/
abbrev CV' := Fin 10 ⊕ (Fin 1 × MV)

instance instDecidableEqCV' : DecidableEq CV' :=
  inferInstanceAs (DecidableEq (Fin 10 ⊕ (Fin 1 × MV)))

/-- The subdivided `K₄` with the marker block attached at `t₁` by `r₁`. -/
abbrev CG' : SimpleGraph CV' := attach CoreG (fun _ : Fin 1 => tv 0) MG (Sum.inl 0)

instance instDecidableRelCG' : DecidableRel CG'.Adj :=
  inferInstanceAs (DecidableRel (attach CoreG (fun _ : Fin 1 => tv 0) MG (Sum.inl 0)).Adj)

/-- The vertices `t₂, …, t₆`. -/
def tv' (j : Fin 5) : CV' := Sum.inl (tv j.succ)

/-- The vertices of the graph with a marker. -/
abbrev QV := CV' ⊕ (Fin 5 × BV)

instance instDecidableEqQV : DecidableEq QV := inferInstanceAs (DecidableEq (CV' ⊕ (Fin 5 × BV)))

/-- The graph with `510` vertices. -/
abbrev QG : SimpleGraph QV := attach CG' tv' BG (Sum.inl ())

instance instDecidableRelQG : DecidableRel QG.Adj :=
  inferInstanceAs (DecidableRel (attach CG' tv' BG (Sum.inl ())).Adj)

theorem card_QV : Fintype.card QV = 510 := by
  simp only [QV, CV', MV, BV, WV, Fintype.card_sum, Fintype.card_prod, Fintype.card_fin,
    Fintype.card_unit]

/-! ## Connected, cubic, girth five -/

theorem LoopG_degree : ∀ p, LoopG.degree p = 2 := by decide

theorem card_filter_succ : ∀ p : Fin 5,
    (univ.filter (Fin.succ · = p)).card = if p = 0 then 0 else 1 := by decide

theorem MG_degree : ∀ v, MG.degree v = if v = Sum.inl 0 then 2 else 3 := by
  rintro (p | ⟨j, b⟩)
  · rw [attach_degree_inl, LoopG_degree, card_filter_succ]
    by_cases hp : p = 0 <;> simp [hp]
  · rw [attach_degree_inr, BG_degree]
    split_ifs <;> simp_all

theorem card_filter_tv0 : ∀ y : Fin 10,
    (univ.filter (fun _ : Fin 1 => tv 0 = y)).card = if y = 4 then 1 else 0 := by decide

theorem CG'_degree_inl : ∀ y, CG'.degree (Sum.inl y) = if y.val < 5 then 3 else 2 := by
  intro y
  rw [attach_degree_inl, CoreG_degree, card_filter_tv0]
  revert y
  decide

theorem CG'_degree_inr (k : Fin 1) (m : MV) : CG'.degree (Sum.inr (k, m)) = 3 := by
  rw [attach_degree_inr, MG_degree]
  split_ifs <;> simp_all

theorem card_filter_tv'_inl : ∀ y : Fin 10,
    (univ.filter (tv' · = Sum.inl y)).card = if y.val < 5 then 0 else 1 := by
  decide

theorem card_filter_tv'_inr (k : Fin 1) (m : MV) :
    (univ.filter (tv' · = Sum.inr (k, m))).card = 0 := by
  simp [tv']

theorem QG_degree : ∀ v, QG.degree v = 3 := by
  rintro ((y | ⟨k, m⟩) | ⟨j, b⟩)
  · rw [attach_degree_inl, CG'_degree_inl, card_filter_tv'_inl]
    split_ifs <;> rfl
  · rw [attach_degree_inl, CG'_degree_inr, card_filter_tv'_inr]
  · rw [attach_degree_inr, BG_degree]
    split_ifs <;> simp_all

theorem LoopG_noTriangle : NoTriangle LoopG := by unfold NoTriangle; decide

theorem LoopG_noQuadrilateral : NoQuadrilateral LoopG := by unfold NoQuadrilateral; decide

theorem BG_noTriangle : NoTriangle BG :=
  noTriangle_attach _ _ _ _ noTriangle_bot
    (noTriangle_attach _ _ _ _ noTriangle_bot KP_noTriangle)

theorem BG_noQuadrilateral : NoQuadrilateral BG :=
  noQuadrilateral_attach _ _ _ _ noQuadrilateral_bot
    (noQuadrilateral_attach _ _ _ _ noQuadrilateral_bot KP_noQuadrilateral)

theorem QG_noShortCycles : NoShortCycles QG :=
  noShortCycles_of
    (noTriangle_attach _ _ _ _
      (noTriangle_attach _ _ _ _ CoreG_noTriangle
        (noTriangle_attach _ _ _ _ LoopG_noTriangle BG_noTriangle)) BG_noTriangle)
    (noQuadrilateral_attach _ _ _ _
      (noQuadrilateral_attach _ _ _ _ CoreG_noQuadrilateral
        (noQuadrilateral_attach _ _ _ _ LoopG_noQuadrilateral BG_noQuadrilateral))
      BG_noQuadrilateral)

theorem LoopG_connected : LoopG.Connected := by
  have : Nonempty (Fin 5) := ⟨0⟩
  have a : ∀ {u v : Fin 5}, v ∈ loopNbrs u → LoopG.Reachable u v := fun h => Adj.reachable h
  have h : ∀ x, LoopG.Reachable 0 x := by
    intro x
    fin_cases x
    · rfl
    · exact a (by decide)
    · exact (a (v := 1) (by decide)).trans (a (by decide))
    · exact (a (v := 4) (by decide)).trans (a (by decide))
    · exact a (by decide)
  exact Connected.mk fun u v => (h u).symm.trans (h v)

theorem BG_connected : BG.Connected :=
  connected_attach _ _ _ _ connected_bot_unit <|
    connected_attach _ _ _ _ connected_bot_unit KP_connected

theorem QG_connected : QG.Connected :=
  connected_attach _ _ _ _
    (connected_attach _ _ _ _ CoreG_connected
      (connected_attach _ _ _ _ LoopG_connected BG_connected)) BG_connected

theorem QG_isCubicGirthFive : IsCubicGirthFive QG :=
  ⟨QG_connected, QG_degree, QG_noShortCycles⟩

/-- The cycle `(r₁, w, x, y, w')`. -/
def LoopG_cycle : LoopG.Walk 0 0 :=
  .cons (v := 1) (by decide) <| .cons (v := 2) (by decide) <| .cons (v := 3) (by decide) <|
    .cons (v := 4) (by decide) <| .cons (v := 0) (by decide) .nil

theorem LoopG_cycle_isCycle : LoopG_cycle.IsCycle := by
  rw [LoopG_cycle, Walk.cons_isCycle_iff, Walk.isPath_def]
  simp only [Walk.support_cons, Walk.support_nil, Walk.edges_cons, Walk.edges_nil]
  refine ⟨by decide, ?_⟩
  simp

theorem LoopG_not_isAcyclic : ¬ LoopG.IsAcyclic := fun h => h _ LoopG_cycle_isCycle

/-- The embedding of the loop into `QG`. -/
def loopToQG : LoopG →g QG :=
  (inlHom CG' tv' BG (Sum.inl ())).comp <|
    (blockHom CoreG (fun _ : Fin 1 => tv 0) MG (Sum.inl 0) 0).comp
      (inlHom LoopG Fin.succ BG (Sum.inl ()))

theorem loopToQG_injective : Function.Injective loopToQG := by
  intro x x' h
  have h' : (Sum.inl (Sum.inr (0, Sum.inl x)) : QV) = Sum.inl (Sum.inr (0, Sum.inl x')) := h
  simpa using h'

theorem QG_fiveCycle : ∃ (v : QV) (c : QG.Walk v v), c.IsCycle ∧ c.length = 5 :=
  ⟨_, LoopG_cycle.map loopToQG,
    (Walk.isCycle_map_iff_of_injective loopToQG_injective).mpr LoopG_cycle_isCycle, by
      rw [Walk.length_map]; rfl⟩

/-! ## The minimum set -/

/-- The anchors of the marker block: `r₁`, and in every copy of `D` the vertex `d` and the
copies of `B₀`. -/
def AM : Finset MV := liftSet (I := Fin 4) {0} AB

/-- The anchors of the subdivided `K₄` with the marker block. -/
def AC' : Finset CV' := liftSet (I := Fin 1) AC AM

/-- The minimum set of the graph with a marker. -/
def AQ : Finset QV := liftSet (I := Fin 5) AC' AB

theorem card_AB : AB.card = 17 := by
  rw [AB, card_liftSet, AW, card_liftSet, card_B₀]
  decide

theorem card_AQ : AQ.card = 158 := by
  rw [AQ, card_liftSet, AC', card_liftSet, AM, card_liftSet, card_AB]
  decide

theorem LoopG_isAnchorSet : IsAnchorSet LoopG {0} := by
  refine ⟨by decide, ?_, by decide⟩
  refine (isAcyclic_pathGraph 5).comap ⟨id, fun {u v} h => ?_⟩ Function.injective_id
  revert u v
  simp only [pathGraph_adj]
  decide

theorem AM_isAnchorSet : IsAnchorSet MG AM :=
  isAnchorSet_liftSet _ _ _ _ LoopG_isAnchorSet AB_isAnchorSet
    (fun j h => absurd h (by revert j; decide))
    (fun h => absurd inl_mem_AB h)
    (fun h => absurd inl_mem_AB h)

theorem inl_zero_mem_AM : (Sum.inl 0 : MV) ∈ AM := by simp [AM]

theorem AC'_isAnchorSet : IsAnchorSet CG' AC' :=
  isAnchorSet_liftSet _ _ _ _ CoreG_AC_isAnchorSet AM_isAnchorSet
    (fun _ h => absurd h (by decide))
    (fun h => absurd inl_zero_mem_AM h)
    (fun h => absurd inl_zero_mem_AM h)

theorem AQ_isAnchorSet : IsAnchorSet QG AQ :=
  isAnchorSet_liftSet _ _ _ _ AC'_isAnchorSet AB_isAnchorSet
    (fun j h => absurd h (by clear h; simp only [tv', AC', inl_mem_liftSet]; revert j; decide))
    (fun h => absurd inl_mem_AB h)
    (fun h => absurd inl_mem_AB h)

/-! ### The lower bound -/

/-- The marker block contains at least `69` anchors, and `70` if `r₁` is a site. -/
theorem M_bound {A : Finset MV} (hA : IsAnchorSet MG A) :
    69 + (if Sum.inl 0 ∈ A then 0 else 1) ≤ A.card := by
  have hsplit := card_split A
  have hD : ∀ j, 17 + (if Sum.inr (j, Sum.inl ()) ∈ A then 0 else 1) ≤
      (restr A fun x => Sum.inr (j, x)).card := by
    intro j
    have := B_bound (isAnchorSet_restr_block hA j)
    simpa only [mem_restr] using this
  have hsum := sum_bound 17 _ _ hD
  -- the loop vertices
  have hloop : (restr A Sum.inl).card = (if Sum.inl 0 ∈ A then 1 else 0) +
      (univ.filter fun j : Fin 4 => Sum.inl j.succ ∈ A).card := by
    rw [card_restr, Fin.sum_univ_succ, card_filter]
  -- the cycle `(r₁, w, x, y, w')` contains an anchor
  have hcyc : 1 ≤ (restr A Sum.inl).card := by
    rw [Nat.one_le_iff_ne_zero, Ne, card_eq_zero]
    intro h0
    have hp : ∀ p, Sum.inl p ∉ A := fun p hp => by
      have : p ∈ restr A Sum.inl := mem_restr.mpr hp
      rw [h0] at this
      simp at this
    apply LoopG_not_isAcyclic
    exact hA.2.1.comap (⟨Sum.inl, fun {u v} h => ⟨h, hp u, hp v⟩⟩ : LoopG →g forestGraph MG A)
      Sum.inl_injective
  -- an anchor on the path forces the adjacent `d` to be a site
  have hpd : (univ.filter fun j : Fin 4 => Sum.inl j.succ ∈ A) ⊆
      univ.filter fun j : Fin 4 => ¬ Sum.inr (j, Sum.inl ()) ∈ A := by
    intro j hj
    simp only [mem_filter, mem_univ, true_and] at hj ⊢
    intro hd
    exact hA.1 _ hj _ hd (by simp)
  have hpd' := card_le_card hpd
  beta_reduce at hsum
  split_ifs at hloop ⊢ <;> omega

/-- The subdivided `K₄` with the marker block. -/
theorem CG'_bound {A : Finset CV'} (hA : IsAnchorSet CG' A) :
    (restr A Sum.inl).card + 69 + (if Sum.inr (0, Sum.inl 0) ∈ A then 0 else 1) ≤ A.card := by
  have hsplit := card_split A
  rw [Fin.sum_univ_one] at hsplit
  have := M_bound (isAnchorSet_restr_block hA 0)
  simp only [mem_restr] at this
  omega

/-- **The count.** Every anchor set of the graph with a marker has at least `158` elements. -/
theorem QG_card_le {A : Finset QV} (hA : IsAnchorSet QG A) : 158 ≤ A.card := by
  have hsplit := card_split A
  have hA' : IsAnchorSet CG' (restr A Sum.inl) :=
    isAnchorSet_restr hA Sum.inl Sum.inl_injective (fun _ _ => Iff.rfl)
  have hC := CG'_bound hA'
  have hB : ∀ j, 17 + (if Sum.inr (j, Sum.inl ()) ∈ A then 0 else 1) ≤
      (restr A fun x => Sum.inr (j, x)).card := by
    intro j
    have := B_bound (isAnchorSet_restr_block hA j)
    simpa only [mem_restr] using this
  have hsum := sum_bound 17 _ _ hB
  let r : Fin 6 → QV :=
    Matrix.vecCons (Sum.inl (Sum.inr (0, Sum.inl 0))) fun j => Sum.inr (j, Sum.inl ())
  have hc := core_count hA (fun y => Sum.inl (Sum.inl y))
    (fun a b h => by simpa using h) (fun _ _ h => h) r (by
      intro i
      refine Fin.cases ?_ (fun j => ?_) i
      · simp [r, Matrix.cons_val_zero]
      · simp [r, Matrix.cons_val_succ, tv'])
  have hrestr : restr A (fun y => Sum.inl (Sum.inl y)) = restr (restr A Sum.inl) Sum.inl := by
    ext y
    simp
  have hr : (univ.filter fun i => r i ∉ A).card =
      (if Sum.inr (0, Sum.inl 0) ∈ restr A Sum.inl then 0 else 1) +
        (univ.filter fun j : Fin 5 => ¬ Sum.inr (j, Sum.inl ()) ∈ A).card := by
    rw [card_filter, card_filter, Fin.sum_univ_succ (n := 5)]
    simp only [r, Matrix.cons_val_zero, Matrix.cons_val_succ, mem_restr]
    by_cases h : Sum.inl (Sum.inr (0, Sum.inl 0)) ∈ A <;> simp [h]
  rw [hrestr, hr] at hc
  beta_reduce at hsum
  split_ifs at hc hC <;> omega

theorem AQ_isMinimumSet : IsMinimumSet QG AQ :=
  ⟨AQ_isAnchorSet, fun _ hB => card_AQ ▸ QG_card_le hB⟩

/-! ## The isolate packet and the marker -/

/-- The packet `{c₁, c₂, c₃, c₄}`. -/
def QQ : Finset QV :=
  {Sum.inl (Sum.inl 0), Sum.inl (Sum.inl 1), Sum.inl (Sum.inl 2), Sum.inl (Sum.inl 3)}

theorem mem_QQ {a : QV} : a ∈ QQ ↔ ∃ l : Fin 4, a = Sum.inl (Sum.inl (cv l)) := by
  simp only [QQ, mem_insert, mem_singleton]
  constructor
  · rintro (rfl | rfl | rfl | rfl)
    exacts [⟨0, rfl⟩, ⟨1, rfl⟩, ⟨2, rfl⟩, ⟨3, rfl⟩]
  · rintro ⟨l, rfl⟩
    revert l
    decide

theorem QG_adj_cv {l : Fin 4} {t : QV} (h : QG.Adj (Sum.inl (Sum.inl (cv l))) t) :
    ∃ y, t = Sum.inl (Sum.inl y) ∧ CoreG.Adj (cv l) y := by
  rcases t with (y | ⟨k, m⟩) | ⟨j, b⟩
  · exact ⟨y, rfl, h⟩
  · have h' : CG'.Adj (Sum.inl (cv l)) (Sum.inr (k, m)) := h
    exact absurd ((attach_adj_inl_inr _ _ _ _).mp h').1 (cv_ne_tv l 0).symm
  · have h1 := ((attach_adj_inl_inr _ _ _ _).mp h).1
    simp only [tv', Sum.inl.injEq] at h1
    exact absurd h1 (cv_ne_tv l j.succ).symm

/-- The vertices `t_i` are isolates of `QG - AQ`. -/
theorem QG_isIsolate_tv (i : Fin 6) : IsIsolate QG AQ (Sum.inl (Sum.inl (tv i))) := by
  refine ⟨by simp only [AQ, AC', inl_mem_liftSet]; revert i; decide,
    forest_degree_eq_zero _ ?_⟩
  rintro ((z | ⟨k, m⟩) | ⟨j, b⟩) h
  · have h' : CoreG.Adj (tv i) z := h
    clear h
    simp only [AQ, AC', inl_mem_liftSet]
    revert i z
    decide
  · have h' : CG'.Adj (Sum.inl (tv i)) (Sum.inr (k, m)) := h
    obtain ⟨-, rfl⟩ := (attach_adj_inl_inr _ _ _ _).mp h'
    simp [AQ, AC', AM]
  · obtain ⟨-, rfl⟩ := (attach_adj_inl_inr _ _ _ _).mp h
    simp [AQ, AB]

theorem QQ_isIsolatePacket : IsIsolatePacket QG AQ QQ := by
  refine ⟨⟨?_, by decide, ?_, ?_⟩, ?_⟩
  · intro a ha
    obtain ⟨l, rfl⟩ := mem_QQ.mp ha
    simp only [AQ, AC', inl_mem_liftSet]
    revert l
    decide
  · intro a ha b hb hab
    obtain ⟨l, rfl⟩ := mem_QQ.mp ha
    obtain ⟨m, rfl⟩ := mem_QQ.mp hb
    obtain ⟨y, h1, h2⟩ := core_site l m (fun h => hab (by rw [h]))
    exact ⟨Sum.inl (Sum.inl y), h1, h2⟩
  · intro a ha b hb c hc d hd t hab hcd hat hbt hct hdt
    obtain ⟨l, rfl⟩ := mem_QQ.mp ha
    obtain ⟨m, rfl⟩ := mem_QQ.mp hb
    obtain ⟨n, rfl⟩ := mem_QQ.mp hc
    obtain ⟨o, rfl⟩ := mem_QQ.mp hd
    obtain ⟨y, rfl, hy⟩ := QG_adj_cv hat
    rcases core_distinct l m n o y (fun h => hab (by rw [h])) (fun h => hcd (by rw [h])) hy hbt
      hct hdt with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · rfl
    · exact pair_comm _ _
  · intro a ha b hb hab t hat hbt
    obtain ⟨l, rfl⟩ := mem_QQ.mp ha
    obtain ⟨m, rfl⟩ := mem_QQ.mp hb
    obtain ⟨y, rfl, hy⟩ := QG_adj_cv hat
    obtain ⟨-, -, i, rfl⟩ := core_isolate l m y (fun h => hab (by rw [h])) hy hbt
    exact QG_isIsolate_tv i

/-- The vertex `r₁`. -/
def r₁ : QV := Sum.inl (Sum.inr (0, Sum.inl 0))

/-- The vertex `p` of the cycle `(r₁, w, x, y, w')` in `QG` (`r₁ = loopV 0`). -/
def loopV (p : Fin 5) : QV := Sum.inl (Sum.inr (0, Sum.inl p))

theorem loopV_not_mem {p : Fin 5} (hp : p ≠ 0) : loopV p ∉ AQ := by
  simp [loopV, AQ, AC', AM, hp]

theorem loopV_adj {p q : Fin 5} (hp : p ≠ 0) (hq : q ≠ 0) (h : LoopG.Adj p q) :
    (forestGraph QG AQ).Adj (loopV p) (loopV q) :=
  ⟨⟨rfl, h⟩, loopV_not_mem hp, loopV_not_mem hq⟩

/-- The forest degree of a loop vertex is its degree in the path `(w, x, y, w')`. -/
theorem forest_degree_loopV (p : Fin 5) (hp : p ≠ 0) :
    (forestGraph QG AQ).degree (loopV p) = (forestGraph LoopG {0}).degree p := by
  have h1 : (Sum.inr (0, Sum.inl p) : CV') ∉ AC' := by simpa [AC', AM] using hp
  have h2 : (Sum.inl p : MV) ∉ AM := by simpa [AM] using hp
  have h3 : p ∉ ({0} : Finset (Fin 5)) := by simpa using hp
  rw [loopV, AQ, forest_degree_attach_inl _ _ _ _ _ h1, AC',
    forest_degree_attach_inr _ _ _ _ _ _ h2, AM, forest_degree_attach_inl _ _ _ _ _ h3]
  simp [hp, inl_mem_AB]

/-- **The marker.** `r₁` is the third anchor at the site `t₁` of the packet (the common
neighbour of `c₁` and `c₂`, an isolate), and its two other neighbours `w, w'` are the two
terminals of one path component, the loop path `(w, x, y, w')`. -/
theorem QG_marker :
    r₁ ∈ AQ ∧ r₁ ∉ QQ ∧
      (∃ a ∈ QQ, ∃ b ∈ QQ, a ≠ b ∧ QG.Adj a (Sum.inl (Sum.inl (tv 0))) ∧
        QG.Adj b (Sum.inl (Sum.inl (tv 0)))) ∧
      QG.Adj r₁ (Sum.inl (Sum.inl (tv 0))) ∧ IsIsolate QG AQ (Sum.inl (Sum.inl (tv 0))) ∧
      QG.Adj r₁ (loopV 1) ∧ QG.Adj r₁ (loopV 4) ∧ AreMates QG AQ (loopV 1) (loopV 4) := by
  refine ⟨by simp [r₁, AQ, AC', AM], by decide,
    ⟨Sum.inl (Sum.inl 0), by decide, Sum.inl (Sum.inl 1), by decide, by decide, by decide,
      by decide⟩,
    by decide, QG_isIsolate_tv 0, by decide, by decide, ?_, ?_, ?_, ?_⟩
  · refine ⟨loopV_not_mem (by decide), ?_⟩
    rw [forest_degree_loopV 1 (by decide)]
    decide
  · refine ⟨loopV_not_mem (by decide), ?_⟩
    rw [forest_degree_loopV 4 (by decide)]
    decide
  · simp [loopV]
  · rw [comp, comp, ConnectedComponent.eq]
    exact ((loopV_adj (p := 1) (q := 2) (by decide) (by decide) (by decide)).reachable.trans
      (loopV_adj (p := 2) (q := 3) (by decide) (by decide) (by decide)).reachable).trans
      (loopV_adj (p := 3) (q := 4) (by decide) (by decide) (by decide)).reachable

/-! ## The statement -/

/-- **The example with a marker.** There is a connected cubic graph of girth five with `510`
vertices with a minimum set of `158` elements that has an isolate packet `Q` and a marker `r`:
an anchor outside `Q`, adjacent to a site `t` of `Q` (an isolate) and to two mates `w, w'`. -/
theorem marker_example :
    ∃ (V : Type) (_ : Fintype V) (_ : DecidableEq V) (G : SimpleGraph V)
      (_ : DecidableRel G.Adj),
      Fintype.card V = 510 ∧ IsCubicGirthFive G ∧
        (∃ (v : V) (c : G.Walk v v), c.IsCycle ∧ c.length = 5) ∧
        ∃ A Q : Finset V, IsMinimumSet G A ∧ A.card = 158 ∧ IsIsolatePacket G A Q ∧
          ∃ r t w w' : V, r ∈ A ∧ r ∉ Q ∧
            (∃ a ∈ Q, ∃ b ∈ Q, a ≠ b ∧ G.Adj a t ∧ G.Adj b t) ∧
            G.Adj r t ∧ IsIsolate G A t ∧ G.Adj r w ∧ G.Adj r w' ∧ AreMates G A w w' :=
  ⟨QV, inferInstance, inferInstance, QG, inferInstance, card_QV, QG_isCubicGirthFive,
    QG_fiveCycle, AQ, QQ, AQ_isMinimumSet, card_AQ, QQ_isIsolatePacket, r₁, _, _, _,
    QG_marker⟩

end FaithfulUnitDistance.Examples
