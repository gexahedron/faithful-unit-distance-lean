module

public import FaithfulUnitDistance.Collapsed.SepGeneric

@[expose] public section

/-!
# The label system of Theorem 3.10

The labels of `T'` together with the label `*` with `N_* = {x, y}` and the free phase `ψ`
(`sepLabels G A T' x y : LabelSystem V Unit`), and the forest bound of Lemma 3.6 for it
(`sep_forest`), phrased with elements of `T'` and the label `*`.
-/

namespace FaithfulUnitDistance.Sep

open SimpleGraph Finset Complex
open scoped ComplexConjugate

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
  {A : Finset V}

/-! ### Labels indexed by `Option (Fin |T'|)` -/

section Labels

variable (T' : Finset V)

/-- The label `some i` of an element of `T'`. -/
noncomputable def labOf (s : V) : Option (Fin T'.card) :=
  if h : s ∈ T' then some (T'.equivFin ⟨s, h⟩) else none

/-- The element of `T'` with label `some i`. -/
noncomputable def elemOf (i : Fin T'.card) : V := (T'.equivFin.symm i).1

theorem elemOf_mem (i : Fin T'.card) : elemOf T' i ∈ T' := (T'.equivFin.symm i).2

theorem elemOf_injective : Function.Injective (elemOf T') := fun _ _ h =>
  T'.equivFin.symm.injective (Subtype.ext h)

theorem labOf_eq {s : V} (hs : s ∈ T') : ∃ i, labOf T' s = some i ∧ elemOf T' i = s :=
  ⟨T'.equivFin ⟨s, hs⟩, by simp [labOf, hs], by simp [elemOf]⟩

theorem sum_some_eq {M : Type*} [AddCommMonoid M] (f : Option (Fin T'.card) → M) :
    ∑ i : Fin T'.card, f (some i) = ∑ s ∈ T', f (labOf T' s) := by
  rw [← Equiv.sum_comp T'.equivFin (fun i => f (some i)),
    ← Finset.sum_coe_sort T' (fun s => f (labOf T' s))]
  refine Finset.sum_congr rfl fun s _ => ?_
  simp [labOf, s.2]

theorem sum_option_eq {M : Type*} [AddCommMonoid M] (f : Option (Fin T'.card) → M) :
    ∑ l, f l = f none + ∑ s ∈ T', f (labOf T' s) := by
  rw [Fintype.sum_option, sum_some_eq]

theorem card_filter_option (P : Option (Fin T'.card) → Prop) [DecidablePred P] :
    (univ.filter P).card = (if P none then 1 else 0) + (T'.filter (fun s => P (labOf T' s))).card := by
  rw [card_filter, sum_option_eq, card_filter]

end Labels

/-! ### The label system of Theorem 3.10 -/

section SepLabels

variable (G A) in
/-- The neighbourhoods of the labels of Theorem 3.10. -/
noncomputable def sepNbr (T' : Finset V) (x y : V) : Option (Fin T'.card) → Finset V
  | none => {x, y}
  | some i => N G A (elemOf T' i)

variable (G A) in
/-- The labels of Theorem 3.10: the elements of `T'` and the label `*` with `N_* = {x, y}` and a
phase of its own. -/
@[reducible] noncomputable def sepLabels (T' : Finset V) (x y : V) : LabelSystem V Unit where
  L := Option (Fin T'.card)
  src l := match l with
    | none => .inr ()
    | some i => .inl (elemOf T' i)
  src_inj := by
    intro l l' h
    match l, l' with
    | none, none => rfl
    | none, some _ => simp at h
    | some _, none => simp at h
    | some i, some j =>
      simp only [Sum.inl.injEq] at h
      exact congrArg some (elemOf_injective T' h)
  nbr := sepNbr G A T' x y

/-- The coefficients of the dependence of `T' ∪ {*}`. -/
noncomputable def sepCoef (T' : Finset V) (x y : V) (c : V → V → ℝ) :
    Option (Fin T'.card) → V → ℝ
  | none => fun a => if a = x then -1 else if a = y then 1 else 0
  | some i => c (elemOf T' i)

variable {T' : Finset V} {x y : V}

theorem sepLabels_nbr_lab {s : V} (hs : s ∈ T') :
    sepNbr G A T' x y (labOf T' s) = N G A s := by
  obtain ⟨i, hi, he⟩ := labOf_eq T' hs
  rw [hi]; exact congrArg (N G A) he

theorem sepCoef_lab {c : V → V → ℝ} {s : V} (hs : s ∈ T') :
    sepCoef T' x y c (labOf T' s) = c s := by
  obtain ⟨i, hi, he⟩ := labOf_eq T' hs
  rw [hi]; exact congrArg c he

theorem sepLabels_dir_lab (W : HexWalk G A) (φ : Phase G A) (ψ : Unit → ℝ) {s : V}
    (hs : s ∈ T') :
    (sepLabels G A T' x y).dir W φ ψ (labOf T' s) = W.dir φ s := by
  obtain ⟨i, hi, he⟩ := labOf_eq T' hs
  rw [hi]; simp only [LabelSystem.dir, sepLabels, he]

theorem sepLabels_dir_none (W : HexWalk G A) (φ : Phase G A) (ψ : Unit → ℝ) :
    (sepLabels G A T' x y).dir W φ ψ none = Complex.exp (↑(ψ ()) * Complex.I) := by
  simp only [LabelSystem.dir, sepLabels]

/-- Degree of an anchor in a set `E ⊆ T'` of labels, `*` counted if `star`. -/
noncomputable def sdeg (G : SimpleGraph V) [DecidableRel G.Adj] (A : Finset V)
    (c : V → V → ℝ) (x y : V) (E : Finset V) (star : Bool) (a : V) : ℕ :=
  (E.filter (fun t => a ∈ actN G A c t)).card + (if star = true ∧ (a = x ∨ a = y) then 1 else 0)

/-- Membership in the set of edge labels `E ∪ {*}` (the latter if `star`). -/
def inEL (T' E : Finset V) (star : Bool) : Option (Fin T'.card) → Prop
  | none => star = true
  | some i => elemOf T' i ∈ E

theorem sepL_card_filter (P : (sepLabels G A T' x y).L → Prop) [DecidablePred P] :
    (univ.filter P).card =
      (if P none then 1 else 0) + (T'.filter (fun s => P (labOf T' s))).card :=
  card_filter_option T' P

theorem sepL_sum {M : Type*} [AddCommMonoid M] (f : (sepLabels G A T' x y).L → M) :
    ∑ l, f l = f none + ∑ s ∈ T', f (labOf T' s) :=
  sum_option_eq T' f

/-- The forest bound of Theorem 3.10 in terms of elements of `T'` and the label `*`. -/
theorem sep_forest (hG : IsCubicGirthFive G) (hxy : x ≠ y) (W : HexWalk G A)
    (φ : Phase G A) (ψ : Unit → ℝ)
    (hcf : CircuitFree (sepLabels G A T' x y) W (Sum.elim φ ψ)) {c : V → V → ℝ}
    (hsum0 : ∀ t ∈ T', ∑ a ∈ N G A t, c t a = 0)
    (hbal : ∀ a ∈ A, ∑ t ∈ T'.filter (fun t => a ∈ N G A t), c t a • W.dir φ t =
      single x (Complex.exp (↑(ψ ()) * Complex.I)) a -
        single y (Complex.exp (↑(ψ ()) * Complex.I)) a)
    (S E : Finset V) (star : Bool) (hSA : S ⊆ A) (hS : S.Nonempty)
    (hE : ∀ t ∈ E, t ∈ T' ∧ ∃ a ∈ S, ∃ b ∈ S, a ≠ b ∧ actN G A c t = {a, b})
    (hstar : star = true → x ∈ S ∧ y ∈ S)
    (htri : ∀ a ∈ S, 2 ≤ sdeg G A c x y E star a →
      (actAt G A T' c a).card + (if a = x ∨ a = y then 1 else 0) = 3)
    (hii : x ∈ S → y ∈ S → 2 ≤ sdeg G A c x y E star x → 2 ≤ sdeg G A c x y E star y →
      ∀ t ∈ T', x ∈ actN G A c t → y ∉ actN G A c t) :
    E.card + (if star = true then 1 else 0) + 1 ≤ S.card := by
  classical
  have hET : E ⊆ T' := fun t ht => (hE t ht).1
  let c' : Option (Fin T'.card) → V → ℝ := sepCoef T' x y c
  let EL : Finset (Option (Fin T'.card)) := univ.filter (inEL T' E star)
  have hELnone : (none : Option (Fin T'.card)) ∈ EL ↔ star = true :=
    ⟨fun h => (mem_filter.1 h).2, fun h => mem_filter.2 ⟨mem_univ _, h⟩⟩
  have hELlab : ∀ s ∈ T', (labOf T' s ∈ EL ↔ s ∈ E) := by
    intro s hs
    obtain ⟨i, hi, he⟩ := labOf_eq T' hs
    rw [hi]
    constructor
    · intro h
      have : elemOf T' i ∈ E := (mem_filter.1 h).2
      rwa [he] at this
    · intro h
      exact mem_filter.2 ⟨mem_univ _, show elemOf T' i ∈ E by rwa [he]⟩
  have hnone_nbr : sepNbr G A T' x y none = {x, y} := rfl
  have hnone_nbr' : (sepLabels G A T' x y).nbr none = {x, y} := rfl
  have hnbr_lab : ∀ s ∈ T', (sepLabels G A T' x y).nbr (labOf T' s) = N G A s :=
    fun s hs => sepLabels_nbr_lab hs
  have hc'x : c' none x = -1 := by simp [c', sepCoef]
  have hc'y : c' none y = 1 := by simp [c', sepCoef, hxy.symm]
  have hc'lab : ∀ s ∈ T', c' (labOf T' s) = c s := fun s hs => sepCoef_lab hs
  have hnone_act : ∀ a, (a ∈ sepNbr G A T' x y none ∧ c' none a ≠ 0) ↔
      (a = x ∨ a = y) := by
    intro a
    rw [hnone_nbr]
    by_cases hxa : a = x
    · subst hxa; simp [hc'x]
    by_cases hya : a = y
    · subst hya; simp [hc'y]
    simp [hxa, hya]
  -- the degree in `EL` is `sdeg`
  have hdeg : ∀ a, ldeg (sepLabels G A T' x y) c' EL a = sdeg G A c x y E star a := by
    intro a
    unfold ldeg sdeg
    rw [filter_filter, sepL_card_filter, add_comm]
    congr 1
    · congr 1
      ext s
      simp only [mem_filter, mem_actN]
      constructor
      · rintro ⟨hs, hl, hn, hc⟩
        exact ⟨(hELlab s hs).1 (mem_filter.2 ⟨mem_univ _, hl⟩),
          by rwa [sepLabels_nbr_lab hs] at hn, by rwa [hc'lab s hs] at hc⟩
      · rintro ⟨hs, hn, hc⟩
        exact ⟨hET hs, (mem_filter.1 ((hELlab s (hET hs)).2 hs)).2,
          by rwa [sepLabels_nbr_lab (hET hs)], by rwa [hc'lab s (hET hs)]⟩
    · exact if_congr (and_congr Iff.rfl (hnone_act a)) rfl rfl
  have hELcard : EL.card = E.card + (if star = true then 1 else 0) := by
    rw [card_filter_option T' (inEL T' E star), add_comm]
    congr 1
    · congr 1
      ext s
      simp only [mem_filter]
      constructor
      · rintro ⟨hs, hl⟩; exact (hELlab s hs).1 (mem_filter.2 ⟨mem_univ _, hl⟩)
      · intro hs; exact ⟨hET hs, (mem_filter.1 ((hELlab s (hET hs)).2 hs)).2⟩
    · exact if_congr Iff.rfl rfl rfl
  have key := hcf.forest_bound c' S EL ?_ ?_ ?_ ?_ ?_ hS
  · rw [hELcard] at key; exact key
  · -- edge labels
    intro l hl
    match l, hl with
    | none, hl =>
      have hst := hELnone.1 hl
      refine ⟨x, (hstar hst).1, y, (hstar hst).2, hxy, ?_⟩
      ext v
      rw [mem_filter, hnone_act]
      simp
    | some i, hl =>
      have hi : elemOf T' i ∈ E := (mem_filter.1 hl).2
      obtain ⟨_, a, ha, b, hb, hab, hN⟩ := hE _ hi
      exact ⟨a, ha, b, hb, hab, hN⟩
  · intro l hl
    match l, hl with
    | none, _ =>
      show ∑ v ∈ ({x, y} : Finset V), c' none v = 0
      rw [sum_pair hxy, hc'x, hc'y]; norm_num
    | some i, _ => exact hsum0 _ (elemOf_mem T' i)
  · intro a ha h2
    rw [hdeg] at h2
    have := htri a ha h2
    rw [sepL_card_filter, ← this, add_comm]
    congr 1
    · congr 1
      ext s
      simp only [mem_filter, mem_actAt]
      constructor
      · rintro ⟨hs, hn, hc⟩
        exact ⟨hs, by rwa [sepLabels_nbr_lab hs] at hn, by rwa [hc'lab s hs] at hc⟩
      · rintro ⟨hs, hn, hc⟩
        exact ⟨hs, by rwa [sepLabels_nbr_lab hs], by rwa [hc'lab s hs]⟩
    · exact if_congr (hnone_act a) rfl rfl
  · intro a ha _
    have hbal' := hbal a (hSA ha)
    rw [sum_filter, sepL_sum]
    have hrest : ∑ s ∈ T', (if a ∈ (sepLabels G A T' x y).nbr (labOf T' s) then
        c' (labOf T' s) a • (sepLabels G A T' x y).dir W (fun C => Sum.elim φ ψ (Sum.inl C))
          (fun j => Sum.elim φ ψ (Sum.inr j)) (labOf T' s) else 0) =
        ∑ t ∈ T'.filter (fun t => a ∈ N G A t), c t a • W.dir φ t := by
      rw [sum_filter]
      refine sum_congr rfl fun s hs => ?_
      rw [hnbr_lab s hs, hc'lab s hs]
      congr 1
      exact congrArg _ (sepLabels_dir_lab W φ ψ hs)
    rw [hrest, hbal']
    have hdn : (sepLabels G A T' x y).dir W (fun C => Sum.elim φ ψ (Sum.inl C))
        (fun j => Sum.elim φ ψ (Sum.inr j)) none = Complex.exp (↑(ψ ()) * Complex.I) :=
      sepLabels_dir_none W φ ψ
    rw [hdn, hnone_nbr']
    by_cases hxa : a = x
    · subst hxa
      simp [hc'x, single, Pi.single_apply, hxy]
    by_cases hya : a = y
    · subst hya
      simp [hc'y, single, Pi.single_apply, hxa]
    simp [hxa, hya, single, Pi.single_apply]
  · intro a ha b hb hab hda hdb l l' hll' h1 h2 h3 h4 h5 h6 h7 h8
    rw [hdeg] at hda hdb
    match l, l', hll', h1, h2, h3, h4, h5, h6, h7, h8 with
    | none, none, hll', _, _, _, _, _, _, _, _ => exact hll' rfl
    | none, some j, _, h1, h2, h3, h4, h5, h6, h7, h8 =>
      have hab' : (a = x ∧ b = y) ∨ (a = y ∧ b = x) := by
        rw [hnone_nbr'] at h1 h3
        simp only [mem_insert, mem_singleton] at h1 h3
        rcases h1 with rfl | rfl <;> rcases h3 with rfl | rfl
        · exact absurd rfl hab
        · exact Or.inl ⟨rfl, rfl⟩
        · exact Or.inr ⟨rfl, rfl⟩
        · exact absurd rfl hab
      have hs := elemOf_mem T' j
      rcases hab' with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact hii ha hb hda hdb _ hs (mem_actN.2 ⟨h2, h6⟩) (mem_actN.2 ⟨h4, h8⟩)
      · exact hii hb ha hdb hda _ hs (mem_actN.2 ⟨h4, h8⟩) (mem_actN.2 ⟨h2, h6⟩)
    | some i, none, _, h1, h2, h3, h4, h5, h6, h7, h8 =>
      have hab' : (a = x ∧ b = y) ∨ (a = y ∧ b = x) := by
        rw [hnone_nbr'] at h2 h4
        simp only [mem_insert, mem_singleton] at h2 h4
        rcases h2 with rfl | rfl <;> rcases h4 with rfl | rfl
        · exact absurd rfl hab
        · exact Or.inl ⟨rfl, rfl⟩
        · exact Or.inr ⟨rfl, rfl⟩
        · exact absurd rfl hab
      have hs := elemOf_mem T' i
      rcases hab' with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact hii ha hb hda hdb _ hs (mem_actN.2 ⟨h1, h5⟩) (mem_actN.2 ⟨h3, h7⟩)
      · exact hii hb ha hdb hda _ hs (mem_actN.2 ⟨h3, h7⟩) (mem_actN.2 ⟨h1, h5⟩)
    | some i, some j, hll', h1, h2, h3, h4, _, _, _, _ =>
      have hij : elemOf T' i ≠ elemOf T' j := fun h =>
        hll' (congrArg some (elemOf_injective T' h))
      exact N_inter_false hG hij hab h1 h2 h3 h4

end SepLabels

end FaithfulUnitDistance.Sep
