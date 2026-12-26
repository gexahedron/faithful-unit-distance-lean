module

public import FaithfulUnitDistance.Collapsed.SepPacket

@[expose] public section

/-!
# Theorem 3.11(b): the label system and the data

The label system `outLabels G A T' t x : LabelSystem V Empty` has the labels of `T'`, where `t`
is replaced by `t⁺` with `N_{t⁺} = N_t ∪ {x}` (`outNbr`); `out_forest` is the forest form of
Lemma 3.6 for it, for sets of anchors avoiding `x` and edge labels other than `t`.

`OutData G A T' u t x c` is the situation of the proof: a dependence of `Λ` with
`c_{t⁺, x} = 1`, written with the physical incidences of `t` (`Σ_{N_t} c_t = -1`) and the
balance `Σ c_{s,x} u_s = -u_t` at `x`. The exceptional isolates of the paper are the `IsFull`
ones (`t` included when it is an isolate with all of `N_t` active). `out_packet` is the
conclusion of the paper: without exceptional isolates there is a packet contained in `T'` that
contains `x` and two anchors of `N_t`.

**Deviation from the paper.** The count `3N ≤ 2(N - 1) + h + ν` is carried out with `KI0` and
the forest bound instead of naming the tree; the normalisation `c_{t⁺, x} = 1` replaces
"`c_{t⁺, x} ≠ 0`".
-/

namespace FaithfulUnitDistance.Sep

open SimpleGraph Finset Complex
open scoped ComplexConjugate InnerProductSpace

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
  {A : Finset V}

/-! ### The label system of Theorem 3.11 -/

section OutLabels

theorem sum_elemOf {M : Type*} [AddCommMonoid M] (T' : Finset V) (f : V → M) :
    ∑ i : Fin T'.card, f (elemOf T' i) = ∑ s ∈ T', f s := by
  rw [← Finset.sum_coe_sort T' f]
  exact Equiv.sum_comp T'.equivFin.symm (fun s : T' => f s)

theorem card_filter_elemOf (T' : Finset V) (P : V → Prop) [DecidablePred P] :
    (univ.filter (fun i : Fin T'.card => P (elemOf T' i))).card = (T'.filter P).card := by
  rw [card_filter, card_filter]
  exact sum_elemOf T' (fun s => if P s then 1 else 0)

variable (G A) in
/-- The neighbourhoods of the labels of Theorem 3.11: `N_{t⁺} = N_t ∪ {x}`. -/
noncomputable def outNbr (t x s : V) : Finset V :=
  if s = t then insert x (N G A t) else N G A s

variable (G A) in
/-- The labels of Theorem 3.11: the elements of `T'`, where `t` is replaced by `t⁺` with the
same direction and `N_{t⁺} = N_t ∪ {x}`. -/
@[reducible] noncomputable def outLabels (T' : Finset V) (t x : V) : LabelSystem V Empty where
  L := Fin T'.card
  src i := .inl (elemOf T' i)
  src_inj := fun i j h => elemOf_injective T' (Sum.inl.inj h)
  nbr i := outNbr G A t x (elemOf T' i)

/-- The forest bound of Theorem 3.11, for sets of anchors not containing `x` and edge labels
other than `t`. -/
theorem out_forest (hG : IsCubicGirthFive G) {T' : Finset V} {t x : V}
    (W : HexWalk G A) (φ : Phase G A) (ψ : Empty → ℝ)
    (hcf : CircuitFree (outLabels G A T' t x) W (Sum.elim φ ψ)) {c : V → V → ℝ}
    (hsum0 : ∀ s ∈ T', s ≠ t → ∑ a ∈ N G A s, c s a = 0)
    (hbal : ∀ v ∈ A, v ≠ x →
      ∑ s ∈ T'.filter (fun s => v ∈ N G A s), c s v • W.dir φ s = 0)
    (htri : ∀ v ∈ A, v ≠ x → (actAt G A T' c v).Nonempty → (actAt G A T' c v).card = 3)
    (S E : Finset V) (hSA : S ⊆ A) (hxS : x ∉ S) (hS : S.Nonempty)
    (hE : ∀ s ∈ E, s ∈ T' ∧ s ≠ t ∧ ∃ a ∈ S, ∃ b ∈ S, a ≠ b ∧ actN G A c s = {a, b}) :
    E.card + 1 ≤ S.card := by
  classical
  let c' : Fin T'.card → V → ℝ := fun i => c (elemOf T' i)
  let EL : Finset (Fin T'.card) := univ.filter (fun i => elemOf T' i ∈ E)
  have hET : ∀ s ∈ E, s ∈ T' := fun s hs => (hE s hs).1
  have hS' : ∀ a ∈ S, a ≠ x := fun a ha h => hxS (h ▸ ha)
  have hnbr : ∀ (i : Fin T'.card) (a : V), a ≠ x →
      (a ∈ (outLabels G A T' t x).nbr i ↔ a ∈ N G A (elemOf T' i)) := by
    intro i a hax
    show a ∈ outNbr G A t x (elemOf T' i) ↔ _
    unfold outNbr
    split_ifs with h
    · rw [h, mem_insert]
      exact ⟨fun h' => h'.resolve_left hax, Or.inr⟩
    · exact Iff.rfl
  have hnbrE : ∀ i : Fin T'.card, elemOf T' i ≠ t →
      (outLabels G A T' t x).nbr i = N G A (elemOf T' i) := by
    intro i h
    show outNbr G A t x _ = _
    unfold outNbr
    rw [if_neg h]
  have hELcard : EL.card = E.card := by
    rw [card_filter_elemOf T' (fun s => s ∈ E)]
    congr 1
    ext s
    simp only [mem_filter]
    exact ⟨fun h => h.2, fun h => ⟨hET s h, h⟩⟩
  have hact : ∀ a ∈ S, (univ.filter (fun l => a ∈ (outLabels G A T' t x).nbr l ∧
      c' l a ≠ 0)).card = (actAt G A T' c a).card := by
    intro a ha
    have : (univ.filter (fun l => a ∈ (outLabels G A T' t x).nbr l ∧ c' l a ≠ 0)) =
        univ.filter (fun l : Fin T'.card => a ∈ N G A (elemOf T' l) ∧ c (elemOf T' l) a ≠ 0) := by
      ext l
      simp only [mem_filter, mem_univ, true_and]
      rw [hnbr l a (hS' a ha)]
    rw [this, card_filter_elemOf T' (fun s => a ∈ N G A s ∧ c s a ≠ 0)]
    rfl
  have key := hcf.forest_bound c' S EL ?_ ?_ ?_ ?_ ?_ hS
  · rwa [hELcard] at key
  · intro l hl
    have hlE : elemOf T' l ∈ E := (mem_filter.1 hl).2
    obtain ⟨_, hne, a, ha, b, hb, hab, hN⟩ := hE _ hlE
    refine ⟨a, ha, b, hb, hab, ?_⟩
    rw [hnbrE l hne]
    exact hN
  · intro l hl
    have hlE : elemOf T' l ∈ E := (mem_filter.1 hl).2
    obtain ⟨_, hne, _⟩ := hE _ hlE
    rw [hnbrE l hne]
    exact hsum0 _ (elemOf_mem T' l) hne
  · intro a ha h2
    rw [hact a ha]
    apply htri a (hSA ha) (hS' a ha)
    unfold ldeg at h2
    obtain ⟨l, hl⟩ := card_pos.1 (by omega : 0 < (EL.filter (fun l =>
      a ∈ (outLabels G A T' t x).nbr l ∧ c' l a ≠ 0)).card)
    rw [mem_filter] at hl
    exact ⟨elemOf T' l, mem_actAt.2 ⟨elemOf_mem T' l, (hnbr l a (hS' a ha)).1 hl.2.1, hl.2.2⟩⟩
  · intro a ha _
    rw [sum_filter]
    have : ∀ l : Fin T'.card, (if a ∈ (outLabels G A T' t x).nbr l then
        c' l a • (outLabels G A T' t x).dir W (fun C => Sum.elim φ ψ (Sum.inl C))
          (fun j => Sum.elim φ ψ (Sum.inr j)) l else 0) =
        (fun s => if a ∈ N G A s then c s a • W.dir φ s else 0) (elemOf T' l) := by
      intro l
      simp only [hnbr l a (hS' a ha)]
      rfl
    rw [sum_congr rfl fun l _ => this l, sum_elemOf T' (fun s => if a ∈ N G A s then
      c s a • W.dir φ s else 0), ← sum_filter]
    exact hbal a (hSA ha) (hS' a ha)
  · intro a ha b hb hab _ _ l l' hll' h1 h2 h3 h4 _ _ _ _
    rw [hnbr _ _ (hS' a ha)] at h1 h2
    rw [hnbr _ _ (hS' b hb)] at h3 h4
    have hij : elemOf T' l ≠ elemOf T' l' := fun h => hll' (elemOf_injective T' h)
    exact N_inter_false hG hij hab h1 h2 h3 h4

end OutLabels

/-! ### The data of Theorem 3.11 at fixed phases -/

section OutCore

/-- Labels at `w` meeting a set `S0 ∌ w` are at most `|S0|` (girth condition). -/
theorem labels_card_le (hG : IsCubicGirthFive G) {c : V → V → ℝ} {w : V} (L S0 : Finset V)
    (hL : ∀ t ∈ L, w ∈ actN G A c t) (hS0 : ∀ p ∈ S0, p ≠ w)
    (h : ∀ t ∈ L, ∃ p ∈ S0, p ∈ actN G A c t) : L.card ≤ S0.card := by
  refine card_le_card_of_forall_subsingleton (fun t p => p ∈ actN G A c t)
    (fun t ht => ?_) (fun p hp => ?_)
  · obtain ⟨p, hp, h'⟩ := h t ht; exact ⟨p, hp, h'⟩
  · intro t ht t' ht'
    exact eq_of_two_common hG (hS0 p hp) (actN_subset ht.2) (actN_subset ht'.2)
      (actN_subset (hL t ht.1)) (actN_subset (hL t' ht'.1))

/-- The `|actN g ∩ S|` of a label is at most `|N_g| - 1` if one anchor of it is outside `S`. -/
theorem actN_inter_card_le {c : V → V → ℝ} {t v : V} {S : Finset V} (hv : v ∈ N G A t)
    (hvS : v ∉ S) : (actN G A c t ∩ S).card ≤ (N G A t).card - 1 := by
  have : actN G A c t ∩ S ⊆ (N G A t).erase v := by
    intro a ha
    rw [mem_inter] at ha
    exact mem_erase.2 ⟨fun h => hvS (h ▸ ha.2), actN_subset ha.1⟩
  have := card_le_card this
  rw [card_erase_of_mem hv] at this
  exact this

theorem NonPar.smul_left {z w : ℂ} (h : NonPar z w) {r : ℝ} (hr : r ≠ 0) : NonPar (r • z) w := by
  unfold NonPar at h ⊢
  have : (conj (r • z) * w).im = r * (conj z * w).im := by
    simp only [Complex.real_smul, map_mul, conj_ofReal, mul_im, ofReal_re, ofReal_im, mul_re]
    ring
  rw [this]
  exact mul_ne_zero hr h

variable (G A) in
/-- The situation in the proof of Theorem 3.11(b): a dependence of `(T' \ {t}) ∪ {t⁺}` with
`c_{t⁺, x} = 1`, written with the physical incidences of `t` and the extra coefficient at `x`. -/
structure OutData (T' : Finset V) (u : V → ℂ) (t x : V) (c : V → V → ℝ) : Prop where
  hG : IsCubicGirthFive G
  hA : IsMinimumSet G A
  hT : T' ⊆ Tset G A
  htT : t ∈ T'
  hx : x ∈ A
  hxN : x ∉ N G A t
  par : ∀ s ∈ T', ∀ s' ∈ T', s ≠ s' → NonPar (u s) (u s')
  unit : ∀ s ∈ T', u s ≠ 0
  sum0 : ∀ s ∈ T', s ≠ t → ∑ a ∈ N G A s, c s a = 0
  sumt : ∑ a ∈ N G A t, c t a = -1
  bal : ∀ v ∈ A, v ≠ x → ∑ s ∈ T'.filter (fun s => v ∈ N G A s), c s v • u s = 0
  balx : ∑ s ∈ T'.filter (fun s => x ∈ N G A s), c s x • u s = -u t
  forest : ∀ S E : Finset V, S ⊆ A → x ∉ S → S.Nonempty →
    (∀ s ∈ E, s ∈ T' ∧ s ≠ t ∧ ∃ a ∈ S, ∃ b ∈ S, a ≠ b ∧ actN G A c s = {a, b}) →
    E.card + 1 ≤ S.card

namespace OutData

variable {T' : Finset V} {u : V → ℂ} {t x : V} {c : V → V → ℝ}
variable (D : OutData G A T' u t x c)
include D

theorem act_ne {a : V} (ha : a ∈ A) (hax : a ≠ x) (hne : (actAt G A T' c a).Nonempty) :
    (actAt G A T' c a).card = 3 ∧ IsRigid G A a ∧ ∀ w, G.Adj a w → w ∈ actAt G A T' c a :=
  actAt_trivalent D.hG D.hT D.par D.unit ha (D.bal a ha hax) hne

theorem card3 {a : V} (ha : a ∈ A) (hax : a ≠ x) (hne : (actAt G A T' c a).Nonempty) :
    (actAt G A T' c a).card = 3 := (D.act_ne ha hax hne).1

theorem t_notMem_actAt_x : t ∉ actAt G A T' c x := fun h => D.hxN (mem_actAt.1 h).2.1

theorem actAt_erase_x : actAt G A (T'.erase t) c x = actAt G A T' c x := by
  ext s
  simp only [mem_actAt, mem_erase]
  constructor
  · rintro ⟨⟨_, hs⟩, h⟩; exact ⟨hs, h⟩
  · rintro ⟨hs, h⟩
    exact ⟨⟨fun hst => D.hxN (hst ▸ h.1), hs⟩, h⟩

theorem act_x : 2 ≤ (actAt G A T' c x).card ∧ (¬ IsRigid G A x →
    (actAt G A T' c x).card = 2 ∧ ((G.neighborFinset x).filter (IsInner G A)).card = 1 ∧
      ∀ s, G.Adj x s → InT G A s → s ∈ actAt G A T' c x) := by
  have hbal : ∑ s ∈ (T'.erase t).filter (fun s => x ∈ N G A s), c s x • u s = -u t := by
    rw [filter_erase, erase_eq_of_notMem (show t ∉ T'.filter (fun s => x ∈ N G A s) from
      fun h => D.hxN (mem_filter.1 h).2)]
    exact D.balx
  have := actAt_load D.hG D.hA.1 (F := T'.erase t) (fun s hs => D.hT (mem_of_mem_erase hs))
    D.hx (neg_ne_zero.2 (D.unit t D.htT)) (fun s hs => by
      have h := (D.par t D.htT s (mem_of_mem_erase hs) (ne_of_mem_erase hs).symm).neg_left
      exact h) hbal
  rw [D.actAt_erase_x] at this
  exact this

theorem x_active : (actAt G A T' c x).Nonempty :=
  card_pos.1 (by have := D.act_x.1; omega)

theorem nonrigid_eq {a : V} (ha : a ∈ A) (hne : (actAt G A T' c a).Nonempty)
    (hr : ¬ IsRigid G A a) : a = x := by
  by_contra h
  exact hr (D.act_ne ha h hne).2.1

theorem t_active : (actN G A c t).Nonempty := by
  by_contra h
  rw [not_nonempty_iff_eq_empty] at h
  have := D.sumt
  rw [← sum_filter_ne_zero] at this
  change ∑ b ∈ actN G A c t, c t b = -1 at this
  rw [h, sum_empty] at this
  norm_num at this

theorem active_of_actN {s a : V} (hs : s ∈ T') (ha : a ∈ actN G A c s) :
    (actAt G A T' c a).Nonempty := ⟨s, (mem_actAt_iff hs).2 ha⟩

theorem mem_actSet_of_actN {s a : V} (hs : s ∈ T') (ha : a ∈ actN G A c s) :
    a ∈ actSet G A T' c :=
  mem_actSet.2 ⟨mem_A_of_mem_N (actN_subset ha), D.active_of_actN hs ha⟩

theorem full_active {g a : V} (hg : IsFull G A T' c g) (ha : a ∈ N G A g) :
    g ∈ actAt G A T' c a := by
  rw [mem_actAt_iff hg.1, hg.2.2]; exact ha

/-- Active labels other than `t` are edge labels or full isolates. -/
theorem label {s : V} (hs : s ∈ T') (hst : s ≠ t) :
    actN G A c s = ∅ ∨ (actN G A c s).card = 2 ∨ IsFull G A T' c s := by
  have hT := mem_Tset.1 (D.hT hs)
  have hle : (actN G A c s).card ≤ (N G A s).card := card_le_card actN_subset
  have hne1 := card_actN_ne_one (D.sum0 s hs hst)
  rcases hT.sep_isTerminal_or_isIsolate with h | h
  · rw [card_N_of_isTerminal D.hG h] at hle
    interval_cases hc : (actN G A c s).card
    · exact Or.inl (card_eq_zero.1 hc)
    · exact absurd rfl hne1
    · exact Or.inr (Or.inl rfl)
  · rw [card_N_of_isIsolate D.hG h] at hle
    interval_cases hc : (actN G A c s).card
    · exact Or.inl (card_eq_zero.1 hc)
    · exact absurd rfl hne1
    · exact Or.inr (Or.inl rfl)
    · exact Or.inr (Or.inr ⟨hs, h, eq_of_subset_of_card_le actN_subset
        (by rw [hc, card_N_of_isIsolate D.hG h])⟩)

theorem t_le_two (hnf : ¬ IsFull G A T' c t) : (actN G A c t).card ≤ 2 := by
  have hT := mem_Tset.1 (D.hT D.htT)
  have hle : (actN G A c t).card ≤ (N G A t).card := card_le_card actN_subset
  rcases hT.sep_isTerminal_or_isIsolate with h | h
  · rw [card_N_of_isTerminal D.hG h] at hle; exact hle
  · rw [card_N_of_isIsolate D.hG h] at hle
    by_contra h3
    exact hnf ⟨D.htT, h, eq_of_subset_of_card_le actN_subset
      (by rw [card_N_of_isIsolate D.hG h]; omega)⟩

/-- Every full isolate contains a source (Lemma 3.3(c)). -/
theorem full_source {g : V} (hg : IsFull G A T' c g) : ∃ v ∈ N G A g, IsSource G A v := by
  have hrig : ∀ a ∈ N G A g, a ≠ x → IsRigid G A a := fun a ha hax =>
    (D.act_ne (mem_A_of_mem_N ha) hax ⟨g, D.full_active hg ha⟩).2.1
  by_cases hxg : x ∈ N G A g
  · refine locks_c D.hG D.hA hg.2.1 hxg (fun a ha hax => hrig a ha hax) ?_
    by_cases hrx : IsRigid G A x
    · rw [hrx.sep_card_inner]; omega
    · rw [(D.act_x.2 hrx).2.1]
  · obtain ⟨r, hr⟩ : (N G A g).Nonempty :=
      card_pos.1 (by rw [card_N_of_isIsolate D.hG hg.2.1]; omega)
    have hrx : r ≠ x := fun h => hxg (h ▸ hr)
    refine locks_c D.hG D.hA hg.2.1 hr (fun a ha _ => hrig a ha (fun h => hxg (h ▸ ha))) ?_
    rw [(hrig r hr hrx).sep_card_inner]; omega

/-- **Key inequality** of Theorem 3.11: for a non-empty set `S ∌ x` of active anchors,
`|S| + 2 ≤ bdry(S) + |actN_t ∩ S|`, the label `t` never being an edge label. -/
theorem KI0 (S : Finset V) (hSA : S ⊆ A) (hS : S.Nonempty)
    (hact : ∀ a ∈ S, (actAt G A T' c a).Nonempty) (hxS : x ∉ S) :
    S.card + 2 ≤ bdry G A (T'.erase t) c S + (actN G A c t ∩ S).card := by
  have hf := D.forest S (edgesIn G A (T'.erase t) c S) hSA hxS hS (fun s hs => by
    rw [edgesIn, mem_filter] at hs
    obtain ⟨p, q, hpq, he⟩ := card_eq_two.1 hs.2.1
    exact ⟨mem_of_mem_erase hs.1, ne_of_mem_erase hs.1, p, hs.2.2 (by rw [he]; simp), q,
      hs.2.2 (by rw [he]; simp), hpq, he⟩)
  have hsum := sum_card_actAt (G := G) (A := A) T' c S
  rw [← sum_erase_add T' _ D.htT, ← sum_filter_add_sum_filter_not (T'.erase t)
    (fun s => (actN G A c s).card = 2 ∧ actN G A c s ⊆ S)] at hsum
  have hE : ∑ s ∈ (T'.erase t).filter (fun s => (actN G A c s).card = 2 ∧ actN G A c s ⊆ S),
      (actN G A c s ∩ S).card = 2 * (edgesIn G A (T'.erase t) c S).card := by
    rw [edgesIn, card_eq_sum_ones, mul_sum]
    refine sum_congr rfl fun s hs => ?_
    rw [mem_filter] at hs
    rw [inter_eq_left.2 hs.2.2, hs.2.1, mul_one]
  have h3 : ∑ a ∈ S, (actAt G A T' c a).card = 3 * S.card := by
    rw [sum_congr rfl fun a ha => D.card3 (hSA ha) (fun h => hxS (h ▸ ha)) (hact a ha),
      sum_const, smul_eq_mul, mul_comm]
  unfold bdry
  omega

/-- The final count for a unique full isolate `g`: if the anchors of a set `B ∋ v` and `x`
are joined only among themselves, except for one label at `x` and the isolate `g`, there is
a cycle. -/
theorem forest_contra {g v : V} (hg : IsFull G A T' c g)
    (huniq : ∀ g', IsFull G A T' c g' → g' = g) (B X : Finset V) (hvB : v ∈ B)
    (hvg : v ∈ N G A g) (hBg : ∀ b ∈ B, b ≠ v → b ∉ N G A g) (hxg : x ∉ N G A g)
    (hxB : x ∉ B) (htB : actN G A c t ⊆ B) (hX : X.card ≤ 1)
    (hXx : X ⊆ actAt G A T' c x)
    (hcl : ∀ s ∈ T', s ≠ t → ¬ IsFull G A T' c s → s ∉ X → ∀ b ∈ insert x B,
      b ∈ actN G A c s → actN G A c s ⊆ insert x B) : False := by
  set S := actSet G A T' c \ insert x B with hSdef
  have hmemS : ∀ a, a ∈ S ↔ a ∈ A ∧ (actAt G A T' c a).Nonempty ∧ a ∉ insert x B := by
    intro a; rw [hSdef, mem_sdiff, mem_actSet, and_assoc]
  have hgS : (N G A g).erase v ⊆ S := by
    intro a ha
    obtain ⟨hav, haN⟩ := mem_erase.1 ha
    refine (hmemS a).2 ⟨mem_A_of_mem_N haN, ⟨g, D.full_active hg haN⟩, ?_⟩
    rw [mem_insert]
    rintro (rfl | haB)
    · exact hxg haN
    · exact hBg a haB hav haN
  have hgc : ((N G A g).erase v).card = 2 := by
    rw [card_erase_of_mem hvg, card_N_of_isIsolate D.hG hg.2.1]
  have hS2 : 2 ≤ S.card := hgc ▸ card_le_card hgS
  have hSne : S.Nonempty := card_pos.1 (by omega)
  have hKI := D.KI0 S (fun a ha => ((hmemS a).1 ha).1) hSne (fun a ha => ((hmemS a).1 ha).2.1)
    (fun h => ((hmemS x).1 h).2.2 (mem_insert_self _ _))
  have ht0 : (actN G A c t ∩ S).card = 0 := by
    rw [card_eq_zero, eq_empty_iff_forall_notMem]
    intro a ha
    rw [mem_inter] at ha
    exact ((hmemS a).1 ha.2).2.2 (mem_insert_of_mem (htB ha.1))
  have hgX : g ∉ X := fun h => hxg (mem_actAt.1 (hXx h)).2.1
  have hb := bdry_le (T'.erase t) c S (insert g X) (fun s hs hne hnot => by
    by_cases hsX : s ∈ X
    · exact mem_insert_of_mem hsX
    by_cases hsf : IsFull G A T' c s
    · rw [huniq s hsf]; exact mem_insert_self _ _
    exfalso
    have hsT := mem_of_mem_erase hs
    have hst := ne_of_mem_erase hs
    have h2 : (actN G A c s).card = 2 := by
      rcases D.label hsT hst with h | h | h
      · exact absurd h (hne.mono inter_subset_left).ne_empty
      · exact h
      · exact absurd h hsf
    obtain ⟨b, hb, hbS⟩ := not_subset.1 (fun h' => hnot ⟨h2, h'⟩)
    have hbB : b ∈ insert x B := by
      by_contra hbB
      exact hbS ((hmemS b).2 ⟨mem_A_of_mem_N (actN_subset hb), D.active_of_actN hsT hb, hbB⟩)
    have hsub := hcl s hsT hst hsf hsX b hbB hb
    obtain ⟨a, ha⟩ := hne
    rw [mem_inter] at ha
    exact ((hmemS a).1 ha.2).2.2 (hsub ha.1))
  rw [sum_insert hgX] at hb
  have hg2 : (actN G A c g ∩ S).card ≤ 2 := by
    have := actN_inter_card_le (c := c) (S := S) hvg
      (fun h => ((hmemS v).1 h).2.2 (mem_insert_of_mem hvB))
    rw [card_N_of_isIsolate D.hG hg.2.1] at this
    exact this
  have hX1 : ∑ s ∈ X, (actN G A c s ∩ S).card ≤ 1 := by
    have hle : ∀ s ∈ X, (actN G A c s ∩ S).card ≤ 1 := by
      intro s hs
      have hsT := actAt_subset (hXx hs)
      have hxs := (mem_actAt_iff hsT).1 (hXx hs)
      have hst : s ≠ t := fun h => D.hxN (h ▸ actN_subset hxs)
      have hsf : ¬ IsFull G A T' c s := fun h => hxg (huniq s h ▸ actN_subset hxs)
      have h2 : (actN G A c s).card = 2 := by
        rcases D.label hsT hst with h | h | h
        · rw [h] at hxs; exact absurd hxs (notMem_empty _)
        · exact h
        · exact absurd h hsf
      have hsub : actN G A c s ∩ S ⊆ (actN G A c s).erase x := fun a ha =>
        mem_erase.2 ⟨fun h => ((hmemS a).1 (mem_inter.1 ha).2).2.2 (h ▸ mem_insert_self _ _),
          (mem_inter.1 ha).1⟩
      have := card_le_card hsub
      rw [card_erase_of_mem hxs, h2] at this
      exact this
    calc _ ≤ X.card • 1 := sum_le_card_nsmul _ _ _ hle
      _ ≤ 1 := by rw [smul_eq_mul, mul_one]; exact hX
  omega

/-- **Conclusion of Theorem 3.11(b).** Without full isolates there is a packet containing `x`
and two anchors of `N_t`. -/
theorem out_packet (hnf : ∀ g, ¬ IsFull G A T' c g) :
    ∃ Q, IsPacket G A Q ∧ ContainsPacket G T' Q ∧ x ∈ Q ∧ 2 ≤ (Q ∩ N G A t).card := by
  have hOE : ∀ s ∈ T', s ≠ t → (actN G A c s).Nonempty → (actN G A c s).card = 2 := by
    intro s hs hst hne
    rcases D.label hs hst with h | h | h
    · exact absurd h hne.ne_empty
    · exact h
    · exact absurd h (hnf s)
  obtain ⟨M, hMdef⟩ : ∃ M, M = actSet G A T' c \ {x} := ⟨_, rfl⟩
  have hmemM : ∀ a, a ∈ M ↔ a ∈ A ∧ (actAt G A T' c a).Nonempty ∧ a ≠ x := by
    intro a; rw [hMdef, mem_sdiff, mem_actSet, mem_singleton, and_assoc]
  have htM : actN G A c t ⊆ M := fun b hb => (hmemM b).2 ⟨mem_A_of_mem_N (actN_subset hb),
    D.active_of_actN D.htT hb, fun h => D.hxN (h ▸ actN_subset hb)⟩
  have hMne : M.Nonempty := D.t_active.mono htM
  have hxM : x ∉ M := fun h => ((hmemM x).1 h).2.2 rfl
  have hKI := D.KI0 M (fun a ha => ((hmemM a).1 ha).1) hMne (fun a ha => ((hmemM a).1 ha).2.1)
    hxM
  rw [inter_eq_left.2 htM] at hKI
  have hle1 : ∀ s ∈ actAt G A T' c x, (actN G A c s ∩ M).card ≤ 1 := by
    intro s hs
    have hsT := actAt_subset hs
    have hxs := (mem_actAt_iff hsT).1 hs
    have hst : s ≠ t := fun h => D.hxN (h ▸ actN_subset hxs)
    have hsub : actN G A c s ∩ M ⊆ (actN G A c s).erase x := fun a ha =>
      mem_erase.2 ⟨fun h => hxM (h ▸ (mem_inter.1 ha).2), (mem_inter.1 ha).1⟩
    have := card_le_card hsub
    rw [card_erase_of_mem hxs, hOE s hsT hst ⟨x, hxs⟩] at this
    exact this
  have hb : bdry G A (T'.erase t) c M ≤ (actAt G A T' c x).card := by
    refine (bdry_le (T'.erase t) c M (actAt G A T' c x) ?_).trans ?_
    · intro s hs hne hnot
      have hsT := mem_of_mem_erase hs
      have hst := ne_of_mem_erase hs
      have h2 := hOE s hsT hst (hne.mono inter_subset_left)
      obtain ⟨b, hb, hbM⟩ := not_subset.1 (fun h' => hnot ⟨h2, h'⟩)
      have hbx : b = x := by
        by_contra hbx
        exact hbM ((hmemM b).2 ⟨mem_A_of_mem_N (actN_subset hb), D.active_of_actN hsT hb, hbx⟩)
      rw [← hbx]
      exact (mem_actAt_iff hsT).2 hb
    · calc _ ≤ (actAt G A T' c x).card • 1 := sum_le_card_nsmul _ _ _ hle1
        _ = _ := by rw [smul_eq_mul, mul_one]
  have hlab : ∀ s ∈ actAt G A T' c x, x ∈ actN G A c s := fun s hs =>
    (mem_actAt_iff (actAt_subset hs)).1 hs
  have hother : ∀ s ∈ actAt G A T' c x, ∃ p ∈ M, actN G A c s = {x, p} := by
    intro s hs
    have hsT := actAt_subset hs
    have hxs := hlab s hs
    have hst : s ≠ t := fun h => D.hxN (h ▸ actN_subset hxs)
    obtain ⟨p, hpx, hp⟩ := eq_pair_of_card_two_of_mem (hOE s hsT hst ⟨x, hxs⟩) hxs
    have hpa : p ∈ actN G A c s := by rw [hp]; simp
    exact ⟨p, (hmemM p).2 ⟨mem_A_of_mem_N (actN_subset hpa), D.active_of_actN hsT hpa, hpx⟩, hp⟩
  have hh : (actAt G A T' c x).card ≤ M.card :=
    labels_card_le D.hG (w := x) (actAt G A T' c x) M hlab (fun p hp => ((hmemM p).1 hp).2.2)
      (fun s hs => by
        obtain ⟨p, hp, he⟩ := hother s hs
        exact ⟨p, hp, by rw [he]; simp⟩)
  have hν := D.t_le_two (hnf t)
  have hh3 := card_actAt_le (A := A) (F := T') (c := c) (a := x) D.hG
  have hνeq : (actN G A c t).card = 2 := by omega
  have hheq : (actAt G A T' c x).card = M.card := by omega
  have hto : ∀ m ∈ M, ∃ s ∈ T', actN G A c s = {m, x} := by
    intro m hm
    by_contra hno
    push_neg at hno
    have := labels_card_le D.hG (w := x) (actAt G A T' c x) (M.erase m) hlab
      (fun p hp => ((hmemM p).1 (mem_of_mem_erase hp)).2.2) (fun s hs => by
        obtain ⟨p, hp, he⟩ := hother s hs
        refine ⟨p, mem_erase.2 ⟨fun hpm => hno s (actAt_subset hs) ?_, hp⟩, by rw [he]; simp⟩
        rw [he, hpm, pair_comm])
    rw [card_erase_of_mem hm] at this
    have := card_pos.2 hMne
    omega
  obtain ⟨b, b', hbb', htbb⟩ := card_eq_two.1 hνeq
  have hbM : b ∈ M := htM (by rw [htbb]; simp)
  have hb'M : b' ∈ M := htM (by rw [htbb]; simp)
  obtain ⟨sbx, hsbxT, hsbx⟩ := hto b hbM
  obtain ⟨sb'x, hsb'xT, hsb'x⟩ := hto b' hb'M
  have third : ∀ {p p' sp : V}, p ∈ M → p ≠ p' → actN G A c t = {p, p'} → sp ∈ T' →
      actN G A c sp = {p, x} →
      ∃ q ∈ M, q ≠ p ∧ q ≠ p' ∧ ∃ s ∈ T', actN G A c s = {p, q} := by
    intro p p' sp hp hpp' htp hspT hsp
    obtain ⟨hpA, hpact, hpx⟩ := (hmemM p).1 hp
    have h3 := D.card3 hpA hpx hpact
    obtain ⟨f, hf, hfn⟩ := exists_mem_notMem_of_card_lt_card (s := {t, sp})
      (t := actAt G A T' c p) (by have := card_le_two (a := t) (b := sp); omega)
    have hfT := actAt_subset hf
    have hpf := (mem_actAt_iff hfT).1 hf
    have hft : f ≠ t := fun h => hfn (by rw [h]; simp)
    have hfsp : f ≠ sp := fun h => hfn (by rw [h]; simp)
    obtain ⟨q, hqp, hfN⟩ := eq_pair_of_card_two_of_mem (hOE f hfT hft ⟨p, hpf⟩) hpf
    have hq : q ∈ actN G A c f := by rw [hfN]; simp
    have hqx : q ≠ x := by
      rintro rfl
      exact hfsp (eq_of_two_common D.hG hpx (actN_subset hpf)
        (actN_subset (show p ∈ actN G A c sp by rw [hsp]; simp)) (actN_subset hq)
        (actN_subset (show q ∈ actN G A c sp by rw [hsp]; simp)))
    have hqp' : q ≠ p' := by
      rintro rfl
      exact hft (eq_of_two_common D.hG hpp' (actN_subset hpf)
        (actN_subset (show p ∈ actN G A c t by rw [htp]; simp)) (actN_subset hq)
        (actN_subset (show q ∈ actN G A c t by rw [htp]; simp)))
    exact ⟨q, (hmemM q).2 ⟨mem_A_of_mem_N (actN_subset hq), D.active_of_actN hfT hq, hqx⟩, hqp,
      hqp', f, hfT, hfN⟩
  obtain ⟨q, hqM, hqb, hqb', s1, hs1T, hs1⟩ := third hbM hbb' htbb hsbxT hsbx
  obtain ⟨q', hq'M, hq'b', hq'b, s2, hs2T, hs2⟩ :=
    third hb'M hbb'.symm (by rw [htbb, pair_comm]) hsb'xT hsb'x
  have hqq' : q' = q := by
    by_contra hne
    have hsub : ({b, b', q, q'} : Finset V) ⊆ M := by
      intro a ha
      simp only [mem_insert, mem_singleton] at ha
      rcases ha with rfl | rfl | rfl | rfl <;> assumption
    have h4 : ({b, b', q, q'} : Finset V).card = 4 := by
      rw [card_insert_of_notMem (by simp [hbb', hqb.symm, hq'b.symm]),
        card_insert_of_notMem (by simp [hqb'.symm, hq'b'.symm]), card_pair (Ne.symm hne)]
    have := card_le_card hsub
    omega
  rw [hqq'] at hs2
  obtain ⟨sqx, hsqxT, hsqx⟩ := hto q hqM
  have hxb : x ≠ b := fun h => hxM (h ▸ hbM)
  have hxb' : x ≠ b' := fun h => hxM (h ▸ hb'M)
  have hxq : x ≠ q := fun h => hxM (h ▸ hqM)
  have Psymm : ∀ {a b : V}, (∃ s ∈ T', actN G A c s = {a, b}) →
      ∃ s ∈ T', actN G A c s = {b, a} := fun ⟨s, hs, h⟩ => ⟨s, hs, by rw [h, pair_comm]⟩
  have Pbb : ∃ s ∈ T', actN G A c s = {b, b'} := ⟨t, D.htT, htbb⟩
  have Pbx : ∃ s ∈ T', actN G A c s = {b, x} := ⟨sbx, hsbxT, hsbx⟩
  have Pb'x : ∃ s ∈ T', actN G A c s = {b', x} := ⟨sb'x, hsb'xT, hsb'x⟩
  have Pqx : ∃ s ∈ T', actN G A c s = {q, x} := ⟨sqx, hsqxT, hsqx⟩
  have Pbq : ∃ s ∈ T', actN G A c s = {b, q} := ⟨s1, hs1T, hs1⟩
  have Pb'q : ∃ s ∈ T', actN G A c s = {b', q} := ⟨s2, hs2T, hs2⟩
  have hP : ∀ a ∈ ({x, b, b', q} : Finset V), ∀ d ∈ ({x, b, b', q} : Finset V), a ≠ d →
      ∃ s ∈ T', actN G A c s = {a, d} := by
    intro a ha d hd had
    simp only [mem_insert, mem_singleton] at ha hd
    rcases ha with rfl | rfl | rfl | rfl <;> rcases hd with rfl | rfl | rfl | rfl <;>
      first
      | exact absurd rfl had
      | exact Pbb | exact Psymm Pbb | exact Pbx | exact Psymm Pbx | exact Pb'x
      | exact Psymm Pb'x | exact Pqx | exact Psymm Pqx | exact Pbq | exact Psymm Pbq
      | exact Pb'q | exact Psymm Pb'q
  have hQA : ({x, b, b', q} : Finset V) ⊆ A := by
    intro a ha
    simp only [mem_insert, mem_singleton] at ha
    rcases ha with rfl | rfl | rfl | rfl
    · exact D.hx
    · exact ((hmemM _).1 hbM).1
    · exact ((hmemM _).1 hb'M).1
    · exact ((hmemM _).1 hqM).1
  have hQ4 : ({x, b, b', q} : Finset V).card = 4 := by
    rw [card_insert_of_notMem (by simp [hxb, hxb', hxq]),
      card_insert_of_notMem (by simp [hbb', hqb.symm]), card_pair hqb'.symm]
  have hQ := packet_of_sig D.hG (T' := T') hQA hQ4 (actN G A c) (fun a ha d hd had => by
    obtain ⟨s, hs, h⟩ := hP a ha d hd had
    refine ⟨s, hs, (adj_of_mem_N (actN_subset (show a ∈ actN G A c s by rw [h]; simp))).symm,
      (adj_of_mem_N (actN_subset (show d ∈ actN G A c s by rw [h]; simp))).symm, h⟩)
  refine ⟨_, hQ.1, hQ.2, by simp, ?_⟩
  have hsub : ({b, b'} : Finset V) ⊆ ({x, b, b', q} : Finset V) ∩ N G A t := by
    intro a ha
    simp only [mem_insert, mem_singleton] at ha
    rcases ha with rfl | rfl
    · exact mem_inter.2 ⟨by simp, actN_subset (by rw [htbb]; simp)⟩
    · exact mem_inter.2 ⟨by simp, actN_subset (by rw [htbb]; simp)⟩
  have := card_le_card hsub
  rw [card_pair hbb'] at this
  exact this

end OutData

end OutCore

end FaithfulUnitDistance.Sep
