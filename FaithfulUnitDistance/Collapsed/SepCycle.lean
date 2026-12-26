module

public import FaithfulUnitDistance.Collapsed.Circuit
public import FaithfulUnitDistance.Collapsed.Regular
public import FaithfulUnitDistance.Collapsed.Dependence
public import FaithfulUnitDistance.Anchors.PacketStructure
public import Mathlib.Combinatorics.SimpleGraph.Acyclic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
public import Mathlib.LinearAlgebra.Complex.FiniteDimensional

@[expose] public section

/-!
# The forest form of Lemma 3.6 (support for Theorems 3.10 and 3.11)

`CircuitFree Λ W x` is the conclusion of the contract `circuit` (Lemma 3.6) at the phases `x`,
and `generic_circuitFree` records that it holds for generic phases. The main result is
`CircuitFree.forest_bound`: for a set `S` of anchors at which exactly three incidences are
active, all with labels whose anchors satisfy condition (ii) of Lemma 3.6, a set `E` of edge
labels (labels with exactly two active anchors, both in `S`) satisfies `|E| + 1 ≤ |S|`.

**Deviation from the paper.** The paper exhibits, in each case of the proofs of Theorems 3.10 and
3.12, a cycle in a graph of edge labels and applies Lemma 3.6 to it. Here Lemma 3.6 is used once
and for all to show that the graph of edge labels on a set of trivalent anchors has fewer edges
than vertices (`labelGraph`; otherwise Mathlib's `exists_isCycle_of_card_le` gives a cycle,
which is turned into a circuit of Lemma 3.6), and the proofs count edges instead of naming
cycles: every "so `F` contains a cycle" of the paper becomes an inequality `|S| ≤ |E|`
contradicting `forest_bound`.

All declarations of the lane live in the namespace `FaithfulUnitDistance.Sep`; the few
dot-notation lemmas about contract predicates are named `FaithfulUnitDistance.X.sep_*`, so that
they cannot clash with lemmas of other lanes.
-/

namespace FaithfulUnitDistance.Sep

open SimpleGraph Finset

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
  {A : Finset V}

/-- The body of Lemma 3.6 at one point `x` of the parameter space. -/
noncomputable def CircuitFree {κ : Type} (Λ : LabelSystem V κ) (W : HexWalk G A)
    (x : ((forestGraph G A).ConnectedComponent ⊕ κ) → ℝ) : Prop :=
  ∀ (c : Λ.L → V → ℝ) (k : ℕ) (xs : Fin (k + 3) → V) (es gs : Fin (k + 3) → Λ.L),
    Function.Injective xs → Function.Injective es →
    (∀ i, (Λ.nbr (es i)).filter (fun a => c (es i) a ≠ 0) = {xs i, xs (i + 1)}) →
    (∀ i, c (es i) (xs i) + c (es i) (xs (i + 1)) = 0) →
    (∀ i, univ.filter (fun l => xs i ∈ Λ.nbr l ∧ c l (xs i) ≠ 0) =
      {es (i - 1), es i, gs i}) →
    (∀ i, gs i ≠ es (i - 1) ∧ gs i ≠ es i) →
    (∀ i, ∑ l ∈ univ.filter (fun l => xs i ∈ Λ.nbr l),
      c l (xs i) • Λ.dir W (fun C => x (.inl C)) (fun j => x (.inr j)) l = 0) →
    (∀ i j, i ≠ j → ∀ l l', l ≠ l' →
      xs i ∈ Λ.nbr l → xs i ∈ Λ.nbr l' → xs j ∈ Λ.nbr l → xs j ∈ Λ.nbr l' →
      c l (xs i) ≠ 0 → c l' (xs i) ≠ 0 → c l (xs j) ≠ 0 → c l' (xs j) ≠ 0 → False) →
    False

/-- Lemma 3.6 in the form `Generic (CircuitFree Λ W)`. -/
theorem generic_circuitFree (hG : IsCubicGirthFive G) (hA : IsMinimumSet G A) (W : HexWalk G A)
    (hW : W.Nonparallel) {κ : Type} [Fintype κ] (Λ : LabelSystem V κ)
    (hT : ∀ l t, Λ.src l = .inl t → InT G A t) : Generic (CircuitFree Λ W) :=
  circuit hG hA W hW Λ hT

/-- Two two-element finsets that are equal. -/
theorem pair_eq_pair_cases {α : Type*} [DecidableEq α] {a b c d : α}
    (h : ({a, b} : Finset α) = {c, d}) :
    (a = c ∧ b = d) ∨ (a = d ∧ b = c) ∨ (a = b ∧ c = d) := by
  have ha : a ∈ ({c, d} : Finset α) := h ▸ by simp
  have hb : b ∈ ({c, d} : Finset α) := h ▸ by simp
  have hc : c ∈ ({a, b} : Finset α) := h.symm ▸ by simp
  have hd : d ∈ ({a, b} : Finset α) := h.symm ▸ by simp
  simp only [mem_insert, mem_singleton] at ha hb hc hd
  rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;> simp_all

section Forest

variable {κ : Type} {Λ : LabelSystem V κ} {W : HexWalk G A}
  {x : ((forestGraph G A).ConnectedComponent ⊕ κ) → ℝ}

/-- The degree of an anchor in a set `E` of labels: the number of labels of `E` active at it. -/
noncomputable def ldeg (Λ : LabelSystem V κ) (c : Λ.L → V → ℝ) (E : Finset Λ.L) (a : V) : ℕ :=
  (E.filter (fun l => a ∈ Λ.nbr l ∧ c l a ≠ 0)).card

/-- The graph on `S` whose edges are the labels of `E`. -/
noncomputable def labelGraph (Λ : LabelSystem V κ) (c : Λ.L → V → ℝ) (S : Finset V) (E : Finset Λ.L) :
    SimpleGraph S where
  Adj p q := p ≠ q ∧ ∃ l ∈ E, (Λ.nbr l).filter (fun v => c l v ≠ 0) = {p.1, q.1}
  symm := ⟨fun p q ⟨h, l, hl, hl'⟩ => ⟨h.symm, l, hl, by rw [hl', pair_comm]⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

/-- **The forest bound.** Edge labels through trivalent anchors satisfying condition (ii) of
Lemma 3.6 contain no circuit; hence `|E| + 1 ≤ |S|`. -/
theorem CircuitFree.forest_bound (hcf : CircuitFree Λ W x) (c : Λ.L → V → ℝ) (S : Finset V)
    (E : Finset Λ.L)
    (hE : ∀ l ∈ E, ∃ a ∈ S, ∃ b ∈ S, a ≠ b ∧ (Λ.nbr l).filter (fun v => c l v ≠ 0) = {a, b})
    (hsum : ∀ l ∈ E, ∑ v ∈ Λ.nbr l, c l v = 0)
    (htri : ∀ a ∈ S, 2 ≤ ldeg Λ c E a →
      (univ.filter (fun l => a ∈ Λ.nbr l ∧ c l a ≠ 0)).card = 3)
    (hbal : ∀ a ∈ S, 2 ≤ ldeg Λ c E a →
      ∑ l ∈ univ.filter (fun l => a ∈ Λ.nbr l),
        c l a • Λ.dir W (fun C => x (.inl C)) (fun j => x (.inr j)) l = 0)
    (hii : ∀ a ∈ S, ∀ b ∈ S, a ≠ b → 2 ≤ ldeg Λ c E a → 2 ≤ ldeg Λ c E b → ∀ l l', l ≠ l' →
      a ∈ Λ.nbr l → a ∈ Λ.nbr l' → b ∈ Λ.nbr l → b ∈ Λ.nbr l' →
      c l a ≠ 0 → c l' a ≠ 0 → c l b ≠ 0 → c l' b ≠ 0 → False)
    (hS : S.Nonempty) : E.card + 1 ≤ S.card := by
  classical
  by_contra hlt
  have hSE : S.card ≤ E.card := by omega
  obtain ⟨s0, hs0⟩ := hS
  haveI : Nonempty V := ⟨s0⟩
  set H := labelGraph Λ c S E with hH
  -- active sets
  have act_of : ∀ l ∈ E, ∀ v, v ∈ (Λ.nbr l).filter (fun v => c l v ≠ 0) →
      v ∈ Λ.nbr l ∧ c l v ≠ 0 := fun l _ v hv => by simpa using hv
  -- two distinct labels of `E` with the same active pair are impossible
  have hsimple : ∀ l ∈ E, ∀ l' ∈ E, ∀ a b, a ∈ S → b ∈ S → a ≠ b →
      (Λ.nbr l).filter (fun v => c l v ≠ 0) = {a, b} →
      (Λ.nbr l').filter (fun v => c l' v ≠ 0) = {a, b} → l = l' := by
    intro l hl l' hl' a b ha hb hab h1 h2
    by_contra hne
    have hal : a ∈ Λ.nbr l ∧ c l a ≠ 0 := act_of l hl a (by rw [h1]; simp)
    have hbl : b ∈ Λ.nbr l ∧ c l b ≠ 0 := act_of l hl b (by rw [h1]; simp)
    have hal' : a ∈ Λ.nbr l' ∧ c l' a ≠ 0 := act_of l' hl' a (by rw [h2]; simp)
    have hbl' : b ∈ Λ.nbr l' ∧ c l' b ≠ 0 := act_of l' hl' b (by rw [h2]; simp)
    have hdeg : ∀ v, v ∈ Λ.nbr l ∧ c l v ≠ 0 → v ∈ Λ.nbr l' ∧ c l' v ≠ 0 →
        2 ≤ ldeg Λ c E v := by
      intro v h h'
      unfold ldeg
      have : ({l, l'} : Finset Λ.L) ⊆ E.filter (fun m => v ∈ Λ.nbr m ∧ c m v ≠ 0) := by
        intro m hm
        simp only [mem_insert, mem_singleton] at hm
        rcases hm with rfl | rfl
        · exact mem_filter.2 ⟨hl, h⟩
        · exact mem_filter.2 ⟨hl', h'⟩
      calc 2 = ({l, l'} : Finset Λ.L).card := (card_pair hne).symm
        _ ≤ _ := card_le_card this
    exact hii a ha b hb hab (hdeg a hal hal') (hdeg b hbl hbl') l l' hne hal.1 hal'.1 hbl.1
      hbl'.1 hal.2 hal'.2 hbl.2 hbl'.2
  -- the edge count
  choose! fa hfa fb hfb hfab hfAS using hE
  let f : Λ.L → Sym2 S := fun l =>
    if h : fa l ∈ S ∧ fb l ∈ S then s(⟨fa l, h.1⟩, ⟨fb l, h.2⟩) else s(⟨s0, hs0⟩, ⟨s0, hs0⟩)
  have hfmem : ∀ l ∈ (E : Set Λ.L), f l ∈ H.edgeSet := by
    intro l hl
    have h : fa l ∈ S ∧ fb l ∈ S := ⟨hfa l hl, hfb l hl⟩
    simp only [f, dif_pos h, mem_edgeSet]
    refine ⟨fun heq => hfab l hl (congrArg Subtype.val heq), l, hl, hfAS l hl⟩
  have hfinj : Set.InjOn f (E : Set Λ.L) := by
    intro l hl l' hl' heq
    have h : fa l ∈ S ∧ fb l ∈ S := ⟨hfa l hl, hfb l hl⟩
    have h' : fa l' ∈ S ∧ fb l' ∈ S := ⟨hfa l' hl', hfb l' hl'⟩
    simp only [f, dif_pos h, dif_pos h', Sym2.eq_iff, Subtype.mk.injEq] at heq
    have e1 := hfAS l hl
    have e2 := hfAS l' hl'
    rcases heq with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · rw [← h1, ← h2] at e2
      exact hsimple l hl l' hl' _ _ h.1 h.2 (hfab l hl) e1 e2
    · rw [← h1, ← h2, pair_comm] at e2
      exact hsimple l hl l' hl' _ _ h.1 h.2 (hfab l hl) e1 e2
  have hcard : Nat.card S ≤ H.edgeSet.ncard := by
    rw [Nat.card_eq_fintype_card, Fintype.card_coe]
    calc S.card ≤ E.card := hSE
      _ = (E : Set Λ.L).ncard := (Set.ncard_coe_finset E).symm
      _ ≤ H.edgeSet.ncard := Set.ncard_le_ncard_of_injOn f hfmem hfinj (Set.toFinite _)
  haveI : Nonempty S := ⟨⟨s0, hs0⟩⟩
  obtain ⟨v, p, hp⟩ := exists_isCycle_of_card_le hcard
  -- the circuit
  have h3 := hp.three_le_length
  obtain ⟨k, hk⟩ : ∃ k, p.length = k + 3 := ⟨p.length - 3, by omega⟩
  let xs : Fin (k + 3) → V := fun i => (p.getVert i.val).1
  have hadj : ∀ i : Fin (k + 3), H.Adj (p.getVert i.val) (p.getVert (i + 1).val) := by
    intro i
    by_cases hi : i.val + 1 < k + 3
    · rw [Fin.val_add_one_of_lt' hi]
      exact p.adj_getVert_succ (by omega)
    · have hi' : i.val = k + 2 := by omega
      have hlast : i = Fin.last (k + 2) := Fin.ext hi'
      rw [hlast, Fin.last_add_one, Fin.val_zero, p.getVert_zero]
      have := p.adj_getVert_succ (i := k + 2) (by omega)
      rwa [show k + 2 + 1 = p.length by omega, p.getVert_length] at this
  have hxs_inj : Function.Injective xs := by
    intro i j hij
    have := hp.getVert_injOn' (show i.val ∈ Set.Iio p.length by simp; omega)
      (show j.val ∈ Set.Iio p.length by simp; omega) (Subtype.val_injective hij)
    exact Fin.ext this
  have hes : ∀ i : Fin (k + 3), ∃ l ∈ E,
      (Λ.nbr l).filter (fun v => c l v ≠ 0) = {xs i, xs (i + 1)} := fun i => (hadj i).2
  choose es hesE hesAS using hes
  have hxs_ne : ∀ i : Fin (k + 3), xs i ≠ xs (i + 1) := by
    intro i h
    have := hxs_inj h
    have h2 : (1 : Fin (k + 3)) ≠ 0 := by
      intro h1
      have := congrArg Fin.val h1
      simp at this
    exact h2 (add_eq_left.1 this.symm)
  have hes_inj : Function.Injective es := by
    intro i j hij
    have h := hesAS i
    rw [hij, hesAS j] at h
    rcases pair_eq_pair_cases h with ⟨h1, _⟩ | ⟨h1, h2⟩ | ⟨h1, _⟩
    · exact (hxs_inj h1).symm
    · have e1 := hxs_inj h1
      have e2 := hxs_inj h2
      exfalso
      have h3 : i + (1 + 1) = i := by rw [← add_assoc, ← e1]; exact e2
      have h4 : (1 + 1 : Fin (k + 3)) = 0 := add_eq_left.1 h3
      have := congrArg Fin.val h4
      rw [Fin.val_add, Fin.val_one', Fin.val_zero, Nat.one_mod_eq_one.2 (by omega),
        Nat.mod_eq_of_lt (by omega)] at this
      omega
    · exact absurd h1 (hxs_ne j)
  have hact_es : ∀ i : Fin (k + 3), xs i ∈ Λ.nbr (es i) ∧ c (es i) (xs i) ≠ 0 := by
    intro i
    have : xs i ∈ (Λ.nbr (es i)).filter (fun v => c (es i) v ≠ 0) := by rw [hesAS i]; simp
    simpa using this
  have hact_es' : ∀ i : Fin (k + 3), xs i ∈ Λ.nbr (es (i - 1)) ∧ c (es (i - 1)) (xs i) ≠ 0 := by
    intro i
    have : xs i ∈ (Λ.nbr (es (i - 1))).filter (fun v => c (es (i - 1)) v ≠ 0) := by
      rw [hesAS (i - 1)]; simp
    simpa using this
  have hne_es : ∀ i : Fin (k + 3), es (i - 1) ≠ es i := by
    intro i h
    have := hes_inj h
    have h2 : (1 : Fin (k + 3)) ≠ 0 := by
      intro h1
      have := congrArg Fin.val h1
      simp at this
    exact h2 (by simpa using (sub_eq_self.1 this))
  have hdeg2 : ∀ i : Fin (k + 3), 2 ≤ ldeg Λ c E (xs i) := by
    intro i
    unfold ldeg
    have : ({es (i - 1), es i} : Finset Λ.L) ⊆
        E.filter (fun m => xs i ∈ Λ.nbr m ∧ c m (xs i) ≠ 0) := by
      intro m hm
      simp only [mem_insert, mem_singleton] at hm
      rcases hm with rfl | rfl
      · exact mem_filter.2 ⟨hesE _, hact_es' i⟩
      · exact mem_filter.2 ⟨hesE _, hact_es i⟩
    calc 2 = ({es (i - 1), es i} : Finset Λ.L).card := (card_pair (hne_es i)).symm
      _ ≤ _ := card_le_card this
  have hxsS : ∀ i : Fin (k + 3), xs i ∈ S := fun i => (p.getVert i.val).2
  have hgs : ∀ i : Fin (k + 3), ∃ g, g ≠ es (i - 1) ∧ g ≠ es i ∧
      univ.filter (fun l => xs i ∈ Λ.nbr l ∧ c l (xs i) ≠ 0) = {es (i - 1), es i, g} := by
    intro i
    set F := univ.filter (fun l => xs i ∈ Λ.nbr l ∧ c l (xs i) ≠ 0) with hF
    have hF3 : F.card = 3 := htri _ (hxsS i) (hdeg2 i)
    have h1 : es (i - 1) ∈ F := mem_filter.2 ⟨mem_univ _, hact_es' i⟩
    have h2 : es i ∈ F := mem_filter.2 ⟨mem_univ _, hact_es i⟩
    have h2' : es i ∈ F.erase (es (i - 1)) := mem_erase.2 ⟨(hne_es i).symm, h2⟩
    have hc1 : ((F.erase (es (i - 1))).erase (es i)).card = 1 := by
      rw [card_erase_of_mem h2', card_erase_of_mem h1, hF3]
    obtain ⟨g, hg⟩ := card_eq_one.1 hc1
    have hgm : g ∈ (F.erase (es (i - 1))).erase (es i) := by rw [hg]; simp
    simp only [mem_erase] at hgm
    refine ⟨g, hgm.2.1, hgm.1, ?_⟩
    ext m
    simp only [mem_insert, mem_singleton]
    constructor
    · intro hm
      by_cases e1 : m = es (i - 1)
      · exact Or.inl e1
      by_cases e2 : m = es i
      · exact Or.inr (Or.inl e2)
      have : m ∈ (F.erase (es (i - 1))).erase (es i) := by simp [e1, e2, hm]
      rw [hg] at this
      exact Or.inr (Or.inr (mem_singleton.1 this))
    · rintro (rfl | rfl | rfl)
      · exact h1
      · exact h2
      · exact hgm.2.2
  choose gs hgs1 hgs2 hgsF using hgs
  refine hcf c k xs es gs hxs_inj hes_inj hesAS ?_ hgsF (fun i => ⟨hgs1 i, hgs2 i⟩)
    (fun i => hbal _ (hxsS i) (hdeg2 i)) ?_
  · intro i
    have hs := hsum _ (hesE i)
    rw [← sum_filter_ne_zero, hesAS i, sum_pair (hxs_ne i)] at hs
    exact hs
  · intro i j hij l l' hll' h1 h2 h3 h4 h5 h6 h7 h8
    exact hii _ (hxsS i) _ (hxsS j) (fun h => hij (hxs_inj h)) (hdeg2 i) (hdeg2 j) l l' hll'
      h1 h2 h3 h4 h5 h6 h7 h8

end Forest

end FaithfulUnitDistance.Sep
