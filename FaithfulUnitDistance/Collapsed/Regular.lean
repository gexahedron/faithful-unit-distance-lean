module

public import FaithfulUnitDistance.Collapsed.Flexes
public import FaithfulUnitDistance.Collapsed.Dependence
public import FaithfulUnitDistance.Collapsed.Circuit
public import FaithfulUnitDistance.Collapsed.CoreCycle
public import FaithfulUnitDistance.Anchors.Exchange

@[expose] public section

/-!
# Regularity of the collapsed configuration (Theorem 3.7 of the paper)

The proof follows the paper. Generic phases avoid the exceptional sets of Lemma 3.6
(`circuit`, applied to the label system whose labels are the elements of `T`) and make the
directions of distinct elements of `T` non-parallel (`HexWalk.generic_cross_ne`). For such phases
a non-zero dependence has, by (3.8) (`three_le_card_active`), only rigid active anchors at which
all three incidences are active; a full isolate contradicts Lemma 3.4 through Lemma 3.3 (c), and
otherwise every active label is an edge label and the active labels contain a cycle
(`exists_label_cycle`), which Lemma 3.6 excludes.

Lean remarks. The labels of the label system are the elements of `T`, numbered by
`Fin |T|` (the label type of `LabelSystem` lives in `Type`, while `V` is universe polymorphic).
-/

namespace FaithfulUnitDistance

open SimpleGraph Finset

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
  {A : Finset V}

/-- **(3.8), linear algebra.** If real multiples of pairwise non-parallel non-zero vectors cancel
and one coefficient is non-zero, then at least three coefficients are non-zero. -/
theorem three_le_card_active {ι : Type*} [DecidableEq ι] (S : Finset ι) (d : ι → ℂ) (w : ι → ℝ)
    (hd : ∀ s ∈ S, d s ≠ 0) (hpar : ∀ s ∈ S, ∀ s' ∈ S, s ≠ s' → cross (d s) (d s') ≠ 0)
    (hsum : ∑ s ∈ S, w s • d s = 0) (hne : ∃ s ∈ S, w s ≠ 0) :
    3 ≤ (S.filter (fun s => w s ≠ 0)).card := by
  have hsum' : ∑ s ∈ S.filter (fun s => w s ≠ 0), w s • d s = 0 :=
    (Finset.sum_filter_of_ne (s := S) (p := fun s => w s ≠ 0) (f := fun s => w s • d s)
      (fun s _ h hw => h (by simp [hw]))).trans hsum
  obtain ⟨s0, hs0, hw0⟩ := hne
  have hs0' : s0 ∈ S.filter (fun s => w s ≠ 0) := Finset.mem_filter.2 ⟨hs0, hw0⟩
  by_contra hlt
  push_neg at hlt
  have hpos : 0 < (S.filter (fun s => w s ≠ 0)).card := Finset.card_pos.2 ⟨s0, hs0'⟩
  have h12 : (S.filter (fun s => w s ≠ 0)).card = 1 ∨ (S.filter (fun s => w s ≠ 0)).card = 2 := by
    omega
  rcases h12 with h | h
  · obtain ⟨a, ha⟩ := Finset.card_eq_one.1 h
    rw [ha, Finset.sum_singleton] at hsum'
    have haS : a ∈ S.filter (fun s => w s ≠ 0) := by rw [ha]; exact Finset.mem_singleton_self a
    obtain ⟨haS1, haw⟩ := Finset.mem_filter.1 haS
    rcases smul_eq_zero.1 hsum' with h' | h'
    · exact haw h'
    · exact hd a haS1 h'
  · obtain ⟨a, b, hab, he⟩ := Finset.card_eq_two.1 h
    rw [he, Finset.sum_pair hab] at hsum'
    have haS : a ∈ S.filter (fun s => w s ≠ 0) := by rw [he]; simp
    have hbS : b ∈ S.filter (fun s => w s ≠ 0) := by rw [he]; simp
    obtain ⟨haS1, haw⟩ := Finset.mem_filter.1 haS
    obtain ⟨hbS1, _⟩ := Finset.mem_filter.1 hbS
    exact haw (eq_zero_of_cross_ne_zero (hpar a haS1 b hbS1 hab) hsum').1

/-- **Theorem 3.7, the argument at fixed phases.** Let the directions `u` of the elements of `T`
be non-zero and pairwise non-parallel, and let `Λ` be a label system whose labels are the elements
of `T`, with directions `D l = u (lab l)`, for which no circuit as in Lemma 3.6 exists. Then the
terminal rows are linearly independent. -/
theorem rowsIndep_of_labels (hG : IsCubicGirthFive G) (hA : IsMinimumSet G A) (u : V → ℂ)
    (hu : ∀ t ∈ Tset G A, u t ≠ 0)
    (hpar : ∀ t ∈ Tset G A, ∀ t' ∈ Tset G A, t ≠ t' → cross (u t) (u t') ≠ 0)
    (Λ : LabelSystem V Empty) (lab : Λ.L → V) (hlab_mem : ∀ l, lab l ∈ Tset G A)
    (hlab_inj : Function.Injective lab) (hlab_surj : ∀ t ∈ Tset G A, ∃ l, lab l = t)
    (hnbr : ∀ l, Λ.nbr l = N G A (lab l)) (D : Λ.L → ℂ) (hD : ∀ l, D l = u (lab l))
    (hcirc : ∀ (c : Λ.L → V → ℝ) (k : ℕ) (xs : Fin (k + 3) → V) (es gs : Fin (k + 3) → Λ.L),
        Function.Injective xs → Function.Injective es →
        (∀ i, (Λ.nbr (es i)).filter (fun a => c (es i) a ≠ 0) = {xs i, xs (i + 1)}) →
        (∀ i, c (es i) (xs i) + c (es i) (xs (i + 1)) = 0) →
        (∀ i, univ.filter (fun l => xs i ∈ Λ.nbr l ∧ c l (xs i) ≠ 0) =
          {es (i - 1), es i, gs i}) →
        (∀ i, gs i ≠ es (i - 1) ∧ gs i ≠ es i) →
        (∀ i, ∑ l ∈ univ.filter (fun l => xs i ∈ Λ.nbr l), c l (xs i) • D l = 0) →
        (∀ i j, i ≠ j → ∀ l l', l ≠ l' →
          xs i ∈ Λ.nbr l → xs i ∈ Λ.nbr l' → xs j ∈ Λ.nbr l → xs j ∈ Λ.nbr l' →
          c l (xs i) ≠ 0 → c l' (xs i) ≠ 0 → c l (xs j) ≠ 0 → c l' (xs j) ≠ 0 → False) →
        False) :
    RowsIndep G A u (Tset G A) := by
  classical
  intro c hc
  by_contra hne
  push_neg at hne
  obtain ⟨t0, ht0, a0, ha0, hc0⟩ := hne
  have hNsub : ∀ t a, a ∈ N G A t → G.Adj t a ∧ a ∈ A := fun t a h => mem_N_iff.1 h
  have hdeg3 : ∀ x, (G.neighborFinset x).card = 3 := fun x => by
    rw [SimpleGraph.card_neighborFinset_eq_degree]; exact hG.cubic x
  -- (3.8): an active anchor is rigid and all its incidences are active
  have htri : ∀ x, (∃ t ∈ Tset G A, x ∈ N G A t ∧ c t x ≠ 0) →
      ∀ w, G.Adj x w → w ∈ Tset G A ∧ x ∈ N G A w ∧ c w x ≠ 0 := by
    rintro x ⟨t, ht, hxt, hcx⟩
    have hxA : x ∈ A := (hNsub t x hxt).2
    have h3 := three_le_card_active ((Tset G A).filter (fun t => x ∈ N G A t)) u
      (fun t => c t x) (fun t hs => hu t (Finset.mem_filter.1 hs).1)
      (fun s hs s' hs' hss => hpar s (Finset.mem_filter.1 hs).1 s' (Finset.mem_filter.1 hs').1 hss)
      (hc.2 x hxA) ⟨t, Finset.mem_filter.2 ⟨ht, hxt⟩, hcx⟩
    have hsub : ((Tset G A).filter (fun t => x ∈ N G A t)).filter (fun t => c t x ≠ 0) ⊆
        G.neighborFinset x := by
      intro s hs
      have := (Finset.mem_filter.1 (Finset.mem_filter.1 hs).1).2
      exact (SimpleGraph.mem_neighborFinset _ _ _).2 (hNsub s x this).1.symm
    have heq := Finset.eq_of_subset_of_card_le hsub (by rw [hdeg3]; exact h3)
    intro w hw
    have hw' : w ∈ ((Tset G A).filter (fun t => x ∈ N G A t)).filter (fun t => c t x ≠ 0) := by
      rw [heq]; exact (SimpleGraph.mem_neighborFinset _ _ _).2 hw
    obtain ⟨hwS, hcw⟩ := Finset.mem_filter.1 hw'
    obtain ⟨hwT, hxw⟩ := Finset.mem_filter.1 hwS
    exact ⟨hwT, hxw, hcw⟩
  have hrigid : ∀ x, (∃ t ∈ Tset G A, x ∈ N G A t ∧ c t x ≠ 0) → IsRigid G A x := by
    intro x hx
    have hxA : x ∈ A := by
      obtain ⟨t, _, hxt, _⟩ := hx
      exact (hNsub t x hxt).2
    exact ⟨hxA, fun w hw => (Finset.mem_filter.1 (htri x hx w hw).1).2⟩
  by_cases hfull : ∃ t ∈ Tset G A, IsIsolate G A t ∧ ∀ a ∈ N G A t, c t a ≠ 0
  · -- a full isolate: Lemma 3.3 (c) gives a source, and Lemma 3.4 gives a stop
    obtain ⟨t, ht, hiso, hall⟩ := hfull
    have hrig : ∀ a ∈ N G A t, IsRigid G A a := fun a ha => hrigid a ⟨t, ht, ha, hall a ha⟩
    obtain ⟨r, hr⟩ : (N G A t).Nonempty :=
      Finset.card_pos.1 (by rw [card_N_of_isIsolate hG hiso]; norm_num)
    obtain ⟨v, hv, hsrc⟩ := locks_c hG hA hiso hr (fun a ha _ => hrig a ha)
      (Finset.card_le_one.2 (fun w hw _ _ => by
        obtain ⟨hw1, hw2⟩ := Finset.mem_filter.1 hw
        have h1 := ((hrig r hr).2 w ((SimpleGraph.mem_neighborFinset _ _ _).1 hw1)).2
        have h2 := hw2.2
        exact absurd h2 (by omega)))
    let I : V → V → Prop := fun t a => c t a ≠ 0
    have hreach : ∀ w, PropReach G A I {v} w → ∃ t' ∈ Tset G A, w ∈ N G A t' ∧ c t' w ≠ 0 := by
      intro w hw
      induction hw with
      | base h =>
        rw [Set.mem_singleton_iff] at h
        subst h
        exact ⟨t, ht, hv, hall _ hv⟩
      | step _ hout hwN _ _ _ hIw _ =>
        exact ⟨_, Finset.mem_filter.2 ⟨Finset.mem_univ _, hout.2.1.1, hout.2.1.2.le⟩, hwN, hIw⟩
    have hnostop : {p : V × V | IsStop G A I {v} p.1 p.2} = ∅ := by
      ext ⟨t', w⟩
      simp only [Set.mem_setOf_eq, Set.mem_empty_iff_false, iff_false]
      rintro ⟨hw, hout, w', hw'N, hw'ne, hbad⟩
      obtain ⟨ht'T, hwN, hcw⟩ := htri w (hreach w hw) t' hout.1
      have hcard := card_N_of_isTerminal hG hout.2.1
      have hpair : N G A t' = {w, w'} := by
        symm
        apply Finset.eq_of_subset_of_card_le
        · intro z hz
          simp only [Finset.mem_insert, Finset.mem_singleton] at hz
          rcases hz with rfl | rfl
          · exact hwN
          · exact hw'N
        · simp [hcard, Finset.card_pair (Ne.symm hw'ne)]
      have hrow := hc.1 t' ht'T
      rw [hpair, Finset.sum_pair (Ne.symm hw'ne)] at hrow
      have hcw' : c t' w' ≠ 0 := by
        intro h; rw [h, add_zero] at hrow; exact hcw hrow
      have hrw' : IsRigid G A w' := hrigid w' ⟨t', ht'T, hw'N, hcw'⟩
      rcases hbad with h | h | h
      · exact h hrw'
      · exact h hcw
      · exact h hcw'
    have := propagation_card_sources hG hA I (R₀ := {v})
      (fun w hw => by rw [Set.mem_singleton_iff] at hw; subst hw; exact hsrc)
    rw [hnostop, Set.ncard_empty, Set.ncard_singleton] at this
    omega
  · -- every active label is an edge label
    push_neg at hfull
    have hedge : ∀ t ∈ Tset G A, ∀ a ∈ N G A t, c t a ≠ 0 →
        ((N G A t).filter (fun b => c t b ≠ 0)).card = 2 := by
      intro t ht a ha hca
      have hsum : ∑ b ∈ (N G A t).filter (fun b => c t b ≠ 0), c t b = 0 := by
        rw [Finset.sum_filter_ne_zero]; exact hc.1 t ht
      have hle : ((N G A t).filter (fun b => c t b ≠ 0)).card ≤ (N G A t).card :=
        Finset.card_filter_le _ _
      have hdegt := card_N_add_degree hG (Finset.mem_filter.1 ht).2.1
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
        have hiso : IsIsolate G A t := ⟨(Finset.mem_filter.1 ht).2.1, by omega⟩
        obtain ⟨b, hb, hcb⟩ := hfull t ht hiso
        have : b ∈ (N G A t).filter (fun b => c t b ≠ 0) := by rw [heq]; exact hb
        exact (Finset.mem_filter.1 this).2 hcb
      have hpos : 0 < ((N G A t).filter (fun b => c t b ≠ 0)).card :=
        Finset.card_pos.2 ⟨a, hmemS⟩
      omega
    -- the graph of the edge labels: a cycle
    have hcardL : ∀ l a, a ∈ (N G A (lab l)).filter (fun b => c (lab l) b ≠ 0) →
        ((N G A (lab l)).filter (fun b => c (lab l) b ≠ 0)).card = 2 := by
      intro l a ha
      obtain ⟨ha1, ha2⟩ := Finset.mem_filter.1 ha
      exact hedge _ (hlab_mem l) a ha1 ha2
    have hdegL : ∀ l a, a ∈ (N G A (lab l)).filter (fun b => c (lab l) b ≠ 0) →
        ∃ l', l' ≠ l ∧ a ∈ (N G A (lab l')).filter (fun b => c (lab l') b ≠ 0) := by
      intro l a ha
      obtain ⟨ha1, ha2⟩ := Finset.mem_filter.1 ha
      obtain ⟨w, hw, hwne⟩ := Finset.exists_mem_ne
        (by rw [hdeg3]; norm_num : 1 < (G.neighborFinset a).card) (lab l)
      obtain ⟨hwT, haw, hcw⟩ :=
        htri a ⟨lab l, hlab_mem l, ha1, ha2⟩ w ((SimpleGraph.mem_neighborFinset _ _ _).1 hw)
      obtain ⟨l', hl'⟩ := hlab_surj w hwT
      refine ⟨l', fun h => hwne (by rw [← hl', h]), ?_⟩
      rw [hl']
      exact Finset.mem_filter.2 ⟨haw, hcw⟩
    have hinter : ∀ l l' a b, l ≠ l' → a ≠ b → a ∈ N G A (lab l) → b ∈ N G A (lab l) →
        a ∈ N G A (lab l') → b ∈ N G A (lab l') → False := by
      intro l l' a b hll hab ha hb ha' hb'
      have hne : lab l ≠ lab l' := fun h => hll (hlab_inj h)
      have h1 := card_N_inter_le_one (A := A) hG hne
      have hsub : ({a, b} : Finset V) ⊆ N G A (lab l) ∩ N G A (lab l') := by
        intro z hz
        simp only [Finset.mem_insert, Finset.mem_singleton] at hz
        rcases hz with rfl | rfl
        · exact Finset.mem_inter.2 ⟨ha, ha'⟩
        · exact Finset.mem_inter.2 ⟨hb, hb'⟩
      have := Finset.card_le_card hsub
      rw [Finset.card_pair hab] at this
      omega
    have hsimpleL : ∀ l l' a b, a ≠ b → a ∈ (N G A (lab l)).filter (fun b => c (lab l) b ≠ 0) →
        b ∈ (N G A (lab l)).filter (fun b => c (lab l) b ≠ 0) →
        a ∈ (N G A (lab l')).filter (fun b => c (lab l') b ≠ 0) →
        b ∈ (N G A (lab l')).filter (fun b => c (lab l') b ≠ 0) → l = l' := by
      intro l l' a b hab ha hb ha' hb'
      by_contra hll
      exact hinter l l' a b hll hab (Finset.mem_filter.1 ha).1 (Finset.mem_filter.1 hb).1
        (Finset.mem_filter.1 ha').1 (Finset.mem_filter.1 hb').1
    obtain ⟨l0, hl0⟩ := hlab_surj t0 ht0
    have h0 : a0 ∈ (N G A (lab l0)).filter (fun b => c (lab l0) b ≠ 0) := by
      rw [hl0]; exact Finset.mem_filter.2 ⟨ha0, hc0⟩
    obtain ⟨k, xs, es, hxs, hes, hcyc⟩ := exists_label_cycle
      (fun l => (N G A (lab l)).filter (fun b => c (lab l) b ≠ 0)) hcardL hdegL hsimpleL h0
    have hcyc' : ∀ i, (N G A (lab (es i))).filter (fun b => c (lab (es i)) b ≠ 0) =
        {xs i, xs (i + 1)} := hcyc
    have hactx : ∀ i, ∃ t ∈ Tset G A, xs i ∈ N G A t ∧ c t (xs i) ≠ 0 := by
      intro i
      have : xs i ∈ (N G A (lab (es i))).filter (fun b => c (lab (es i)) b ≠ 0) := by
        rw [hcyc' i]; simp
      exact ⟨lab (es i), hlab_mem _, (Finset.mem_filter.1 this).1, (Finset.mem_filter.1 this).2⟩
    -- exactly three active labels at each anchor of the cycle
    have hcard3 : ∀ i,
        (univ.filter (fun l => xs i ∈ Λ.nbr l ∧ c (lab l) (xs i) ≠ 0)).card = 3 := by
      intro i
      rw [← hdeg3 (xs i)]
      apply Finset.card_nbij lab
      · intro l hl
        have hl' := (Finset.mem_filter.1 (Finset.mem_coe.1 hl)).2
        rw [hnbr] at hl'
        exact Finset.mem_coe.2 ((SimpleGraph.mem_neighborFinset _ _ _).2 (hNsub _ _ hl'.1).1.symm)
      · intro l _ l' _ h
        exact hlab_inj h
      · intro w hw
        obtain ⟨hwT, hxw, hcw⟩ := htri (xs i) (hactx i) w
          ((SimpleGraph.mem_neighborFinset _ _ _).1 (Finset.mem_coe.1 hw))
        obtain ⟨l, hl⟩ := hlab_surj w hwT
        refine ⟨l, Finset.mem_coe.2 (Finset.mem_filter.2 ⟨Finset.mem_univ _, ?_⟩), hl⟩
        rw [hnbr, hl]
        exact ⟨hxw, hcw⟩
    have hmem1 : ∀ i,
        es (i - 1) ∈ univ.filter (fun l => xs i ∈ Λ.nbr l ∧ c (lab l) (xs i) ≠ 0) := by
      intro i
      have : xs i ∈ (N G A (lab (es (i - 1)))).filter (fun b => c (lab (es (i - 1))) b ≠ 0) := by
        rw [hcyc' (i - 1), sub_add_cancel]; simp
      rw [Finset.mem_filter, hnbr]
      exact ⟨Finset.mem_univ _, (Finset.mem_filter.1 this).1, (Finset.mem_filter.1 this).2⟩
    have hmem2 : ∀ i,
        es i ∈ univ.filter (fun l => xs i ∈ Λ.nbr l ∧ c (lab l) (xs i) ≠ 0) := by
      intro i
      have : xs i ∈ (N G A (lab (es i))).filter (fun b => c (lab (es i)) b ≠ 0) := by
        rw [hcyc' i]; simp
      rw [Finset.mem_filter, hnbr]
      exact ⟨Finset.mem_univ _, (Finset.mem_filter.1 this).1, (Finset.mem_filter.1 this).2⟩
    have hgs : ∀ i, ∃ g, g ≠ es (i - 1) ∧ g ≠ es i ∧
        univ.filter (fun l => xs i ∈ Λ.nbr l ∧ c (lab l) (xs i) ≠ 0) = {es (i - 1), es i, g} :=
      fun i => exists_eq_triple (hcard3 i) (hmem1 i) (hmem2 i)
        (fun h => fin_sub_one_ne i (hes h))
    choose gs hgs1 hgs2 hgs3 using hgs
    -- Lemma 3.6 excludes the cycle
    refine hcirc (fun l a => c (lab l) a) k xs es gs hxs hes ?_ ?_ ?_ ?_ ?_ ?_
    · intro i
      rw [hnbr]
      exact hcyc' i
    · intro i
      have hrow := hc.1 _ (hlab_mem (es i))
      rw [← Finset.sum_filter_ne_zero, hcyc' i,
        Finset.sum_pair (hxs.ne (fin_add_one_ne i).symm)] at hrow
      exact hrow
    · exact hgs3
    · exact fun i => ⟨hgs1 i, hgs2 i⟩
    · intro i
      obtain ⟨t, _, hxt, _⟩ := hactx i
      refine Eq.trans ?_ (hc.2 (xs i) (hNsub t (xs i) hxt).2)
      apply Finset.sum_nbij lab
      · intro l hl
        have := (Finset.mem_filter.1 hl).2
        rw [hnbr] at this
        exact Finset.mem_filter.2 ⟨hlab_mem l, this⟩
      · intro l _ l' _ h
        exact hlab_inj h
      · intro t ht
        obtain ⟨ht1, ht2⟩ := Finset.mem_filter.1 (Finset.mem_coe.1 ht)
        obtain ⟨l, hl⟩ := hlab_surj t ht1
        refine ⟨l, Finset.mem_coe.2 (Finset.mem_filter.2 ⟨Finset.mem_univ _, ?_⟩), hl⟩
        rw [hnbr, hl]
        exact ht2
      · intro l _
        simp only [hD]
    · intro i j hij l l' hll' hil hil' hjl hjl' _ _ _ _
      rw [hnbr] at hil hil' hjl hjl'
      exact hinter l l' (xs i) (xs j) hll' (fun h => hij (hxs h)) hil hjl hil' hjl'

/-- **Theorem 3.7.** For generic phases the terminal rows are linearly independent. -/
theorem rowsIndep_generic (hG : IsCubicGirthFive G) (hA : IsMinimumSet G A) (W : HexWalk G A)
    (hW : W.Nonparallel) : Generic (fun φ : Phase G A => RowsIndep G A (W.dir φ) (Tset G A)) := by
  classical
  obtain ⟨lab, hlab_mem, hlab_inj, hlab_surj⟩ : ∃ lab : Fin (Tset G A).card → V,
      (∀ l, lab l ∈ Tset G A) ∧ Function.Injective lab ∧ ∀ t ∈ Tset G A, ∃ l, lab l = t :=
    ⟨fun l => ((Tset G A).equivFin.symm l).1, fun l => ((Tset G A).equivFin.symm l).2,
      fun l l' h => (Tset G A).equivFin.symm.injective (Subtype.ext h),
      fun t ht => ⟨(Tset G A).equivFin ⟨t, ht⟩, by simp⟩⟩
  let Λ : LabelSystem V Empty :=
    { L := Fin (Tset G A).card
      src := fun l => .inl (lab l)
      src_inj := fun l l' h => hlab_inj (Sum.inl_injective h)
      nbr := fun l => N G A (lab l) }
  have hT : ∀ l t, Λ.src l = .inl t → InT G A t := by
    intro l t h
    have : lab l = t := Sum.inl_injective h
    rw [← this]
    exact (Finset.mem_filter.1 (hlab_mem l)).2
  have hcirc := Generic.slice (circuit hG hA W hW Λ hT)
  refine (hcirc.and (W.generic_cross_ne hW)).mono (fun φ hφ => ?_)
  obtain ⟨y, hy⟩ := hφ.1.nonempty
  exact rowsIndep_of_labels hG hA (W.dir φ)
    (fun t ht => W.dir_ne_zero φ (Finset.mem_filter.1 ht).2.1) hφ.2 Λ lab hlab_mem hlab_inj
    hlab_surj (fun l => rfl)
    (Λ.dir W (fun C => Sum.elim φ y (.inl C)) (fun j => Sum.elim φ y (.inr j))) (fun l => rfl) hy

/-- For generic phases the rows belonging to every subset of `T` are linearly independent. -/
theorem rowsIndep_subset_generic (hG : IsCubicGirthFive G) (hA : IsMinimumSet G A)
    (W : HexWalk G A) (hW : W.Nonparallel) :
    Generic (fun φ : Phase G A => ∀ T' ⊆ Tset G A, RowsIndep G A (W.dir φ) T') :=
  (rowsIndep_generic hG hA W hW).mono (fun _ h _ hT' => h.mono hT')

/-- **Theorem 3.7.** For generic phases the collapsed configuration is regular. -/
theorem isRegular_p0_generic (hG : IsCubicGirthFive G) (hA : IsMinimumSet G A)
    (W : HexWalk G A) (hW : W.Nonparallel) :
    Generic (fun φ : Phase G A => IsRegular G (W.p0 φ)) :=
  (rowsIndep_generic hG hA W hW).mono (fun φ h => (W.isRegular_p0_iff hG hA.1 φ).2 h)

end FaithfulUnitDistance
