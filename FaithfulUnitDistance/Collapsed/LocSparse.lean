module

public import FaithfulUnitDistance.Collapsed.LocIsolate
public import Mathlib.Combinatorics.Enumerative.DoubleCounting

@[expose] public section

/-!
# Sparse sets of rigid anchors (Lemma 3.14 of the paper)

Let `X` be a set of rigid anchors each of which is adjacent to three terminals, and suppose that
no four elements of `X` form a packet. The edges of `Π` joining two elements of `X` are the
terminals `t` with `N_t ⊆ X` (`innerEdges`).

* `card_innerEdges_le`: at most `|X|` edges of `Π` join two elements of `X`;
* `innerEdges_mate`: if there are exactly `|X|` such edges and exactly one edge at `x ∈ X`
  leaves `X`, then the mate of this edge joins two elements of `X`.

The proof is the paper's: an edge joining two elements of `X` is either the entry of a relay or
crossed (Lemma 3.3(a)); every relay is the witness of at most one edge of the first kind
(`entry_unique`), and every element of `X` is on at most two crossed edges (otherwise four
elements of `X` form a packet, `card_crossed_le_two`); the crossed edges are counted twice over
their two ends (double counting).

In the paper the hypothesis reads "no four elements of `X` form a packet whose sites are
terminals"; all sites of a packet contained in `X` are neighbours of elements of `X`, hence
terminals, so this is the hypothesis `hnp` below.
-/

namespace FaithfulUnitDistance

open SimpleGraph Finset

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
  {A : Finset V}

variable (G A) in
/-- The edges of `Π` joining two elements of `X`. -/
noncomputable def innerEdges (X : Finset V) : Finset V :=
  by classical exact Finset.univ.filter fun t => IsTerminal G A t ∧ N G A t ⊆ X

theorem mem_innerEdges {X : Finset V} {t : V} :
    t ∈ innerEdges G A X ↔ IsTerminal G A t ∧ N G A t ⊆ X := by
  classical
  unfold innerEdges
  rw [Finset.mem_filter]
  exact ⟨fun h => h.2, fun h => ⟨Finset.mem_univ _, h⟩⟩

variable (G A) in
/-- A crossed edge: an edge joining two elements of `X` that is the entry of no relay. -/
def IsCrossed (X : Finset V) (t : V) : Prop :=
  t ∈ innerEdges G A X ∧ ¬ ∃ x ∈ N G A t, IsEntry G A x t

/-- A terminal with a given anchor `x` has a second anchor. -/
theorem loc_exists_N_eq_pair (hG : IsCubicGirthFive G) {t x : V} (ht : IsTerminal G A t)
    (hx : x ∈ N G A t) : ∃ y, x ≠ y ∧ N G A t = {x, y} := by
  obtain ⟨a, b, hab, hN⟩ := Finset.card_eq_two.1 (card_N_of_isTerminal hG ht)
  rw [hN] at hx
  simp only [Finset.mem_insert, Finset.mem_singleton] at hx
  rcases hx with rfl | rfl
  · exact ⟨b, hab, hN⟩
  · exact ⟨a, hab.symm, by rw [hN, Finset.pair_comm]⟩

/-- A relay has only one entry. -/
theorem entry_unique (hG : IsCubicGirthFive G) {x t₁ t₂ : V} (h₁ : IsEntry G A x t₁) (h₂ : IsEntry G A x t₂) :
    t₁ = t₂ := by
  obtain ⟨⟨_, _, p, q, hp, hq, hpq⟩, ht₁, hn₁⟩ := h₁
  obtain ⟨_, ht₂, hn₂⟩ := h₂
  have hne : ∀ {t}, (¬ ∃ t', G.Adj x t' ∧ AreMates G A t t') → t ≠ p ∧ t ≠ q := by
    intro t hn
    refine ⟨fun h => hn ⟨q, hq, h ▸ hpq⟩, fun h => hn ⟨p, hp, h ▸ hpq.symm⟩⟩
  obtain ⟨h1p, h1q⟩ := hne hn₁
  obtain ⟨h2p, h2q⟩ := hne hn₂
  rcases eq_of_adj_of_three hG hp hq ht₁ hpq.2.2.1 (Ne.symm h1p) (Ne.symm h1q) ht₂ with
    h | h | h
  · exact absurd h h2p
  · exact absurd h h2q
  · exact h.symm

theorem IsCrossed.subset {X : Finset V} {t : V} (h : IsCrossed G A X t) : N G A t ⊆ X :=
  (mem_innerEdges.1 h.1).2

theorem IsCrossed.isTerminal {X : Finset V} {t : V} (h : IsCrossed G A X t) : IsTerminal G A t :=
  (mem_innerEdges.1 h.1).1

/-- Four elements of `X`, every two of which have a common neighbour, form a packet. -/
theorem mk_packet (hG : IsCubicGirthFive G) {X : Finset V}
    (hX : ∀ x ∈ X, IsRigid G A x ∧ ∀ w, G.Adj x w → IsTerminal G A w) {x y z w : V} (hx : x ∈ X) (hy : y ∈ X) (hz : z ∈ X) (hw : w ∈ X)
    (hxy : x ≠ y) (hxz : x ≠ z) (hxw : x ≠ w) (hyz : y ≠ z) (hyw : y ≠ w) (hzw : z ≠ w)
    (sxy : ∃ t, G.Adj x t ∧ G.Adj y t) (sxz : ∃ t, G.Adj x t ∧ G.Adj z t)
    (sxw : ∃ t, G.Adj x t ∧ G.Adj w t) (syz : ∃ t, G.Adj y t ∧ G.Adj z t)
    (syw : ∃ t, G.Adj y t ∧ G.Adj w t) (szw : ∃ t, G.Adj z t ∧ G.Adj w t) :
    IsPacket G A {x, y, z, w} := by
  have hQX : ({x, y, z, w} : Finset V) ⊆ X := by
    intro a ha
    simp only [Finset.mem_insert, Finset.mem_singleton] at ha
    rcases ha with rfl | rfl | rfl | rfl <;> assumption
  have hXA : ∀ a ∈ X, a ∈ A := fun a ha => (hX a ha).1.1
  refine ⟨fun a ha => hXA a (hQX ha), ?_, ?_, ?_⟩
  · rw [Finset.card_insert_of_notMem (by simp [hxy, hxz, hxw]),
      Finset.card_insert_of_notMem (by simp [hyz, hyw]), Finset.card_pair hzw]
  · intro a ha b hb hab
    simp only [Finset.mem_insert, Finset.mem_singleton] at ha hb
    have swap : ∀ {p q : V}, (∃ t, G.Adj p t ∧ G.Adj q t) → ∃ t, G.Adj q t ∧ G.Adj p t :=
      fun ⟨t, h1, h2⟩ => ⟨t, h2, h1⟩
    rcases ha with rfl | rfl | rfl | rfl <;> rcases hb with rfl | rfl | rfl | rfl <;>
      first | exact absurd rfl hab | assumption | exact swap ‹_›
  · intro a ha b hb c hc d hd t hab hcd hat hbt hct hdt
    have ht : IsTerminal G A t := (hX a (hQX ha)).2 t hat
    have hmem : ∀ p ∈ ({x, y, z, w} : Finset V), G.Adj p t → p ∈ N G A t := fun p hp hpt =>
      loc_mem_N_iff.2 ⟨hpt.symm, hXA p (hQX hp)⟩
    rw [← locN_eq_pair hG ht (hmem a ha hat) (hmem b hb hbt) hab,
      ← locN_eq_pair hG ht (hmem c hc hct) (hmem d hd hdt) hcd]

/-- The entry edges: edges joining two elements of `X` that are the entry of a relay. -/
noncomputable def entryEdges (X : Finset V) : Finset V := by
  classical exact (innerEdges G A X).filter fun t => ∃ x ∈ N G A t, IsEntry G A x t

/-- The crossed edges. -/
noncomputable def crossedEdges (X : Finset V) : Finset V := by
  classical exact (innerEdges G A X).filter fun t => ¬ ∃ x ∈ N G A t, IsEntry G A x t

theorem card_entry_add_crossed (X : Finset V) :
    (entryEdges (G := G) (A := A) X).card + (crossedEdges (G := G) (A := A) X).card =
      (innerEdges G A X).card := by
  classical
  unfold entryEdges crossedEdges
  convert Finset.card_filter_add_card_filter_not (s := innerEdges G A X)
    (fun t => ∃ x ∈ N G A t, IsEntry G A x t)

theorem mem_crossedEdges {X : Finset V} {t : V} :
    t ∈ crossedEdges (G := G) (A := A) X ↔ IsCrossed G A X t := by
  classical
  unfold crossedEdges IsCrossed
  rw [Finset.mem_filter]

theorem mem_entryEdges {X : Finset V} {t : V} :
    t ∈ entryEdges (G := G) (A := A) X ↔
      t ∈ innerEdges G A X ∧ ∃ x ∈ N G A t, IsEntry G A x t := by
  classical
  unfold entryEdges
  rw [Finset.mem_filter]

/-- The relay witnessing an entry edge. -/
noncomputable def entryWitness (t : V) : V := by
  classical exact if h : ∃ x ∈ N G A t, IsEntry G A x t then h.choose else t

theorem entryWitness_spec {t : V} (h : ∃ x ∈ N G A t, IsEntry G A x t) :
    entryWitness (G := G) (A := A) t ∈ N G A t ∧ IsEntry G A (entryWitness (G := G) (A := A) t) t := by
  classical
  unfold entryWitness
  rw [dif_pos h]
  exact h.choose_spec

/-- The relays in `X`. -/
noncomputable def relaysIn (X : Finset V) : Finset V := by
  classical exact X.filter (IsRelay G A)

/-- The elements of `X` that are not relays. -/
noncomputable def nonRelaysIn (X : Finset V) : Finset V := by
  classical exact X.filter fun x => ¬ IsRelay G A x

theorem card_relays_add (X : Finset V) :
    (relaysIn (G := G) (A := A) X).card + (nonRelaysIn (G := G) (A := A) X).card = X.card := by
  classical
  unfold relaysIn nonRelaysIn
  convert Finset.card_filter_add_card_filter_not (s := X) (IsRelay G A)

theorem entryWitness_injOn (hG : IsCubicGirthFive G) (X : Finset V) :
    Set.InjOn (entryWitness (G := G) (A := A)) (entryEdges (G := G) (A := A) X : Set V) := by
  intro t₁ h₁ t₂ h₂ heq
  have h₁' := entryWitness_spec (mem_entryEdges.1 h₁).2
  have h₂' := entryWitness_spec (mem_entryEdges.1 h₂).2
  rw [heq] at h₁'
  exact entry_unique hG h₁'.2 h₂'.2

theorem entryWitness_mapsTo (X : Finset V) :
    Set.MapsTo (entryWitness (G := G) (A := A)) (entryEdges (G := G) (A := A) X : Set V)
      (relaysIn (G := G) (A := A) X : Set V) := by
  classical
  intro t ht
  have ht' := mem_entryEdges.1 ht
  have hs := entryWitness_spec ht'.2
  unfold relaysIn
  simp only [Finset.coe_filter, Set.mem_setOf_eq]
  exact ⟨(mem_innerEdges.1 ht'.1).2 hs.1, hs.2.1⟩

/-- The number of crossed edges at an element of `X`. -/
noncomputable def crossedAt (X : Finset V) (x : V) : ℕ := by
  classical exact ((crossedEdges (G := G) (A := A) X).filter fun t => x ∈ N G A t).card

/-- Double counting of the crossed edges over their ends. -/
theorem two_mul_card_crossed (hG : IsCubicGirthFive G) (X : Finset V) :
    2 * (crossedEdges (G := G) (A := A) X).card = ∑ x ∈ X, crossedAt (G := G) (A := A) X x := by
  classical
  have h : ∑ t ∈ crossedEdges (G := G) (A := A) X, (X.filter fun x => x ∈ N G A t).card =
      ∑ x ∈ X, ((crossedEdges (G := G) (A := A) X).filter fun t => x ∈ N G A t).card :=
    Finset.sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow (fun t x => x ∈ N G A t)
  have h1 : ∀ t ∈ crossedEdges (G := G) (A := A) X, (X.filter fun x => x ∈ N G A t).card = 2 := by
    intro t ht
    have hc := mem_crossedEdges.1 ht
    rw [Finset.filter_mem_eq_inter, Finset.inter_eq_right.2 hc.subset,
      card_N_of_isTerminal hG hc.isTerminal]
  rw [Finset.sum_congr rfl h1, Finset.sum_const, smul_eq_mul, mul_comm] at h
  rw [h]
  unfold crossedAt
  rfl

theorem card_entry_le (hG : IsCubicGirthFive G) (X : Finset V) : (entryEdges (G := G) (A := A) X).card ≤
    (relaysIn (G := G) (A := A) X).card :=
  Finset.card_le_card_of_injOn _ (entryWitness_mapsTo X) (entryWitness_injOn hG X)

open scoped Classical in
theorem crossed_sum_bound (X : Finset V) :
    ∑ x ∈ X, (if IsRelay G A x then 0 else 2) = 2 * (nonRelaysIn (G := G) (A := A) X).card := by
  classical
  rw [Finset.sum_ite, Finset.sum_const_zero, zero_add, Finset.sum_const, smul_eq_mul, mul_comm]
  unfold nonRelaysIn
  rfl

section Sparse

variable (hG : IsCubicGirthFive G) (hA : IsMinimumSet G A) {X : Finset V}
  (hX : ∀ x ∈ X, IsRigid G A x ∧ ∀ w, G.Adj x w → IsTerminal G A w)
include hG hA hX

/-- The properties of a crossed edge (Lemma 3.3(a)). -/
theorem IsCrossed.props {t x y : V} (h : IsCrossed G A X t) (hxy : x ≠ y)
    (hN : N G A t = {x, y}) :
    (∀ w, G.Adj x w → w ≠ t → ∃ w', G.Adj y w' ∧ w' ≠ t ∧ AreMates G A w w') ∧
      ¬ IsRelay G A x ∧ ¬ IsRelay G A y := by
  have hxX : x ∈ X := h.subset (by rw [hN]; simp)
  have hyX : y ∈ X := h.subset (by rw [hN]; simp)
  rcases locks_a hG hA h.isTerminal hxy hN (hX x hxX).1 (hX y hyX).1 with he | ⟨_, _, h3, _, h5, h6⟩
  · exfalso
    rcases he with he | he
    · exact h.2 ⟨x, by rw [hN]; simp, he⟩
    · exact h.2 ⟨y, by rw [hN]; simp, he⟩
  · exact ⟨h3, h5, h6⟩

/-- Two crossed edges `xy`, `xz`: the mate of the third edge at `x` is `yz`. -/
theorem crossed_mate {t₁ t₂ x y z s : V} (h₁ : IsCrossed G A X t₁) (h₂ : IsCrossed G A X t₂)
    (hxy : x ≠ y) (hxz : x ≠ z) (hN₁ : N G A t₁ = {x, y}) (hN₂ : N G A t₂ = {x, z})
    (h12 : t₁ ≠ t₂) (hs : G.Adj x s) (hs₁ : s ≠ t₁) (hs₂ : s ≠ t₂) :
    y ≠ z ∧ ∃ m, AreMates G A s m ∧ N G A m = {y, z} := by
  have hyz : y ≠ z := by
    rintro rfl
    exact h12 (PiEdge.unique hG ⟨h₁.isTerminal, hxy, hN₁⟩ ⟨h₂.isTerminal, hxy, hN₂⟩)
  obtain ⟨w', hyw', -, hm'⟩ := (h₁.props hG hA hX hxy hN₁).1 s hs hs₁
  obtain ⟨w'', hzw'', -, hm''⟩ := (h₂.props hG hA hX hxz hN₂).1 s hs hs₂
  have he : w' = w'' := unique_mate hG hA.1 hm' hm''
  subst he
  have hyA : y ∈ A := (loc_mem_N_iff.1 (show y ∈ N G A t₁ by rw [hN₁]; simp)).2
  have hzA : z ∈ A := (loc_mem_N_iff.1 (show z ∈ N G A t₂ by rw [hN₂]; simp)).2
  exact ⟨hyz, w', hm', locN_eq_pair hG hm'.2.1 (loc_mem_N_iff.2 ⟨hyw'.symm, hyA⟩)
    (loc_mem_N_iff.2 ⟨hzw''.symm, hzA⟩) hyz⟩

open scoped Classical in
/-- Every element of `X` is on at most two crossed edges. -/
theorem card_crossed_le_two (hnp : ∀ Q, Q ⊆ X → ¬ IsPacket G A Q) {x : V} (hx : x ∈ X) :
    ((G.neighborFinset x).filter (IsCrossed G A X)).card ≤ 2 := by
  classical
  by_contra hc
  push Not at hc
  obtain ⟨t₁, ht₁, t₂, ht₂, t₃, ht₃, h12, h13, h23⟩ := Finset.two_lt_card.1 hc
  simp only [Finset.mem_filter, SimpleGraph.mem_neighborFinset] at ht₁ ht₂ ht₃
  have hxA : x ∈ A := (hX x hx).1.1
  obtain ⟨y₁, hxy₁, hN₁⟩ := loc_exists_N_eq_pair hG ht₁.2.isTerminal (loc_mem_N_iff.2 ⟨ht₁.1.symm, hxA⟩)
  obtain ⟨y₂, hxy₂, hN₂⟩ := loc_exists_N_eq_pair hG ht₂.2.isTerminal (loc_mem_N_iff.2 ⟨ht₂.1.symm, hxA⟩)
  obtain ⟨y₃, hxy₃, hN₃⟩ := loc_exists_N_eq_pair hG ht₃.2.isTerminal (loc_mem_N_iff.2 ⟨ht₃.1.symm, hxA⟩)
  obtain ⟨hy12, m₃, -, hm₃⟩ :=
    crossed_mate hG hA hX ht₁.2 ht₂.2 hxy₁ hxy₂ hN₁ hN₂ h12 ht₃.1 (Ne.symm h13) (Ne.symm h23)
  obtain ⟨hy13, m₂, -, hm₂⟩ :=
    crossed_mate hG hA hX ht₁.2 ht₃.2 hxy₁ hxy₃ hN₁ hN₃ h13 ht₂.1 (Ne.symm h12) h23
  obtain ⟨hy23, m₁, -, hm₁⟩ :=
    crossed_mate hG hA hX ht₂.2 ht₃.2 hxy₂ hxy₃ hN₂ hN₃ h23 ht₁.1 h12 h13
  have hmemX : ∀ {t y : V}, IsCrossed G A X t → N G A t = {x, y} → y ∈ X := fun ht hN =>
    ht.subset (by rw [hN]; simp)
  have hadj : ∀ {t a b : V}, N G A t = {a, b} → G.Adj a t ∧ G.Adj b t := by
    intro t a b hN
    exact ⟨(loc_mem_N_iff.1 (show a ∈ N G A t by rw [hN]; simp)).1.symm,
      (loc_mem_N_iff.1 (show b ∈ N G A t by rw [hN]; simp)).1.symm⟩
  refine hnp {x, y₁, y₂, y₃} ?_ ?_
  · intro a ha
    simp only [Finset.mem_insert, Finset.mem_singleton] at ha
    rcases ha with rfl | rfl | rfl | rfl
    · exact hx
    · exact hmemX ht₁.2 hN₁
    · exact hmemX ht₂.2 hN₂
    · exact hmemX ht₃.2 hN₃
  · exact mk_packet hG hX hx (hmemX ht₁.2 hN₁) (hmemX ht₂.2 hN₂) (hmemX ht₃.2 hN₃)
      hxy₁ hxy₂ hxy₃ hy12 hy13 hy23 ⟨t₁, hadj hN₁⟩ ⟨t₂, hadj hN₂⟩ ⟨t₃, hadj hN₃⟩
      ⟨m₃, hadj hm₃⟩ ⟨m₂, hadj hm₂⟩ ⟨m₁, hadj hm₁⟩

open scoped Classical in
theorem crossedAt_le (hnp : ∀ Q, Q ⊆ X → ¬ IsPacket G A Q) {x : V} (hx : x ∈ X) :
    crossedAt (G := G) (A := A) X x ≤ if IsRelay G A x then 0 else 2 := by
  classical
  unfold crossedAt
  split_ifs with hr
  · rw [Nat.le_zero, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro t ht hxt
    have hc := mem_crossedEdges.1 ht
    obtain ⟨y, hxy, hN⟩ := loc_exists_N_eq_pair hG hc.isTerminal hxt
    exact (hc.props hG hA hX hxy hN).2.1 hr
  · refine le_trans (Finset.card_le_card ?_) (card_crossed_le_two hG hA hX hnp hx)
    intro t ht
    rw [Finset.mem_filter] at ht ⊢
    exact ⟨(SimpleGraph.mem_neighborFinset _ _ _).2 (loc_mem_N_iff.1 ht.2).1.symm,
      mem_crossedEdges.1 ht.1⟩

open scoped Classical in
theorem card_crossed_le (hnp : ∀ Q, Q ⊆ X → ¬ IsPacket G A Q) :
    (crossedEdges (G := G) (A := A) X).card ≤ (nonRelaysIn (G := G) (A := A) X).card := by
  have h := two_mul_card_crossed (A := A) hG X
  have h2 : ∑ x ∈ X, crossedAt (G := G) (A := A) X x ≤
      ∑ x ∈ X, (if IsRelay G A x then 0 else 2) :=
    Finset.sum_le_sum fun x hx => crossedAt_le hG hA hX hnp hx
  rw [crossed_sum_bound, ← h] at h2
  omega

/-- **Lemma 3.14**, first assertion: at most `|X|` edges of `Π` join two elements of `X`. -/
theorem card_innerEdges_le (hnp : ∀ Q, Q ⊆ X → ¬ IsPacket G A Q) :
    (innerEdges G A X).card ≤ X.card := by
  rw [← card_entry_add_crossed (G := G) (A := A) X, ← card_relays_add (G := G) (A := A) X]
  exact Nat.add_le_add (card_entry_le (A := A) hG X) (card_crossed_le hG hA hX hnp)

open scoped Classical in
/-- **Lemma 3.14**, second assertion: if exactly `|X|` edges of `Π` join two elements of `X` and
exactly one edge `s` at `x ∈ X` leaves `X`, then the mate of `s` joins two elements of `X`. -/
theorem innerEdges_mate (hnp : ∀ Q, Q ⊆ X → ¬ IsPacket G A Q)
    (heq : (innerEdges G A X).card = X.card) {x s : V} (hx : x ∈ X) (hs : G.Adj x s)
    (hsX : ¬ N G A s ⊆ X) (hone : ∀ s', G.Adj x s' → ¬ N G A s' ⊆ X → s' = s) {s' : V}
    (hm : AreMates G A s s') : N G A s' ⊆ X := by
  classical
  have hE := card_entry_le (A := A) hG X
  have hC := card_crossed_le hG hA hX hnp
  have hsum1 := card_entry_add_crossed (G := G) (A := A) X
  have hsum2 := card_relays_add (G := G) (A := A) X
  have hE' : (entryEdges (G := G) (A := A) X).card = (relaysIn (G := G) (A := A) X).card := by
    omega
  have hC' : (crossedEdges (G := G) (A := A) X).card =
      (nonRelaysIn (G := G) (A := A) X).card := by omega
  by_cases hr : IsRelay G A x
  · -- the entry of the relay `x` joins two elements of `X`
    have hxR : x ∈ relaysIn (G := G) (A := A) X := by
      unfold relaysIn; exact Finset.mem_filter.2 ⟨hx, hr⟩
    obtain ⟨t₀, ht₀, hxt₀⟩ := Finset.surj_on_of_inj_on_of_card_le
      (s := entryEdges (G := G) (A := A) X) (t := relaysIn (G := G) (A := A) X)
      (fun t _ => entryWitness (G := G) (A := A) t)
      (fun t ht => entryWitness_mapsTo X ht)
      (fun t₁ t₂ h₁ h₂ h => entryWitness_injOn hG X h₁ h₂ h) hE'.ge x hxR
    have hspec := entryWitness_spec (mem_entryEdges.1 ht₀).2
    rw [← hxt₀] at hspec
    have ht₀X : N G A t₀ ⊆ X := (mem_innerEdges.1 (mem_entryEdges.1 ht₀).1).2
    obtain ⟨⟨_, _, p, q, hp, hq, hpq⟩, ht₀adj, hn⟩ := hspec.2
    have hp0 : t₀ ≠ p := fun h => hn ⟨q, hq, h ▸ hpq⟩
    have hq0 : t₀ ≠ q := fun h => hn ⟨p, hp, h ▸ hpq.symm⟩
    have hs0 : s ≠ t₀ := fun h => hsX (h ▸ ht₀X)
    rcases eq_of_adj_of_three hG hp hq ht₀adj hpq.2.2.1 (Ne.symm hp0) (Ne.symm hq0) hs with
      h | h | h
    · subst h
      have : s' = q := unique_mate hG hA.1 hm hpq
      subst this
      by_contra hc
      exact hpq.2.2.1 (hone s' hq hc).symm
    · subst h
      have : s' = p := unique_mate hG hA.1 hm hpq.symm
      subst this
      by_contra hc
      exact hpq.2.2.1 (hone s' hp hc)
    · exact absurd h hs0
  · -- `x` is on two crossed edges
    have hsum : ∑ x ∈ X, crossedAt (G := G) (A := A) X x =
        ∑ x ∈ X, (if IsRelay G A x then 0 else 2) := by
      rw [crossed_sum_bound, ← two_mul_card_crossed (A := A) hG X, hC']
    have h2 := (Finset.sum_eq_sum_iff_of_le fun x hx => crossedAt_le hG hA hX hnp hx).1 hsum x hx
    rw [if_neg hr] at h2
    unfold crossedAt at h2
    obtain ⟨t₁, t₂, h12, hT⟩ := Finset.card_eq_two.1 h2
    have ht₁ : t₁ ∈ (crossedEdges (G := G) (A := A) X).filter fun t => x ∈ N G A t := by
      rw [hT]; simp
    have ht₂ : t₂ ∈ (crossedEdges (G := G) (A := A) X).filter fun t => x ∈ N G A t := by
      rw [hT]; simp
    rw [Finset.mem_filter, mem_crossedEdges] at ht₁ ht₂
    obtain ⟨y, hxy, hN₁⟩ := loc_exists_N_eq_pair hG ht₁.1.isTerminal ht₁.2
    obtain ⟨z, hxz, hN₂⟩ := loc_exists_N_eq_pair hG ht₂.1.isTerminal ht₂.2
    have hs₁ : s ≠ t₁ := fun h => hsX (h ▸ ht₁.1.subset)
    have hs₂ : s ≠ t₂ := fun h => hsX (h ▸ ht₂.1.subset)
    obtain ⟨-, m, hm', hNm⟩ :=
      crossed_mate hG hA hX ht₁.1 ht₂.1 hxy hxz hN₁ hN₂ h12 hs hs₁ hs₂
    have : s' = m := unique_mate hG hA.1 hm hm'
    subst this
    rw [hNm]
    intro a ha
    simp only [Finset.mem_insert, Finset.mem_singleton] at ha
    rcases ha with rfl | rfl
    · exact ht₁.1.subset (by rw [hN₁]; simp)
    · exact ht₂.1.subset (by rw [hN₂]; simp)

end Sparse

end FaithfulUnitDistance
