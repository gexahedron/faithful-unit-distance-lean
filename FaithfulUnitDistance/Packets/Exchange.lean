module

public import FaithfulUnitDistance.Packets.Minimality
public import FaithfulUnitDistance.Anchors.Existence

@[expose] public section

/-!
# Removing the terminal packets (Theorem 4.2 of the paper)

**Theorem 4.2.** Let `G` be a connected simple cubic graph of girth at least five that is
isomorphic neither to the Petersen graph nor to the Heawood graph. Then the minimum set `A` can be
chosen so that it has no terminal packet. (Contract: `exists_minimumSet_noTerminalPacket`; this is
the paper's statement. Lemma 4.1 is in `FaithfulUnitDistance.Packets.Minimality`.)

The proof follows the paper. Among all minimum sets choose `A` with the smallest number of
terminal packets (`terminalPackets G A`, counted with `Set.ncard`) and suppose that
`C = {a, b, c, d}` is a terminal packet.

* `exchange_retain`: the exchange retaining `d`. With `x = t_ab`, `y = t_ac`, `z = t_bc`, the set
  `A' = (A \ {a, b, c}) ∪ {x, y, z}` is again a minimum set. A terminal packet of `A'` avoiding
  `x, y, z` is a terminal packet of `A` other than `C`; a packet of `A'` containing one of
  `x, y, z` is `{x, y, z, j}` with an anchor `j` adjacent to the path neighbours `s_ab, s_ac, s_bc`
  of `x, y, z`. By the choice of `A` the second case occurs. So the conclusion of
  `exchange_retain` is the paper's `f_ab = f_ac = f_bc`, in the form: *some anchor `j ∉ {a, b, c}`
  is adjacent to `s_ab`, `s_ac` and `s_bc`*.
* `isPetersen_or_isHeawood_of_isTerminalPacket`: the closed cases. If the path of `t_ab` has length
  one, all three paths have length one and `G` is the Petersen graph; otherwise all three have
  length two, with middle vertices `s₁, s₂, s₃` and a common anchor `e`, and `G` is the Heawood
  graph.

## Deviations from the paper

* The lengths of the three paths are not used as such: "the path of `t_ij` has length one" is
  `s_ij = t_kl`, where `s_ij` is the unique neighbour of `t_ij` in `G - A`; "length at least two"
  means that `s_ij` is an inner site (`hinner` in the proof), and "length two" is
  `s_ab = s_cd` etc.
* Only three of the four exchanges (retaining `d`, `c`, `b`) are needed.
* The identification with the Petersen graph uses the paper's map `i ↦ {i, 5}`,
  `t_ij ↦ {1, 2, 3, 4} \ {i, j}` (with `Fin 5` labels `0, …, 4`; `petersenEnum`). For the
  Heawood graph the paper uses the uniqueness of the Fano plane; instead we write down an
  explicit isomorphism to Mathlib's labelling of `SimpleGraph.heawoodGraph` (Hamiltonian cycle
  `0, 1, …, 13` and chords `i ~ i + 5` for even `i`): the vertices
  `a, t_ab, b, t_bc, c, t_ac, s₂, t_bd, d, t_cd, s₁, e, s₃, t_ad` get the labels `0, …, 13`.
  In both cases an injective homomorphism from the cubic model graph into the connected cubic
  graph `G` is an isomorphism (`nonempty_iso_of_injective_hom`).
-/

set_option linter.unusedSectionVars false

namespace FaithfulUnitDistance

open SimpleGraph Finset

/-! ## The model graphs -/

/-- The vertices of the Petersen graph in the order `a, b, c, d, t_ab, t_ac, t_ad, t_bc, t_bd,
t_cd` of the proof of Theorem 4.2: the corner `i` is `{i, 4}` and the site `t_ij` is the
complement of `{i, j}` in `{0, 1, 2, 3}`. -/
def petersenEnum : Fin 10 → PetersenVertex :=
  ![⟨{0, 4}, by decide⟩, ⟨{1, 4}, by decide⟩, ⟨{2, 4}, by decide⟩, ⟨{3, 4}, by decide⟩,
    ⟨{2, 3}, by decide⟩, ⟨{1, 3}, by decide⟩, ⟨{1, 2}, by decide⟩, ⟨{0, 3}, by decide⟩,
    ⟨{0, 2}, by decide⟩, ⟨{0, 1}, by decide⟩]

theorem petersenEnum_bijective : Function.Bijective petersenEnum := by decide

/-- The Petersen graph on `Fin 10`, transported along `petersenEnum`. -/
def petersenFin : SimpleGraph (Fin 10) := petersenGraph.comap petersenEnum

instance : DecidableRel petersenFin.Adj :=
  inferInstanceAs (DecidableRel fun a b => petersenGraph.Adj (petersenEnum a) (petersenEnum b))

/-- `petersenFin` is the Petersen graph. -/
noncomputable def petersenFinIso : petersenFin ≃g petersenGraph :=
  { toEquiv := Equiv.ofBijective _ petersenEnum_bijective
    map_rel_iff' := Iff.rfl }

theorem petersenFin_degree (i : Fin 10) : petersenFin.degree i = 3 := by
  revert i; decide

/-- The edges of `petersenFin`. -/
def petersenEdges : List (Fin 10 × Fin 10) :=
  [(0, 4), (0, 5), (0, 6), (1, 4), (1, 7), (1, 8), (2, 5), (2, 7), (2, 9), (3, 6), (3, 8), (3, 9),
    (4, 9), (5, 8), (6, 7)]

theorem petersenFin_adj : ∀ i j : Fin 10, petersenFin.Adj i j →
    (i, j) ∈ petersenEdges ∨ (j, i) ∈ petersenEdges := by
  decide

/-- The edges of Mathlib's Heawood graph. -/
def heawoodEdges : List (Fin 14 × Fin 14) :=
  [(0, 1), (1, 2), (2, 3), (3, 4), (4, 5), (5, 6), (6, 7), (7, 8), (8, 9), (9, 10), (10, 11),
    (11, 12), (12, 13), (13, 0), (0, 5), (2, 7), (4, 9), (6, 11), (8, 13), (10, 1), (12, 3)]

theorem heawoodGraph_adj : ∀ i j : Fin 14, SimpleGraph.heawoodGraph.Adj i j →
    (i, j) ∈ heawoodEdges ∨ (j, i) ∈ heawoodEdges := by
  decide

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
  {A : Finset V}

variable (G) in
/-- The set of terminal packets of `A`. -/
def terminalPackets (A : Finset V) : Set (Finset V) := {Q | IsTerminalPacket G A Q}

/-- Let `Q ⊆ {a, b, c, d}` be a packet, `x` the site of `{a, b}` and `y` the site of `{a, c}`.
Every neighbour of the corner `a` is `x`, `y`, or adjacent to `d`. -/
theorem IsPacket.adj_corner (hG : IsCubicGirthFive G) {B Q : Finset V} (hQp : IsPacket G B Q)
    {a b c d x y w : V} (haQ : a ∈ Q) (hQm : ∀ k ∈ Q, k = a ∨ k = b ∨ k = c ∨ k = d)
    (hab : a ≠ b) (hac : a ≠ c) (hax : G.Adj a x) (hbx : G.Adj b x) (hay : G.Adj a y)
    (hcy : G.Adj c y) (hw : G.Adj a w) : w = x ∨ w = y ∨ G.Adj d w := by
  obtain ⟨k, hk, hka, hkw⟩ := hQp.exists_corner_of_adj hG haQ hw
  rcases hQm k hk with h | h | h | h
  · exact absurd h hka
  · rw [h] at hkw; exact Or.inl (hG.common_neighbour_unique hab hw hkw hax hbx)
  · rw [h] at hkw; exact Or.inr (Or.inl (hG.common_neighbour_unique hac hw hkw hay hcy))
  · rw [h] at hkw; exact Or.inr (Or.inr hkw)

/-- **The exchange that retains `d`** (proof of Theorem 4.2). Let `A` be a minimum set with the
smallest number of terminal packets, `Q = {a, b, c, d}` a terminal packet, `x = t_ab`, `y = t_ac`,
`z = t_bc` (on three different path components), and `sx, sy, sz` their neighbours in `G - A`.
Then some anchor `j ∉ {a, b, c}` is adjacent to `sx`, `sy` and `sz` (the paper's
`f_ab = f_ac = f_bc`). -/
theorem exchange_retain (hG : IsCubicGirthFive G) (hA : IsMinimumSet G A)
    (hmin : ∀ B, IsMinimumSet G B → (terminalPackets G A).ncard ≤ (terminalPackets G B).ncard)
    {Q : Finset V} (hQ : IsTerminalPacket G A Q) {a b c d x y z sx sy sz : V}
    (haQ : a ∈ Q) (hbQ : b ∈ Q) (hcQ : c ∈ Q) (hdQ : d ∈ Q)
    (hQm : ∀ k ∈ Q, k = a ∨ k = b ∨ k = c ∨ k = d)
    (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d) (hbc : b ≠ c) (hbd : b ≠ d) (hcd : c ≠ d)
    (hax : G.Adj a x) (hbx : G.Adj b x) (hay : G.Adj a y) (hcy : G.Adj c y)
    (hbz : G.Adj b z) (hcz : G.Adj c z)
    (hxy : comp G A x ≠ comp G A y) (hxz : comp G A x ≠ comp G A z)
    (hyz : comp G A y ≠ comp G A z)
    (hsx : (forestGraph G A).Adj x sx) (hsy : (forestGraph G A).Adj y sy)
    (hsz : (forestGraph G A).Adj z sz) :
    ∃ j ∈ A, j ≠ a ∧ j ≠ b ∧ j ≠ c ∧ G.Adj j sx ∧ G.Adj j sy ∧ G.Adj j sz := by
  classical
  have hQp := hQ.1
  have ha : a ∈ A := hQp.subset haQ
  have hb : b ∈ A := hQp.subset hbQ
  have hc : c ∈ A := hQp.subset hcQ
  have hd : d ∈ A := hQp.subset hdQ
  have hindA := hA.1.1
  have hxA : x ∉ A := fun h => hindA a ha x h hax
  have hyA : y ∉ A := fun h => hindA a ha y h hay
  have hzA : z ∉ A := fun h => hindA b hb z h hbz
  have hx_ne_y : x ≠ y := fun h => hxy (by rw [h])
  have hx_ne_z : x ≠ z := fun h => hxz (by rw [h])
  have hy_ne_z : y ≠ z := fun h => hyz (by rw [h])
  have hxyadj : ¬ G.Adj x y := fun h => hG.not_triangle hax h hay.symm
  have hxzadj : ¬ G.Adj x z := fun h => hG.not_triangle hbx h hbz.symm
  have hyzadj : ¬ G.Adj y z := fun h => hG.not_triangle hcy h hcz.symm
  have hxT : IsTerminal G A x := hQ.2 a haQ b hbQ hab x hax hbx
  have hyT : IsTerminal G A y := hQ.2 a haQ c hcQ hac y hay hcy
  have hzT : IsTerminal G A z := hQ.2 b hbQ c hcQ hbc z hbz hcz
  have hNx : ∀ u ∈ A, G.Adj u x → u = a ∨ u = b := fun u hu h =>
    eq_or_eq_of_card_two (card_N_of_isTerminal hG hxT) (mem_N.mpr ⟨hax.symm, ha⟩)
      (mem_N.mpr ⟨hbx.symm, hb⟩) hab (mem_N.mpr ⟨h.symm, hu⟩)
  have hNy : ∀ u ∈ A, G.Adj u y → u = a ∨ u = c := fun u hu h =>
    eq_or_eq_of_card_two (card_N_of_isTerminal hG hyT) (mem_N.mpr ⟨hay.symm, ha⟩)
      (mem_N.mpr ⟨hcy.symm, hc⟩) hac (mem_N.mpr ⟨h.symm, hu⟩)
  have hNz : ∀ u ∈ A, G.Adj u z → u = b ∨ u = c := fun u hu h =>
    eq_or_eq_of_card_two (card_N_of_isTerminal hG hzT) (mem_N.mpr ⟨hbz.symm, hb⟩)
      (mem_N.mpr ⟨hcz.symm, hc⟩) hbc (mem_N.mpr ⟨h.symm, hu⟩)
  -- the neighbours of the three exchanged corners
  have nbr_a : ∀ w, G.Adj a w → w = x ∨ w = y ∨ G.Adj d w := fun w hw =>
    hQp.adj_corner hG haQ hQm hab hac hax hbx hay hcy hw
  have nbr_b : ∀ w, G.Adj b w → w = x ∨ w = z ∨ G.Adj d w := fun w hw =>
    hQp.adj_corner hG hbQ
      (by intro k hk; rcases hQm k hk with h | h | h | h <;> simp [h]) hab.symm hbc hbx hax hbz
      hcz hw
  have nbr_c : ∀ w, G.Adj c w → w = y ∨ w = z ∨ G.Adj d w := fun w hw =>
    hQp.adj_corner hG hcQ
      (by intro k hk; rcases hQm k hk with h | h | h | h <;> simp [h]) hac.symm hbc.symm hcy hay
      hcz hbz hw
  -- the exchange
  set A' : Finset V := (A \ {a, b, c}) ∪ {x, y, z} with hA'
  have memA' : ∀ v, v ∈ A' ↔ (v ∈ A ∧ v ≠ a ∧ v ≠ b ∧ v ≠ c) ∨ v = x ∨ v = y ∨ v = z := by
    intro v
    simp only [hA', mem_union, mem_sdiff, mem_insert, mem_singleton, not_or, ne_eq]
  have hxA' : x ∈ A' := (memA' x).mpr (Or.inr (Or.inl rfl))
  have hyA' : y ∈ A' := (memA' y).mpr (Or.inr (Or.inr (Or.inl rfl)))
  have hzA' : z ∈ A' := (memA' z).mpr (Or.inr (Or.inr (Or.inr rfl)))
  have hdA' : d ∈ A' := (memA' d).mpr (Or.inl ⟨hd, had.symm, hbd.symm, hcd.symm⟩)
  have hnA : ∀ v, v ∈ A → v ∉ A' → v = a ∨ v = b ∨ v = c := by
    intro v hv hv'
    by_contra hne
    simp only [not_or] at hne
    exact hv' ((memA' v).mpr (Or.inl ⟨hv, hne.1, hne.2.1, hne.2.2⟩))
  have hcornerA' : ∀ u ∈ A, u = a ∨ u = b ∨ u = c → u ∉ A' := by
    intro u hu hu'
    rw [memA']
    rintro (⟨-, h1, h2, h3⟩ | h | h | h)
    · rcases hu' with h | h | h
      · exact h1 h
      · exact h2 h
      · exact h3 h
    · exact hxA (h ▸ hu)
    · exact hyA (h ▸ hu)
    · exact hzA (h ▸ hu)
  have haA' : a ∉ A' := hcornerA' a ha (Or.inl rfl)
  have hbA' : b ∉ A' := hcornerA' b hb (Or.inr (Or.inl rfl))
  have hcA' : c ∉ A' := hcornerA' c hc (Or.inr (Or.inr rfl))
  -- `A'` is independent
  have hind' : ∀ u ∈ A', ∀ v ∈ A', ¬ G.Adj u v := by
    have key : ∀ u ∈ A, u ≠ a → u ≠ b → u ≠ c → ∀ v, v = x ∨ v = y ∨ v = z → ¬ G.Adj u v := by
      intro u hu hua hub huc v hv huv
      rcases hv with rfl | rfl | rfl
      · rcases hNx u hu huv with h | h
        · exact hua h
        · exact hub h
      · rcases hNy u hu huv with h | h
        · exact hua h
        · exact huc h
      · rcases hNz u hu huv with h | h
        · exact hub h
        · exact huc h
    have key2 : ∀ u v, (u = x ∨ u = y ∨ u = z) → (v = x ∨ v = y ∨ v = z) → ¬ G.Adj u v := by
      rintro u v (rfl | rfl | rfl) (rfl | rfl | rfl) h
      all_goals first
        | exact h.ne rfl
        | exact hxyadj h
        | exact hxyadj h.symm
        | exact hxzadj h
        | exact hxzadj h.symm
        | exact hyzadj h
        | exact hyzadj h.symm
    intro u hu v hv huv
    rcases (memA' u).mp hu with ⟨hu, hua, hub, huc⟩ | hu <;>
      rcases (memA' v).mp hv with ⟨hv, hva, hvb, hvc⟩ | hv
    · exact hindA u hu v hv huv
    · exact key u hu hua hub huc v hv huv
    · exact key v hv hva hvb hvc u hu huv.symm
    · exact key2 u v hu hv huv
  -- every vertex outside `A'` has a neighbour in `A'`
  have hdom' : ∀ v ∉ A', ∃ w ∈ A', G.Adj v w := by
    intro v hv
    by_cases hva : v = a
    · exact ⟨x, hxA', hva ▸ hax⟩
    by_cases hvb : v = b
    · exact ⟨x, hxA', hvb ▸ hbx⟩
    by_cases hvc : v = c
    · exact ⟨y, hyA', hvc ▸ hcy⟩
    have hvA : v ∉ A := fun h => hv ((memA' v).mpr (Or.inl ⟨h, hva, hvb, hvc⟩))
    have hvx : v ≠ x := fun h => hv (h ▸ hxA')
    have hvy : v ≠ y := fun h => hv (h ▸ hyA')
    have hvz : v ≠ z := fun h => hv (h ▸ hzA')
    obtain ⟨k, hk⟩ := hA.1.N_nonempty hG hvA
    obtain ⟨hvk, hkA⟩ := mem_N.mp hk
    by_cases hka : k = a
    · rw [hka] at hvk
      rcases nbr_a v hvk.symm with h | h | h
      · exact absurd h hvx
      · exact absurd h hvy
      · exact ⟨d, hdA', h.symm⟩
    by_cases hkb : k = b
    · rw [hkb] at hvk
      rcases nbr_b v hvk.symm with h | h | h
      · exact absurd h hvx
      · exact absurd h hvz
      · exact ⟨d, hdA', h.symm⟩
    by_cases hkc : k = c
    · rw [hkc] at hvk
      rcases nbr_c v hvk.symm with h | h | h
      · exact absurd h hvy
      · exact absurd h hvz
      · exact ⟨d, hdA', h.symm⟩
    exact ⟨k, (memA' k).mpr (Or.inl ⟨hkA, hka, hkb, hkc⟩), hvk⟩
  -- `G - A'` is acyclic: `a, b, c` have degree one in it
  have hacyc' : (forestGraph G A').IsAcyclic := by
    apply isAcyclic_forestGraph_of hA.1.2.1
    intro v hvA hvA' w₁ w₂ h₁ h₂
    rcases hnA v hvA hvA' with rfl | rfl | rfl
    · have hw : ∀ w, (forestGraph G A').Adj v w → G.Adj d w := by
        intro w hw
        rcases nbr_a w hw.1 with h | h | h
        · exact absurd (h ▸ hxA') hw.2.2
        · exact absurd (h ▸ hyA') hw.2.2
        · exact h
      exact hG.common_neighbour_unique had h₁.1 (hw w₁ h₁) h₂.1 (hw w₂ h₂)
    · have hw : ∀ w, (forestGraph G A').Adj v w → G.Adj d w := by
        intro w hw
        rcases nbr_b w hw.1 with h | h | h
        · exact absurd (h ▸ hxA') hw.2.2
        · exact absurd (h ▸ hzA') hw.2.2
        · exact h
      exact hG.common_neighbour_unique hbd h₁.1 (hw w₁ h₁) h₂.1 (hw w₂ h₂)
    · have hw : ∀ w, (forestGraph G A').Adj v w → G.Adj d w := by
        intro w hw
        rcases nbr_c w hw.1 with h | h | h
        · exact absurd (h ▸ hyA') hw.2.2
        · exact absurd (h ▸ hzA') hw.2.2
        · exact h
      exact hG.common_neighbour_unique hcd h₁.1 (hw w₁ h₁) h₂.1 (hw w₂ h₂)
  -- `|A'| = |A|`
  have hx3 : ({x, y, z} : Finset V).card = 3 :=
    card_eq_three.mpr ⟨x, y, z, hx_ne_y, hx_ne_z, hy_ne_z, rfl⟩
  have hcard' : A'.card = A.card := by
    have h3 : ({a, b, c} : Finset V) ⊆ A := by
      intro v hv
      simp only [mem_insert, mem_singleton] at hv
      rcases hv with rfl | rfl | rfl <;> assumption
    have hc3 : ({a, b, c} : Finset V).card = 3 := card_eq_three.mpr ⟨a, b, c, hab, hac, hbc, rfl⟩
    have hdisj : Disjoint (A \ {a, b, c}) {x, y, z} := by
      rw [Finset.disjoint_left]
      intro v hv hv'
      have hvA := (mem_sdiff.mp hv).1
      simp only [mem_insert, mem_singleton] at hv'
      rcases hv' with rfl | rfl | rfl
      · exact hxA hvA
      · exact hyA hvA
      · exact hzA hvA
    rw [hA', card_union_of_disjoint hdisj, card_sdiff_of_subset h3, hc3, hx3]
    have := card_le_card h3
    rw [hc3] at this
    omega
  have hMin' : IsMinimumSet G A' :=
    ⟨isAnchorSet_of_dominating hG hind' hdom' hacyc', fun B hB => by
      rw [hcard']; exact hA.2 B hB⟩
  -- counting the terminal packets of `A'`
  by_contra hj
  have hsub : terminalPackets G A' ⊆ terminalPackets G A \ {Q} := by
    intro Q' hQ'
    have hQ'' : IsTerminalPacket G A' Q' := hQ'
    have hQ'p := hQ''.1
    have hQ'A' := hQ'p.subset
    by_cases hmeet : x ∈ Q' ∨ y ∈ Q' ∨ z ∈ Q'
    · exfalso
      apply hj
      -- the anchors of `A'` adjacent to `a`, `b`, `c`
      have aux_a : ∀ k ∈ A', G.Adj a k → k = x ∨ k = y := by
        intro k hk hak
        have hkA : k ∉ A := fun h => hindA a ha k h hak
        rcases (memA' k).mp hk with ⟨h, -⟩ | h | h | h
        · exact absurd h hkA
        · exact Or.inl h
        · exact Or.inr h
        · exact absurd (hG.common_neighbour_unique hab hax hbx (h ▸ hak) (h ▸ hbz)) hx_ne_z
      have aux_b : ∀ k ∈ A', G.Adj b k → k = x ∨ k = z := by
        intro k hk hbk
        have hkA : k ∉ A := fun h => hindA b hb k h hbk
        rcases (memA' k).mp hk with ⟨h, -⟩ | h | h | h
        · exact absurd h hkA
        · exact Or.inl h
        · exact absurd (hG.common_neighbour_unique hbc (h ▸ hbk) (h ▸ hcy) hbz hcz) hy_ne_z
        · exact Or.inr h
      have aux_c : ∀ k ∈ A', G.Adj c k → k = y ∨ k = z := by
        intro k hk hck
        have hkA : k ∉ A := fun h => hindA c hc k h hck
        rcases (memA' k).mp hk with ⟨h, -⟩ | h | h | h
        · exact absurd h hkA
        · exact absurd (hG.common_neighbour_unique hac (h ▸ hax) (h ▸ hck) hay hcy) hx_ne_y
        · exact Or.inl h
        · exact Or.inr h
      -- a packet of `A'` containing one of `x, y, z` contains all three
      have step : ∀ {u v w : V}, u ∈ Q' → G.Adj v u → v ∉ A' →
          (∀ k ∈ A', G.Adj v k → k = u ∨ k = w) → w ∈ Q' := by
        intro u v w hu hvu hvA' hv
        obtain ⟨k, hk, hku, hkv⟩ := hQ'p.exists_corner_of_adj hG hu hvu.symm
        rcases hv k (hQ'A' hk) hkv.symm with h | h
        · exact absurd h hku
        · exact h ▸ hk
      have hxyz : x ∈ Q' ∧ y ∈ Q' ∧ z ∈ Q' := by
        rcases hmeet with h | h | h
        · exact ⟨h, step h hax haA' aux_a, step h hbx hbA' aux_b⟩
        · exact ⟨step h hay haA' (fun k hk hak => (aux_a k hk hak).symm), h,
            step h hcy hcA' aux_c⟩
        · exact ⟨step h hbz hbA' (fun k hk hbk => (aux_b k hk hbk).symm),
            step h hcz hcA' (fun k hk hck => (aux_c k hk hck).symm), h⟩
      obtain ⟨hxQ, hyQ, hzQ⟩ := hxyz
      -- the fourth corner `j`
      obtain ⟨j, hjQ, hjxyz⟩ := exists_mem_notMem_of_card_lt_card (s := {x, y, z}) (t := Q')
        (by rw [hQ'p.card, hx3]; omega)
      simp only [mem_insert, mem_singleton, not_or] at hjxyz
      obtain ⟨hjx, hjy, hjz⟩ := hjxyz
      have hjA : j ∈ A ∧ j ≠ a ∧ j ≠ b ∧ j ≠ c := by
        rcases (memA' j).mp (hQ'A' hjQ) with h | h | h | h
        · exact h
        · exact absurd h hjx
        · exact absurd h hjy
        · exact absurd h hjz
      have hQ'm : ∀ k ∈ Q', k = x ∨ k = y ∨ k = z ∨ k = j := by
        have hsub4 : ({x, y, z, j} : Finset V) ⊆ Q' := by
          intro v hv
          simp only [mem_insert, mem_singleton] at hv
          rcases hv with rfl | rfl | rfl | rfl <;> assumption
        have h4 : ({x, y, z, j} : Finset V).card = 4 := card_eq_four.mpr
          ⟨x, y, z, j, hx_ne_y, hx_ne_z, Ne.symm hjx, hy_ne_z, Ne.symm hjy, Ne.symm hjz, rfl⟩
        have heq := eq_of_subset_of_card_le hsub4 (by rw [h4, hQ'p.card])
        intro k hk
        rw [← heq] at hk
        simpa using hk
      -- the corner of `Q'` at the path neighbour is `j`
      have hcomp : ∀ {u s w : V}, (forestGraph G A).Adj u s → w ∉ A → G.Adj w s →
          comp G A u = comp G A w :=
        fun hus hw hws => (comp_eq_of_adj hus).trans (comp_eq_of_adj ⟨hws.symm, hus.2.2, hw⟩)
      have hjx' : G.Adj j sx := by
        obtain ⟨k, hk, hkx, hks⟩ := hQ'p.exists_corner_of_adj hG hxQ hsx.1
        rcases hQ'm k hk with h | h | h | h
        · exact absurd h hkx
        · rw [h] at hks; exact absurd (hcomp hsx hyA hks) hxy
        · rw [h] at hks; exact absurd (hcomp hsx hzA hks) hxz
        · exact h ▸ hks
      have hjy' : G.Adj j sy := by
        obtain ⟨k, hk, hky, hks⟩ := hQ'p.exists_corner_of_adj hG hyQ hsy.1
        rcases hQ'm k hk with h | h | h | h
        · rw [h] at hks; exact absurd (hcomp hsy hxA hks).symm hxy
        · exact absurd h hky
        · rw [h] at hks; exact absurd (hcomp hsy hzA hks) hyz
        · exact h ▸ hks
      have hjz' : G.Adj j sz := by
        obtain ⟨k, hk, hkz, hks⟩ := hQ'p.exists_corner_of_adj hG hzQ hsz.1
        rcases hQ'm k hk with h | h | h | h
        · rw [h] at hks; exact absurd (hcomp hsz hxA hks).symm hxz
        · rw [h] at hks; exact absurd (hcomp hsz hyA hks).symm hyz
        · exact absurd h hkz
        · exact h ▸ hks
      exact ⟨j, hjA.1, hjA.2.1, hjA.2.2.1, hjA.2.2.2, hjx', hjy', hjz'⟩
    · -- a terminal packet of `A'` avoiding `x, y, z` is a terminal packet of `A` other than `Q`
      simp only [not_or] at hmeet
      obtain ⟨hxQ', hyQ', hzQ'⟩ := hmeet
      have hQ'sub : ∀ k ∈ Q', k ∈ A ∧ k ≠ a ∧ k ≠ b ∧ k ≠ c := by
        intro k hk
        rcases (memA' k).mp (hQ'A' hk) with h | h | h | h
        · exact h
        · exact absurd (h ▸ hk) hxQ'
        · exact absurd (h ▸ hk) hyQ'
        · exact absurd (h ▸ hk) hzQ'
      have hpk : IsPacket G A Q' :=
        ⟨fun k hk => (hQ'sub k hk).1, hQ'p.card, hQ'p.site, hQ'p.distinct⟩
      rw [Set.mem_sdiff, Set.mem_singleton_iff]
      refine ⟨show IsTerminalPacket G A Q' from ⟨hpk, ?_⟩, ?_⟩
      · intro k hk l hl hkl t hkt hlt
        have htT' : IsTerminal G A' t := hQ''.2 k hk l hl hkl t hkt hlt
        have hkA := (hQ'sub k hk).1
        have hlA := (hQ'sub l hl).1
        have htA : t ∉ A := fun h => hindA k hkA t h hkt
        by_cases hcorner : ∃ u ∈ Q, G.Adj u t
        · obtain ⟨u, hu, hut⟩ := hcorner
          obtain ⟨m, hm, hmu, hmt⟩ := hQp.exists_corner_of_adj hG hu hut
          exact hQ.2 u hu m hm hmu.symm t hut hmt
        · have hcorner' : ∀ u ∈ Q, ¬ G.Adj u t := fun u hu h => hcorner ⟨u, hu, h⟩
          have hsubN : N G A t ⊆ N G A' t := by
            intro v hv
            obtain ⟨htv, hvA⟩ := mem_N.mp hv
            refine mem_N.mpr ⟨htv, (memA' v).mpr (Or.inl ⟨hvA, ?_, ?_, ?_⟩)⟩
            · rintro rfl; exact hcorner' v haQ htv.symm
            · rintro rfl; exact hcorner' v hbQ htv.symm
            · rintro rfl; exact hcorner' v hcQ htv.symm
          have h2 : (N G A t).card ≤ 2 :=
            (card_le_card hsubN).trans (card_N_of_isTerminal hG htT').le
          have h2' : 2 ≤ (N G A t).card := by
            have hkl' : ({k, l} : Finset V) ⊆ N G A t := by
              intro v hv
              simp only [mem_insert, mem_singleton] at hv
              rcases hv with rfl | rfl
              · exact mem_N.mpr ⟨hkt.symm, hkA⟩
              · exact mem_N.mpr ⟨hlt.symm, hlA⟩
            have := card_le_card hkl'
            rwa [card_pair hkl] at this
          have hdeg := card_N_add_degree hG htA
          exact ⟨htA, by omega⟩
      · rintro rfl
        exact (hQ'sub a haQ).2.1 rfl
  have hlt : (terminalPackets G A').ncard < (terminalPackets G A).ncard :=
    lt_of_le_of_lt (Set.ncard_le_ncard hsub) (Set.ncard_sdiff_singleton_lt_of_mem hQ)
  exact absurd (hmin A' hMin') (not_le.mpr hlt)

/-- **The closed cases of Theorem 4.2.** If a minimum set with the smallest number of terminal
packets has a terminal packet, then `G` is the Petersen graph or the Heawood graph. -/
theorem isPetersen_or_isHeawood_of_isTerminalPacket (hG : IsCubicGirthFive G)
    (hA : IsMinimumSet G A)
    (hmin : ∀ B, IsMinimumSet G B → (terminalPackets G A).ncard ≤ (terminalPackets G B).ncard)
    {Q : Finset V} (hQ : IsTerminalPacket G A Q) : IsPetersen G ∨ IsHeawood G := by
  classical
  have hQp := hQ.1
  obtain ⟨a, b, c, d, hab, hac, had, hbc, hbd, hcd, hQe⟩ := card_eq_four.mp hQp.card
  have haQ : a ∈ Q := by rw [hQe]; simp
  have hbQ : b ∈ Q := by rw [hQe]; simp
  have hcQ : c ∈ Q := by rw [hQe]; simp
  have hdQ : d ∈ Q := by rw [hQe]; simp
  have hQm : ∀ k ∈ Q, k = a ∨ k = b ∨ k = c ∨ k = d := by
    intro k hk; rw [hQe] at hk; simpa using hk
  have ha : a ∈ A := hQp.subset haQ
  have hb : b ∈ A := hQp.subset hbQ
  have hc : c ∈ A := hQp.subset hcQ
  have hd : d ∈ A := hQp.subset hdQ
  -- the six sites
  obtain ⟨tab, hatab, hbtab⟩ := hQp.site a haQ b hbQ hab
  obtain ⟨tac, hatac, hctac⟩ := hQp.site a haQ c hcQ hac
  obtain ⟨tad, hatad, hdtad⟩ := hQp.site a haQ d hdQ had
  obtain ⟨tbc, hbtbc, hctbc⟩ := hQp.site b hbQ c hcQ hbc
  obtain ⟨tbd, hbtbd, hdtbd⟩ := hQp.site b hbQ d hdQ hbd
  obtain ⟨tcd, hctcd, hdtcd⟩ := hQp.site c hcQ d hdQ hcd
  have hTab : IsTerminal G A tab := hQ.2 a haQ b hbQ hab tab hatab hbtab
  have hTac : IsTerminal G A tac := hQ.2 a haQ c hcQ hac tac hatac hctac
  have hTad : IsTerminal G A tad := hQ.2 a haQ d hdQ had tad hatad hdtad
  have hTbc : IsTerminal G A tbc := hQ.2 b hbQ c hcQ hbc tbc hbtbc hctbc
  have hTbd : IsTerminal G A tbd := hQ.2 b hbQ d hdQ hbd tbd hbtbd hdtbd
  have hTcd : IsTerminal G A tcd := hQ.2 c hcQ d hdQ hcd tcd hctcd hdtcd
  have htabA : tab ∉ A := hTab.1
  have htacA : tac ∉ A := hTac.1
  have htadA : tad ∉ A := hTad.1
  have htbcA : tbc ∉ A := hTbc.1
  have htbdA : tbd ∉ A := hTbd.1
  have htcdA : tcd ∉ A := hTcd.1
  -- the six sites are distinct
  have sne : ∀ {u v u' v' t t' : V}, u ∈ Q → v ∈ Q → u' ∈ Q → v' ∈ Q → u ≠ v → u' ≠ v' →
      (u ≠ u' ∧ u ≠ v') ∨ (v ≠ u' ∧ v ≠ v') →
      G.Adj u t → G.Adj v t → G.Adj u' t' → G.Adj v' t' → t ≠ t' := by
    intro u v u' v' t t' hu hv hu' hv' huv hu'v' hn hut hvt hut' hvt'
    refine hQp.site_ne hu hv hu' hv' huv hu'v' ?_ hut hvt hut' hvt'
    intro heq
    rcases hn with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · have : u ∈ ({u', v'} : Finset V) := heq ▸ by simp
      simp only [mem_insert, mem_singleton] at this
      rcases this with h | h
      · exact h1 h
      · exact h2 h
    · have : v ∈ ({u', v'} : Finset V) := heq ▸ by simp
      simp only [mem_insert, mem_singleton] at this
      rcases this with h | h
      · exact h1 h
      · exact h2 h
  have n1 : tab ≠ tac :=
    sne haQ hbQ haQ hcQ hab hac (Or.inr ⟨hab.symm, hbc⟩) hatab hbtab hatac hctac
  have n2 : tab ≠ tad :=
    sne haQ hbQ haQ hdQ hab had (Or.inr ⟨hab.symm, hbd⟩) hatab hbtab hatad hdtad
  have n3 : tab ≠ tbc := sne haQ hbQ hbQ hcQ hab hbc (Or.inl ⟨hab, hac⟩) hatab hbtab hbtbc hctbc
  have n4 : tab ≠ tbd := sne haQ hbQ hbQ hdQ hab hbd (Or.inl ⟨hab, had⟩) hatab hbtab hbtbd hdtbd
  have n5 : tab ≠ tcd := sne haQ hbQ hcQ hdQ hab hcd (Or.inl ⟨hac, had⟩) hatab hbtab hctcd hdtcd
  have n6 : tac ≠ tad :=
    sne haQ hcQ haQ hdQ hac had (Or.inr ⟨hac.symm, hcd⟩) hatac hctac hatad hdtad
  have n7 : tac ≠ tbc := sne haQ hcQ hbQ hcQ hac hbc (Or.inl ⟨hab, hac⟩) hatac hctac hbtbc hctbc
  have n8 : tac ≠ tbd := sne haQ hcQ hbQ hdQ hac hbd (Or.inl ⟨hab, had⟩) hatac hctac hbtbd hdtbd
  have n9 : tac ≠ tcd := sne haQ hcQ hcQ hdQ hac hcd (Or.inl ⟨hac, had⟩) hatac hctac hctcd hdtcd
  have n10 : tad ≠ tbc :=
    sne haQ hdQ hbQ hcQ had hbc (Or.inl ⟨hab, hac⟩) hatad hdtad hbtbc hctbc
  have n11 : tad ≠ tbd :=
    sne haQ hdQ hbQ hdQ had hbd (Or.inl ⟨hab, had⟩) hatad hdtad hbtbd hdtbd
  have n12 : tad ≠ tcd :=
    sne haQ hdQ hcQ hdQ had hcd (Or.inl ⟨hac, had⟩) hatad hdtad hctcd hdtcd
  have n13 : tbc ≠ tbd :=
    sne hbQ hcQ hbQ hdQ hbc hbd (Or.inr ⟨hbc.symm, hcd⟩) hbtbc hctbc hbtbd hdtbd
  have n14 : tbc ≠ tcd :=
    sne hbQ hcQ hcQ hdQ hbc hcd (Or.inl ⟨hbc, hbd⟩) hbtbc hctbc hctcd hdtcd
  have n15 : tbd ≠ tcd :=
    sne hbQ hdQ hcQ hdQ hbd hcd (Or.inl ⟨hbc, hbd⟩) hbtbd hdtbd hctcd hdtcd
  -- the mates (Lemma 3.10)
  have hmate : ∀ p ∈ Q, ∀ q ∈ Q, ∀ r ∈ Q, ∀ s ∈ Q, p ≠ q → p ≠ r → p ≠ s → q ≠ r → q ≠ s →
      r ≠ s → ∀ t t', G.Adj p t → G.Adj q t → G.Adj r t' → G.Adj s t' → AreMates G A t t' := by
    rcases hQp.structure hG hA with hiso | ⟨-, hm⟩
    · exfalso
      have h0 := (hiso a haQ b hbQ hab tab hatab hbtab).2
      rw [hTab.2] at h0
      exact one_ne_zero h0
    · exact hm
  have M1 : AreMates G A tab tcd :=
    hmate a haQ b hbQ c hcQ d hdQ hab hac had hbc hbd hcd tab tcd hatab hbtab hctcd hdtcd
  have M2 : AreMates G A tac tbd :=
    hmate a haQ c hcQ b hbQ d hdQ hac hab had hbc.symm hcd hbd tac tbd hatac hctac hbtbd hdtbd
  have M3 : AreMates G A tbc tad :=
    hmate b hbQ c hcQ a haQ d hdQ hbc hab.symm hbd hac.symm hcd had tbc tad hbtbc hctbc hatad
      hdtad
  have K1 : comp G A tab = comp G A tcd := M1.2.2.2
  have K2 : comp G A tac = comp G A tbd := M2.2.2.2
  have K3 : comp G A tbc = comp G A tad := M3.2.2.2
  have cne : ∀ {t m t' : V}, AreMates G A t m → IsTerminal G A t' → t' ≠ t → t' ≠ m →
      comp G A t ≠ comp G A t' := by
    intro t m t' hm ht' h1 h2 heq
    obtain ⟨m', -, huniq⟩ := existsUnique_mate hG hA.1 hm.1
    exact h2 ((huniq t' ⟨hm.1, ht', h1.symm, heq⟩).trans (huniq m hm).symm)
  have C12 : comp G A tab ≠ comp G A tac := cne M1 hTac n1.symm n9
  have C13 : comp G A tab ≠ comp G A tbc := cne M1 hTbc n3.symm n14
  have C23 : comp G A tac ≠ comp G A tbc := cne M2 hTbc n7.symm n13
  -- the neighbours `s_ij` of the sites on their paths
  have hfn : ∀ {t : V}, IsTerminal G A t →
      ∃ s, (forestGraph G A).Adj t s ∧ ∀ w, (forestGraph G A).Adj t w → w = s := by
    intro t ht
    obtain ⟨s, hs, hu⟩ := degree_eq_one_iff_existsUnique_adj.mp ht.2
    exact ⟨s, hs, hu⟩
  obtain ⟨sab, hsab, usab⟩ := hfn hTab
  obtain ⟨sac, hsac, usac⟩ := hfn hTac
  obtain ⟨sad, hsad, -⟩ := hfn hTad
  obtain ⟨sbc, hsbc, usbc⟩ := hfn hTbc
  obtain ⟨sbd, hsbd, -⟩ := hfn hTbd
  obtain ⟨scd, hscd, -⟩ := hfn hTcd
  -- the exchanges retaining `d`, `c` and `b`
  obtain ⟨jd, hjdA, hjda, hjdb, hjdc, hjd1, hjd2, hjd3⟩ := exchange_retain hG hA hmin hQ
    haQ hbQ hcQ hdQ hQm hab hac had hbc hbd hcd hatab hbtab hatac hctac hbtbc hctbc C12 C13 C23
    hsab hsac hsbc
  obtain ⟨jc, hjcA, -, -, -, hjc1, hjc2, hjc3⟩ := exchange_retain hG hA hmin hQ
    haQ hbQ hdQ hcQ (by intro k hk; rcases hQm k hk with h | h | h | h <;> simp [h])
    hab had hac hbd hbc hcd.symm hatab hbtab hatad hdtad hbtbd hdtbd
    (by rw [← K3]; exact C13) (by rw [← K2]; exact C12) (by rw [← K3, ← K2]; exact C23.symm)
    hsab hsad hsbd
  obtain ⟨jb, hjbA, -, -, -, hjb1, hjb2, hjb3⟩ := exchange_retain hG hA hmin hQ
    haQ hcQ hdQ hbQ (by intro k hk; rcases hQm k hk with h | h | h | h <;> simp [h])
    hac had hab hcd hbc.symm hbd.symm hatac hctac hatad hdtad hctcd hdtcd
    (by rw [← K3]; exact C23) (by rw [← K1]; exact C12.symm)
    (by rw [← K3, ← K1]; exact C13.symm) hsac hsad hscd
  -- facts used in both cases
  have hNs : ∀ {u v t w : V}, u ∈ Q → v ∈ Q → u ≠ v → G.Adj u t → G.Adj v t → w ∈ A →
      G.Adj w t → w = u ∨ w = v := by
    intro u v t w hu hv huv hut hvt hw hwt
    exact eq_or_eq_of_card_two (card_N_of_isTerminal hG (hQ.2 u hu v hv huv t hut hvt))
      (mem_N.mpr ⟨hut.symm, hQp.subset hu⟩) (mem_N.mpr ⟨hvt.symm, hQp.subset hv⟩) huv
      (mem_N.mpr ⟨hwt.symm, hw⟩)
  have hinner : ∀ {t m s : V}, AreMates G A t m → (forestGraph G A).Adj t s → s ≠ m →
      IsInner G A s := by
    intro t m s hm hts hsm
    have hsA : s ∉ A := hts.2.2
    refine ⟨hsA, ?_⟩
    have hle := hA.1.2.2 s
    have hpos : 0 < (forestGraph G A).degree s := by
      rw [← card_neighborFinset_eq_degree]
      exact card_pos.mpr ⟨t, by simpa using hts.symm⟩
    by_contra hne
    have hsT : IsTerminal G A s := ⟨hsA, by omega⟩
    obtain ⟨m', -, huniq⟩ := existsUnique_mate hG hA.1 hm.1
    exact hsm ((huniq s ⟨hm.1, hsT, hts.ne, comp_eq_of_adj hts⟩).trans (huniq m hm).symm)
  have hnotcorner : ∀ {u s : V}, u ∈ Q → IsInner G A s → ¬ G.Adj u s := by
    intro u s hu hs hus
    obtain ⟨k, hk, hku, hks⟩ := hQp.exists_corner_of_adj hG hu hus
    have h1 := (hQ.2 u hu k hk hku.symm s hus hks).2
    rw [hs.2] at h1
    exact absurd h1 (by norm_num)
  have neA : ∀ {u w : V}, u ∈ A → w ∉ A → u ≠ w := fun hu hw h => hw (h ▸ hu)
  by_cases h1 : sab = tcd
  · /- All three paths have length one: the Petersen graph. -/
    left
    have hjd_d : jd = d := by
      rcases hNs hcQ hdQ hcd hctcd hdtcd hjdA (h1 ▸ hjd1) with h | h
      · exact absurd h hjdc
      · exact h
    have h2 : sac = tbd := by
      by_contra h2
      exact hnotcorner hdQ (hinner M2 hsac h2) (hjd_d ▸ hjd2)
    have h3 : sbc = tad := by
      by_contra h3
      exact hnotcorner hdQ (hinner M3 hsbc h3) (hjd_d ▸ hjd3)
    have e1 : G.Adj tab tcd := h1 ▸ hsab.1
    have e2 : G.Adj tac tbd := h2 ▸ hsac.1
    have e3 : G.Adj tbc tad := h3 ▸ hsbc.1
    have hinj : Function.Injective ![a, b, c, d, tab, tac, tad, tbc, tbd, tcd] := by
      rw [← List.nodup_ofFn]
      simp only [List.ofFn_succ, List.ofFn_zero, Matrix.cons_val_zero, Matrix.cons_val_succ,
        List.nodup_cons, List.mem_cons, List.not_mem_nil, List.nodup_nil, not_or, or_false,
        not_false_eq_true, and_true]
      and_intros
      all_goals first
        | assumption
        | exact Ne.symm (by assumption)
        | exact not_false
        | exact neA (by assumption) (by assumption)
    have key : ∀ e ∈ petersenEdges,
        G.Adj (![a, b, c, d, tab, tac, tad, tbc, tbd, tcd] e.1)
          (![a, b, c, d, tab, tac, tad, tbc, tbd, tcd] e.2) := by
      simp only [petersenEdges, List.forall_mem_cons, List.not_mem_nil, false_implies,
        implies_true, and_true]
      and_intros
      all_goals first
        | assumption
        | exact (by assumption : G.Adj _ _).symm
    have hadj : ∀ i j, petersenFin.Adj i j →
        G.Adj (![a, b, c, d, tab, tac, tad, tbc, tbd, tcd] i)
          (![a, b, c, d, tab, tac, tad, tbc, tbd, tcd] j) := by
      intro i j h
      rcases petersenFin_adj i j h with h' | h'
      · exact key _ h'
      · exact (key _ h').symm
    obtain ⟨iso⟩ := nonempty_iso_of_injective_hom petersenFin_degree 0 hG _ hinj hadj
    exact ⟨iso.trans petersenFinIso⟩
  · /- All three paths have length two: the Heawood graph. -/
    right
    have i_ab : IsInner G A sab := hinner M1 hsab h1
    have hjd_d : jd ≠ d := fun h => hnotcorner hdQ i_ab (h ▸ hjd1)
    have h2 : sac ≠ tbd := by
      intro h2
      rcases hNs hbQ hdQ hbd hbtbd hdtbd hjdA (h2 ▸ hjd2) with h | h
      · exact hjdb h
      · exact hjd_d h
    have h3 : sbc ≠ tad := by
      intro h3
      rcases hNs haQ hdQ had hatad hdtad hjdA (h3 ▸ hjd3) with h | h
      · exact hjda h
      · exact hjd_d h
    have i_ac : IsInner G A sac := hinner M2 hsac h2
    have i_bc : IsInner G A sbc := hinner M3 hsbc h3
    have h4 : scd ≠ tab := fun h4 => h1 (usab tcd (h4 ▸ hscd).symm).symm
    have h5 : sbd ≠ tac := fun h5 => h2 (usac tbd (h5 ▸ hsbd).symm).symm
    have h6 : sad ≠ tbc := fun h6 => h3 (usbc tad (h6 ▸ hsad).symm).symm
    -- the six anchors `e_ij` coincide
    have uN : ∀ {s u w : V}, IsInner G A s → u ∈ A → w ∈ A → G.Adj u s → G.Adj w s → w = u := by
      intro s u w hs hu hw hus hws
      exact eq_of_card_one (card_N_of_isInner hG hs) (mem_N.mpr ⟨hus.symm, hu⟩)
        (mem_N.mpr ⟨hws.symm, hw⟩)
    have hjc : jc = jd := uN i_ab hjdA hjcA hjd1 hjc1
    have hjb : jb = jd := uN i_ac hjdA hjbA hjd2 hjb1
    have e_ad : G.Adj jd sad := hjc ▸ hjc2
    have e_bd : G.Adj jd sbd := hjc ▸ hjc3
    have e_cd : G.Adj jd scd := hjb ▸ hjb3
    -- the three paths have length two
    have cs : ∀ {t s : V}, (forestGraph G A).Adj t s → comp G A s = comp G A t :=
      fun h => (comp_eq_of_adj h).symm
    have s12 : sab ≠ sac := fun h => C12 (by rw [← cs hsab, ← cs hsac, h])
    have s13 : sab ≠ sbc := fun h => C13 (by rw [← cs hsab, ← cs hsbc, h])
    have s23 : sac ≠ sbc := fun h => C23 (by rw [← cs hsac, ← cs hsbc, h])
    have hscd_eq : scd = sab := by
      rcases hG.adj_eq_of_three hjd1 hjd2 hjd3 s12 s13 s23 e_cd with h | h | h
      · exact h
      · exfalso; apply C12; rw [K1, ← cs hscd, h, cs hsac]
      · exfalso; apply C13; rw [K1, ← cs hscd, h, cs hsbc]
    have hsbd_eq : sbd = sac := by
      rcases hG.adj_eq_of_three hjd1 hjd2 hjd3 s12 s13 s23 e_bd with h | h | h
      · exfalso; apply C12; rw [K2, ← cs hsbd, h, cs hsab]
      · exact h
      · exfalso; apply C23; rw [K2, ← cs hsbd, h, cs hsbc]
    have hsad_eq : sad = sbc := by
      rcases hG.adj_eq_of_three hjd1 hjd2 hjd3 s12 s13 s23 e_ad with h | h | h
      · exfalso; apply C13; rw [K3, ← cs hsad, h, cs hsab]
      · exfalso; apply C23; rw [K3, ← cs hsad, h, cs hsac]
      · exact h
    have f1 : G.Adj tab sab := hsab.1
    have f2 : G.Adj tac sac := hsac.1
    have f3 : G.Adj tbc sbc := hsbc.1
    have f4 : G.Adj tcd sab := hscd_eq ▸ hscd.1
    have f5 : G.Adj tbd sac := hsbd_eq ▸ hsbd.1
    have f6 : G.Adj tad sbc := hsad_eq ▸ hsad.1
    have hsabA : sab ∉ A := i_ab.1
    have hsacA : sac ∉ A := i_ac.1
    have hsbcA : sbc ∉ A := i_bc.1
    have neTI : ∀ {u w : V}, IsTerminal G A u → IsInner G A w → u ≠ w := by
      intro u w hu hw h
      subst h
      have h12 := hu.2.symm.trans hw.2
      omega
    have hinj : Function.Injective
        ![a, tab, b, tbc, c, tac, sac, tbd, d, tcd, sab, jd, sbc, tad] := by
      rw [← List.nodup_ofFn]
      simp only [List.ofFn_succ, List.ofFn_zero, Matrix.cons_val_zero, Matrix.cons_val_succ,
        List.nodup_cons, List.mem_cons, List.not_mem_nil, List.nodup_nil, not_or, or_false,
        not_false_eq_true, and_true]
      and_intros
      all_goals first
        | assumption
        | exact Ne.symm (by assumption)
        | exact not_false
        | exact neA (by assumption) (by assumption)
        | exact (neA (by assumption) (by assumption)).symm
        | exact neTI (by assumption) (by assumption)
        | exact (neTI (by assumption) (by assumption)).symm
    have key : ∀ e ∈ heawoodEdges,
        G.Adj (![a, tab, b, tbc, c, tac, sac, tbd, d, tcd, sab, jd, sbc, tad] e.1)
          (![a, tab, b, tbc, c, tac, sac, tbd, d, tcd, sab, jd, sbc, tad] e.2) := by
      simp only [heawoodEdges, List.forall_mem_cons, List.not_mem_nil, false_implies,
        implies_true, and_true]
      and_intros
      all_goals first
        | assumption
        | exact (by assumption : G.Adj _ _).symm
    have hadj : ∀ i j, SimpleGraph.heawoodGraph.Adj i j →
        G.Adj (![a, tab, b, tbc, c, tac, sac, tbd, d, tcd, sab, jd, sbc, tad] i)
          (![a, tab, b, tbc, c, tac, sac, tbd, d, tcd, sab, jd, sbc, tad] j) := by
      intro i j h
      rcases heawoodGraph_adj i j h with h' | h'
      · exact key _ h'
      · exact (key _ h').symm
    obtain ⟨iso⟩ := nonempty_iso_of_injective_hom (H := SimpleGraph.heawoodGraph)
      (fun i => SimpleGraph.isRegularOfDegree_heawoodGraph i) 0 hG _ hinj hadj
    exact ⟨iso⟩

/-- **Theorem 4.2.** A connected cubic graph of girth at least five that is neither the Petersen
graph nor the Heawood graph has a minimum set without terminal packets. -/
theorem exists_minimumSet_noTerminalPacket (hG : IsCubicGirthFive G) (hP : ¬ IsPetersen G)
    (hH : ¬ IsHeawood G) : ∃ A, IsMinimumSet G A ∧ ∀ Q, ¬ IsTerminalPacket G A Q := by
  classical
  obtain ⟨A₀, hA₀⟩ := exists_isMinimumSet' hG
  obtain ⟨A, hAmem, hAmin⟩ := (univ.filter (IsMinimumSet G)).exists_min_image
    (fun B => (terminalPackets G B).ncard) ⟨A₀, by simpa using hA₀⟩
  have hA : IsMinimumSet G A := (mem_filter.mp hAmem).2
  refine ⟨A, hA, fun Q hQ => ?_⟩
  rcases isPetersen_or_isHeawood_of_isTerminalPacket hG hA
      (fun B hB => hAmin B (by simpa using hB)) hQ with h | h
  · exact hP h
  · exact hH h

end FaithfulUnitDistance
