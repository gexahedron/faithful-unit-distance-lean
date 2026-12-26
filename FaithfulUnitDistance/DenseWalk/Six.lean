module

public import FaithfulUnitDistance.DenseWalk.SixAux

@[expose] public section

/-!
# Pairs all of whose participating positions are own (Section 7.3: (45), Lemma 7.5)

For six consecutive positions `Ω = {p, …, p + 5}` the offset of `p + k` is `k`; `offsets p C` is the
set of offsets of the positions in `Ω` occupied by anchors of `C`.

## Lean route

* (45): along steps of one sign `u_{p+k} = u_p ζ^k` with `ζ² = ζ - 1` (`SixAux.u0_add`), and
  `ζ^k = A_k + B_k ζ` with integer tables `hexA`, `hexB`; a sum over `D ⊆ {0, …, 5}` vanishes iff
  both integer sums vanish (`SixAux.sum_u0_add_eq_zero_iff`, using `Im ζ ≠ 0`). The table itself
  (`hex_table`) is checked by `decide` over the 64 subsets, instead of the paper's argument about
  opposite and `120°`-rotated vectors.
* Lemma 7.5 follows the paper. The lengths (`six_lengths`) come from counting own positions
  (`card_Icc_own_le`) with `card_own_inner_le` (`≤ 8`, disjoint pairs) and
  `card_own_inner_le_of_common` (`≤ 5`); the exclusion of (T2) with `j = 2` and (T3) with `j = 3`
  is `six_not_short`. The zero sums (`pair_sum_eq`, `six_U0`, `six_T2`, `six_T3`) use the span
  criterion through `W_y + W_{y'} = 0`. For (T3), the paper's "only `u_5 = -u_0`" step is the
  finite check `hex_T3` (by `decide`). The partition into two sets of (45) is `six_core`, and the
  finite facts about (45) used in cases (I)/(II) (`zeroSets_four_12`, `zeroSets_split`, …) are
  proved by `decide`. Case (I) is `six_caseI_core`, case (II) `six_caseII_core`,
  `six_caseII_unif` and its exclusion for the turning types `six_caseII_turn`. The final case split
  over the six types is `six_U0`, …, `six_T3`, assembled by `six_finish`.
* The statement of `six` uses the type `T` obtained from Lemma 6.4 (`pairList_iff`); the table
  `SixTable` records `j - i` (or `j`), `p` and the participating positions outside `Ω`.
-/

namespace FaithfulUnitDistance

namespace DenseSetting

open SimpleGraph Finset Complex Filter Topology
open scoped InnerProductSpace ComplexConjugate

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
  {ι : Type*} [Fintype ι] (S : DenseSetting G ι)

/-- **(45)** The non-empty proper subsets of `{0, …, 5}` whose hexagon directions have sum
zero. -/
def zeroSets : Finset (Finset ℕ) :=
  {{0, 3}, {1, 4}, {2, 5}, {0, 2, 4}, {1, 3, 5}, {0, 1, 3, 4}, {1, 2, 4, 5}, {0, 2, 3, 5}}

/-- The table (45) in terms of the integer coefficients of `hex_sum`. -/
theorem hex_table : ∀ D ∈ (range 6).powerset, D.Nonempty → D ≠ range 6 →
    ((∑ k ∈ D, hexA k = 0 ∧ ∑ k ∈ D, hexB k = 0) ↔ D ∈ zeroSets) := by
  decide

/-- **(45)** If all steps between elements of `Ω` have the same sign, the vectors
`u_p, …, u_{p+5}` are the six directions of a regular hexagon in cyclic order, and a non-empty
proper subset of the offsets has vector sum zero iff it is one of `zeroSets`. -/
theorem sum_eq_zero_iff_mem_zeroSets {p : ℕ} (hp : p + 5 ≤ S.m)
    (hunif : ∀ k, p ≤ k → k < p + 5 → S.σ k = S.σ p) {D : Finset ℕ} (hD : D ⊆ range 6)
    (hne : D.Nonempty) (hD6 : D ≠ range 6) :
    ∑ k ∈ D, S.u0 (p + k) = 0 ↔ D ∈ zeroSets := by
  have _hp := hp
  rw [S.sum_u0_add_eq_zero_iff le_rfl hunif hD]
  exact hex_table D (Finset.mem_powerset.2 hD) hne hD6

/-- The offsets of the positions in `Ω = {p, …, p + 5}` occupied by anchors of `C`. -/
noncomputable def offsets (p : ℕ) (C : Finset V) : Finset ℕ :=
  open Classical in (range 6).filter (fun k => ∃ y ∈ C, S.Occupies y (p + k))

/-- The rows of the table of Lemma 7.5: `j - i` (or `j`), the first element `p` of `Ω`, and the
participating positions outside `Ω`. -/
def SixTable (T : PairType) (i j p : ℕ) (out : Finset ℕ) : Prop :=
  match T with
  | .U0 => j - i = 6 ∧ p = i ∧ out = {j}
  | .U1 => j - i = 7 ∧ p = i + 1 ∧ out = ∅
  | .U5 => j - i = 5 ∧ p = i ∧ out = ∅
  | .T1 => j = 7 ∧ p = 2 ∧ out = ∅
  | .T2 => j = 8 ∧ p = 2 ∧ out = {0, 8}
  | .T3 => j = 9 ∧ p = 2 ∧ out = {0, 8}

/-- The position of the terminal of `P` adjacent to the anchor pair `C`: `0` for `{a, a'}` and
`m` for `{b, b'}`. -/
def termPos (C : Finset V) : ℕ := if C = {S.a, S.a'} then 0 else S.m

/-- Case (I) of Lemma 7.5. -/
def SixCaseI (T : PairType) (i j p : ℕ) : Prop :=
  ∃ C ∈ ({{S.a, S.a'}, {S.b, S.b'}} : Finset (Finset V)),
    (S.offsets p C).card = 4 ∧
    (∀ y ∈ C, S.IsSaturated y ∧ ((Icc p (p + 5)).filter (S.Occupies y)).card = 2) ∧
    S.termPos C ∉ Icc p (p + 5) ∧ S.termPos C ∉ S.partSet i j ∧
    ((T = .T2 ∨ T = .T3) → C = {S.b, S.b'}) ∧
    (T = .U0 → S.offsets p C = {1, 2, 4, 5})

/-- Case (II) of Lemma 7.5: `y` occupies the offsets `0, 4`, `z` (of the other pair) the offsets
`1, 5`, the other anchors `y'`, `z'` of their pairs the offsets `2` and `3`, and
`u_{t_y} = ±u_{p+2}`, `u_{t_z} = ±u_{p+3}`. -/
def SixCaseII (T : PairType) (p : ℕ) : Prop :=
  (T = .U1 ∨ T = .U5) ∧ 0 ∉ Icc p (p + 5) ∧ S.m ∉ Icc p (p + 5) ∧
    ∃ y y' z z' : V,
      ((({y, y'} : Finset V) = {S.a, S.a'} ∧ ({z, z'} : Finset V) = {S.b, S.b'}) ∨
        (({y, y'} : Finset V) = {S.b, S.b'} ∧ ({z, z'} : Finset V) = {S.a, S.a'})) ∧
      S.anc p = y ∧ S.anc (p + 4) = y ∧ S.anc (p + 1) = z ∧ S.anc (p + 5) = z ∧
      S.anc (p + 2) = y' ∧ S.anc (p + 3) = z' ∧
      (S.u0 (S.termPos {y, y'}) = S.u0 (p + 2) ∨ S.u0 (S.termPos {y, y'}) = -S.u0 (p + 2)) ∧
      (S.u0 (S.termPos {z, z'}) = S.u0 (p + 3) ∨ S.u0 (S.termPos {z, z'}) = -S.u0 (p + 3))

/-! ### Finite facts on the zero sets -/

theorem zeroSets_four_12 : ∀ D ∈ zeroSets, D.card = 4 → 1 ∈ D ∨ 2 ∈ D := by decide

theorem zeroSets_four_34 : ∀ D ∈ zeroSets, D.card = 4 → 3 ∈ D ∨ 4 ∈ D := by decide

theorem zeroSets_four_45 : ∀ D ∈ zeroSets, 0 ∈ D → D.card = 4 → 4 ∈ D ∨ 5 ∈ D := by decide

theorem zeroSets_three_0 : ∀ D ∈ zeroSets, 0 ∈ D → D.card = 3 → D = {0, 2, 4} := by decide

theorem zeroSets_two_0 : ∀ D ∈ zeroSets, 0 ∈ D → D.card ≠ 3 → D.card ≠ 4 → D = {0, 3} := by
  decide

theorem zeroSets_split : ∀ D ∈ zeroSets, ∀ E ∈ zeroSets, Disjoint D E → D ∪ E = range 6 →
    D.card = 4 ∨ E.card = 4 ∨ (D = {0, 2, 4} ∧ E = {1, 3, 5}) ∨
      (D = {1, 3, 5} ∧ E = {0, 2, 4}) := by
  decide

/-- Used for type (T3): `u₀ (1 + ∑_{k ∈ D} ζ^k) ≠ 0` for `0 ∈ D`, `|D| ≤ 3`. -/
theorem hex_T3 : ∀ D ∈ (range 6).powerset, 0 ∈ D → D.card ≤ 3 →
    ¬ (∑ k ∈ D, hexA k = -1 ∧ ∑ k ∈ D, hexB k = 0) := by
  decide

/-! ### Offsets -/

theorem mem_offsets {p : ℕ} {C : Finset V} {k : ℕ} :
    k ∈ S.offsets p C ↔ k < 6 ∧ ∃ y ∈ C, S.Occupies y (p + k) := by
  unfold offsets; rw [Finset.mem_filter, Finset.mem_range]

theorem offsets_subset (p : ℕ) (C : Finset V) : S.offsets p C ⊆ range 6 := fun _ hk =>
  Finset.mem_range.2 (S.mem_offsets.1 hk).1

theorem mem_offsets_iff (hd : Disjoint ({S.a, S.a'} : Finset V) {S.b, S.b'}) {C : Finset V}
    (hC : C = {S.a, S.a'} ∨ C = {S.b, S.b'}) {p : ℕ} (hp : p + 5 ≤ S.m) {k : ℕ} :
    k ∈ S.offsets p C ↔ k < 6 ∧ S.anc (p + k) ∈ C := by
  rw [S.mem_offsets]
  constructor
  · rintro ⟨hk, h⟩; exact ⟨hk, (S.occupies_pair_iff hd hC (by omega)).1 h⟩
  · rintro ⟨hk, h⟩; exact ⟨hk, (S.occupies_pair_iff hd hC (by omega)).2 h⟩

theorem pair_ne (hd : Disjoint ({S.a, S.a'} : Finset V) {S.b, S.b'}) :
    ({S.a, S.a'} : Finset V) ≠ {S.b, S.b'} := fun h => by
  have : S.a ∈ ({S.b, S.b'} : Finset V) := h ▸ (by simp)
  exact Finset.disjoint_left.1 hd (by simp) this

theorem termPos_A : S.termPos {S.a, S.a'} = 0 := by simp [termPos]

theorem termPos_B (hd : Disjoint ({S.a, S.a'} : Finset V) {S.b, S.b'}) :
    S.termPos {S.b, S.b'} = S.m := by
  simp [termPos, (S.pair_ne hd).symm]

theorem anc_not_mem_A {l : ℕ} (hl : l = 1 ∨ l = 2) (hlm : l < S.m) :
    S.anc l ∉ ({S.a, S.a'} : Finset V) := by
  have := S.near_zero hl hlm
  simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
  exact this

theorem anc_not_mem_B {l : ℕ} (hl : l + 1 = S.m ∨ l + 2 = S.m) (h0 : 0 < l) :
    S.anc l ∉ ({S.b, S.b'} : Finset V) := by
  have := S.near_last hl h0
  simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
  exact this

theorem a_mem_A : S.a ∈ ({S.a, S.a'} : Finset V) := by simp
theorem b_mem_B : S.b ∈ ({S.b, S.b'} : Finset V) := by simp

/-- The positions of `Ω` occupied by an anchor pair of `P` number at most five. -/
theorem card_offsets_le_five (hd : Disjoint ({S.a, S.a'} : Finset V) {S.b, S.b'})
    {C : Finset V} (hC : C = {S.a, S.a'} ∨ C = {S.b, S.b'}) {p : ℕ} (hp : p + 5 ≤ S.m) :
    (S.offsets p C).card ≤ 5 := by
  set O := S.offsets p C with hO
  have hfilt := Finset.card_filter_add_card_filter_not
    (s := O) (p := fun k => 0 < p + k ∧ p + k < S.m)
  have hin : (O.filter (fun k => 0 < p + k ∧ p + k < S.m)).card ≤ 4 := by
    have hinj : Function.Injective (fun k : ℕ => p + k) := fun a b h => by simpa using h
    rw [← Finset.card_image_of_injective _ hinj]
    have hmem : ∀ l ∈ (O.filter (fun k => 0 < p + k ∧ p + k < S.m)).image (fun k => p + k),
        0 < l ∧ l < S.m ∧ S.anc l ∈ C := by
      intro l hl
      obtain ⟨k, hk, rfl⟩ := Finset.mem_image.1 hl
      obtain ⟨hkO, h0, hm⟩ := Finset.mem_filter.1 hk
      exact ⟨h0, hm, ((S.mem_offsets_iff hd hC hp).1 hkO).2⟩
    rcases hC with rfl | rfl
    · exact S.card_inner_pair_le_four (Or.inl rfl) S.N_zero (fun l hl => by
        obtain ⟨h0, hm, h⟩ := hmem l hl
        exact ⟨h0, hm, by simpa using h⟩)
    · exact S.card_inner_pair_le_four (Or.inr rfl) S.N_last (fun l hl => by
        obtain ⟨h0, hm, h⟩ := hmem l hl
        exact ⟨h0, hm, by simpa using h⟩)
  have hout : (O.filter (fun k => ¬ (0 < p + k ∧ p + k < S.m))).card ≤ 1 := by
    rw [Finset.card_le_one]
    intro k₁ hk₁ k₂ hk₂
    obtain ⟨hk₁O, hk₁'⟩ := Finset.mem_filter.1 hk₁
    obtain ⟨hk₂O, hk₂'⟩ := Finset.mem_filter.1 hk₂
    have h1 := (S.mem_offsets_iff hd hC hp).1 hk₁O
    have h2 := (S.mem_offsets_iff hd hC hp).1 hk₂O
    -- a non-inner position of `Ω` is `0` or `m`, and only one of them belongs to `C`
    have key : ∀ k, k < 6 → S.anc (p + k) ∈ C → ¬ (0 < p + k ∧ p + k < S.m) →
        (C = {S.a, S.a'} ∧ p + k = 0) ∨ (C = {S.b, S.b'} ∧ p + k = S.m) := by
      intro k hk hkC hni
      have hpk : p + k = 0 ∨ p + k = S.m := by omega
      rcases hpk with h0 | hm
      · rw [h0, S.s7_anc_zero] at hkC
        rcases hC with rfl | rfl
        · exact Or.inl ⟨rfl, h0⟩
        · exact absurd hkC (Finset.disjoint_left.1 hd S.a_mem_A)
      · rw [hm, S.s7_anc_last] at hkC
        rcases hC with rfl | rfl
        · exact absurd S.b_mem_B (Finset.disjoint_left.1 hd hkC)
        · exact Or.inr ⟨rfl, hm⟩
    rcases key k₁ h1.1 h1.2 hk₁' with ⟨hc1, e1⟩ | ⟨hc1, e1⟩ <;>
      rcases key k₂ h2.1 h2.2 hk₂' with ⟨hc2, e2⟩ | ⟨hc2, e2⟩
    · omega
    · exact absurd (hc1.symm.trans hc2) (S.pair_ne hd)
    · exact absurd (hc2.symm.trans hc1) (S.pair_ne hd)
    · omega
  omega

/-! ### The common part of Lemma 7.5 -/

/-- The offset sets of the two pairs partition `{0, …, 5}` into two zero sets. -/
theorem six_core (hd : Disjoint ({S.a, S.a'} : Finset V) {S.b, S.b'}) {p : ℕ}
    (hp : p + 5 ≤ S.m) (hunif : ∀ k, p ≤ k → k < p + 5 → S.σ k = S.σ p)
    (hown : ∀ k < 6, S.IsOwn (p + k))
    (hA : ∑ k ∈ S.offsets p {S.a, S.a'}, S.u0 (p + k) = 0)
    (hB : ∑ k ∈ S.offsets p {S.b, S.b'}, S.u0 (p + k) = 0) :
    Disjoint (S.offsets p {S.a, S.a'}) (S.offsets p {S.b, S.b'}) ∧
      S.offsets p {S.a, S.a'} ∪ S.offsets p {S.b, S.b'} = range 6 ∧
      S.offsets p {S.a, S.a'} ∈ zeroSets ∧ S.offsets p {S.b, S.b'} ∈ zeroSets := by
  have hdisj : Disjoint (S.offsets p {S.a, S.a'}) (S.offsets p {S.b, S.b'}) := by
    rw [Finset.disjoint_left]
    intro k hkA hkB
    exact Finset.disjoint_left.1 hd ((S.mem_offsets_iff hd (Or.inl rfl) hp).1 hkA).2
      ((S.mem_offsets_iff hd (Or.inr rfl) hp).1 hkB).2
  have hunion : S.offsets p {S.a, S.a'} ∪ S.offsets p {S.b, S.b'} = range 6 := by
    ext k
    simp only [Finset.mem_union, Finset.mem_range]
    constructor
    · rintro (h | h)
      · exact (S.mem_offsets.1 h).1
      · exact (S.mem_offsets.1 h).1
    · intro hk
      have := hown k hk
      simp only [IsOwn, AP, Finset.mem_insert, Finset.mem_singleton] at this
      rcases this with h | h | h | h
      · exact Or.inl ((S.mem_offsets_iff hd (Or.inl rfl) hp).2 ⟨hk, by rw [h]; simp⟩)
      · exact Or.inl ((S.mem_offsets_iff hd (Or.inl rfl) hp).2 ⟨hk, by rw [h]; simp⟩)
      · exact Or.inr ((S.mem_offsets_iff hd (Or.inr rfl) hp).2 ⟨hk, by rw [h]; simp⟩)
      · exact Or.inr ((S.mem_offsets_iff hd (Or.inr rfl) hp).2 ⟨hk, by rw [h]; simp⟩)
  have h5A := S.card_offsets_le_five hd (Or.inl rfl) hp
  have h5B := S.card_offsets_le_five hd (Or.inr rfl) hp
  have hcard := Finset.card_union_of_disjoint hdisj
  rw [hunion, Finset.card_range] at hcard
  have hneA : (S.offsets p {S.a, S.a'}).Nonempty := Finset.card_pos.1 (by omega)
  have hneB : (S.offsets p {S.b, S.b'}).Nonempty := Finset.card_pos.1 (by omega)
  have hA6 : S.offsets p {S.a, S.a'} ≠ range 6 := fun h' => by
    rw [h', Finset.card_range] at h5A; omega
  have hB6 : S.offsets p {S.b, S.b'} ≠ range 6 := fun h' => by
    rw [h', Finset.card_range] at h5B; omega
  exact ⟨hdisj, hunion,
    (S.sum_eq_zero_iff_mem_zeroSets hp hunif (S.offsets_subset p _) hneA hA6).1 hA,
    (S.sum_eq_zero_iff_mem_zeroSets hp hunif (S.offsets_subset p _) hneB hB6).1 hB⟩

/-- An anchor pair with four offsets: its terminal is not in `Ω`, and each of its anchors
occupies two inner positions of `Ω` and is saturated. -/
theorem six_caseI_core (hd : Disjoint ({S.a, S.a'} : Finset V) {S.b, S.b'}) {p : ℕ}
    (hp : p + 5 ≤ S.m) {C : Finset V} (hC : C = {S.a, S.a'} ∨ C = {S.b, S.b'})
    (hCz : S.offsets p C ∈ zeroSets) (h4 : (S.offsets p C).card = 4) :
    S.termPos C ∉ Icc p (p + 5) ∧
      ∀ y ∈ C, S.IsSaturated y ∧ ((Icc p (p + 5)).filter (S.Occupies y)).card = 2 := by
  have hterm : S.termPos C ∉ Icc p (p + 5) := by
    intro hmem
    rcases hC with rfl | rfl
    · rw [S.termPos_A] at hmem
      have hp0 : p = 0 := by simp only [Finset.mem_Icc] at hmem; omega
      subst hp0
      rcases zeroSets_four_12 _ hCz h4 with h1 | h1
      · have := ((S.mem_offsets_iff hd (Or.inl rfl) hp).1 h1).2
        rw [zero_add] at this
        exact S.anc_not_mem_A (Or.inl rfl) (by omega) this
      · have := ((S.mem_offsets_iff hd (Or.inl rfl) hp).1 h1).2
        rw [zero_add] at this
        exact S.anc_not_mem_A (Or.inr rfl) (by omega) this
    · rw [S.termPos_B hd] at hmem
      have hpm : S.m = p + 5 := by simp only [Finset.mem_Icc] at hmem; omega
      rcases zeroSets_four_34 _ hCz h4 with h1 | h1
      · have := ((S.mem_offsets_iff hd (Or.inr rfl) hp).1 h1).2
        exact S.anc_not_mem_B (Or.inr (by omega)) (by omega) this
      · have := ((S.mem_offsets_iff hd (Or.inr rfl) hp).1 h1).2
        exact S.anc_not_mem_B (Or.inl (by omega)) (by omega) this
  refine ⟨hterm, ?_⟩
  -- the positions of `C` in `Ω` are inner
  have hinner : ∀ y ∈ C, ∀ l ∈ Icc p (p + 5), S.Occupies y l →
      0 < l ∧ l < S.m ∧ S.anc l = y := by
    intro y hy l hl hocc
    rcases Nat.eq_zero_or_pos l with rfl | h0
    · exfalso
      have hyA : y ∈ ({S.a, S.a'} : Finset V) := by
        rcases S.occupies_zero_iff.1 hocc with rfl | rfl <;> simp
      rcases hC with rfl | rfl
      · rw [S.termPos_A] at hterm; exact hterm hl
      · exact Finset.disjoint_left.1 hd hyA hy
    rcases Nat.lt_or_ge l S.m with hm | hm
    · exact ⟨h0, hm, ((S.occupies_iff_anc h0 hm).1 hocc).symm⟩
    · exfalso
      have hlm : l = S.m := le_antisymm hocc.1 hm
      subst hlm
      have hyB : y ∈ ({S.b, S.b'} : Finset V) := by
        rcases S.occupies_last_iff.1 hocc with rfl | rfl <;> simp
      rcases hC with rfl | rfl
      · exact Finset.disjoint_left.1 hd hy hyB
      · rw [S.termPos_B hd] at hterm; exact hterm hl
  -- counting
  have hcount : ∀ {t : ℕ} (ht : t = 0 ∨ t = S.m) {y₁ y₂ : V},
      N G S.A (S.s t) = {y₁, y₂} → C = {y₁, y₂} →
      ∀ y ∈ C, S.IsSaturated y ∧ ((Icc p (p + 5)).filter (S.Occupies y)).card = 2 := by
    intro t ht y₁ y₂ hN hCy
    have hL : ∀ y ∈ C, ((Icc p (p + 5)).filter (S.Occupies y)).card ≤ 2 ∧
        (((Icc p (p + 5)).filter (S.Occupies y)).card = 2 → S.IsSaturated y) := by
      intro y hy
      refine S.card_inner_le_two ht (by rw [hN, ← hCy]; exact hy) (fun l hl => ?_)
      obtain ⟨hlI, hocc⟩ := Finset.mem_filter.1 hl
      exact hinner y hy l hlI hocc
    have hy₁ : y₁ ∈ C := by rw [hCy]; simp
    have hy₂ : y₂ ∈ C := by rw [hCy]; simp
    have himg : (S.offsets p C).image (fun k => p + k) ⊆
        (Icc p (p + 5)).filter (S.Occupies y₁) ∪ (Icc p (p + 5)).filter (S.Occupies y₂) := by
      intro l hl
      obtain ⟨k, hk, rfl⟩ := Finset.mem_image.1 hl
      obtain ⟨hk6, y, hy, hocc⟩ := S.mem_offsets.1 hk
      have hkI : p + k ∈ Icc p (p + 5) := Finset.mem_Icc.2 ⟨by omega, by omega⟩
      rw [hCy] at hy
      simp only [Finset.mem_insert, Finset.mem_singleton] at hy
      rcases hy with rfl | rfl
      · exact Finset.mem_union_left _ (Finset.mem_filter.2 ⟨hkI, hocc⟩)
      · exact Finset.mem_union_right _ (Finset.mem_filter.2 ⟨hkI, hocc⟩)
    have hinj : Function.Injective (fun k : ℕ => p + k) := fun a b h => by simpa using h
    have h4' := Finset.card_le_card himg
    rw [Finset.card_image_of_injective _ hinj, h4] at h4'
    have hu := Finset.card_union_le ((Icc p (p + 5)).filter (S.Occupies y₁))
      ((Icc p (p + 5)).filter (S.Occupies y₂))
    have e1 := hL y₁ hy₁
    have e2 := hL y₂ hy₂
    have c1 : ((Icc p (p + 5)).filter (S.Occupies y₁)).card = 2 := by omega
    have c2 : ((Icc p (p + 5)).filter (S.Occupies y₂)).card = 2 := by omega
    intro y hy
    rw [hCy] at hy
    simp only [Finset.mem_insert, Finset.mem_singleton] at hy
    rcases hy with rfl | rfl
    · exact ⟨e1.2 c1, c1⟩
    · exact ⟨e2.2 c2, c2⟩
  rcases hC with rfl | rfl
  · exact hcount (Or.inl rfl) S.N_zero rfl
  · exact hcount (Or.inr rfl) S.N_last rfl

/-- Three elements of a two-element set, consecutive ones different: the first and the last
are equal. -/
theorem eq_of_mem_pair_of_ne {α : Type*} [DecidableEq α] {e₁ e₂ x y z : α}
    (hx : x ∈ ({e₁, e₂} : Finset α)) (hy : y ∈ ({e₁, e₂} : Finset α))
    (hz : z ∈ ({e₁, e₂} : Finset α)) (hxy : x ≠ y) (hyz : y ≠ z) : x = z := by
  simp only [Finset.mem_insert, Finset.mem_singleton] at hx hy hz
  rcases hx with rfl | rfl <;> rcases hy with rfl | rfl <;> rcases hz with rfl | rfl <;>
    first | rfl | exact absurd rfl hxy | exact absurd rfl hyz

/-- Two different elements of a two-element set form the set. -/
theorem pair_eq_of_mem_of_ne {α : Type*} [DecidableEq α] {e₁ e₂ x y : α} (he : e₁ ≠ e₂)
    (hx : x ∈ ({e₁, e₂} : Finset α)) (hy : y ∈ ({e₁, e₂} : Finset α)) (hxy : x ≠ y) :
    ({x, y} : Finset α) = {e₁, e₂} := by
  simp only [Finset.mem_insert, Finset.mem_singleton] at hx hy
  rcases hx with rfl | rfl <;> rcases hy with rfl | rfl
  · exact absurd rfl hxy
  · rfl
  · exact Finset.pair_comm _ _
  · exact absurd rfl hxy

/-- Case (II) of Lemma 7.5, the common part: `Ω` contains no terminal, one anchor `y` occupies the
offsets `0, 4`, an anchor `z` of the other pair the offsets `1, 5`, and the offsets `2, 3` belong
to the other anchors `y'`, `z'` of their pairs. -/
theorem six_caseII_core (hd : Disjoint ({S.a, S.a'} : Finset V) {S.b, S.b'}) {p : ℕ}
    (hp : p + 5 ≤ S.m)
    (h3 : (S.offsets p {S.a, S.a'} = {0, 2, 4} ∧ S.offsets p {S.b, S.b'} = {1, 3, 5}) ∨
      (S.offsets p {S.a, S.a'} = {1, 3, 5} ∧ S.offsets p {S.b, S.b'} = {0, 2, 4})) :
    0 ∉ Icc p (p + 5) ∧ S.m ∉ Icc p (p + 5) ∧
      ∃ y y' z z' : V,
        ((({y, y'} : Finset V) = {S.a, S.a'} ∧ ({z, z'} : Finset V) = {S.b, S.b'}) ∨
          (({y, y'} : Finset V) = {S.b, S.b'} ∧ ({z, z'} : Finset V) = {S.a, S.a'})) ∧
        S.anc p = y ∧ S.anc (p + 4) = y ∧ S.anc (p + 1) = z ∧ S.anc (p + 5) = z ∧
        S.anc (p + 2) = y' ∧ S.anc (p + 3) = z' ∧ y ≠ y' ∧ z ≠ z' := by
  have memA := fun k => S.mem_offsets_iff hd (C := {S.a, S.a'}) (Or.inl rfl) hp (k := k)
  have memB := fun k => S.mem_offsets_iff hd (C := {S.b, S.b'}) (Or.inr rfl) hp (k := k)
  have h0 : 0 ∉ Icc p (p + 5) := by
    intro hmem
    have hp0 : p = 0 := by simp only [Finset.mem_Icc] at hmem; omega
    subst hp0
    have h0A : 0 ∈ S.offsets 0 {S.a, S.a'} := (memA 0).2 ⟨by norm_num, by
      rw [zero_add, S.s7_anc_zero]; simp⟩
    rcases h3 with ⟨hA, -⟩ | ⟨hA, -⟩
    · have : 2 ∈ S.offsets 0 {S.a, S.a'} := by rw [hA]; simp
      have := ((memA 2).1 this).2
      rw [zero_add] at this
      exact S.anc_not_mem_A (Or.inr rfl) (by omega) this
    · rw [hA] at h0A; simp at h0A
  have hm : S.m ∉ Icc p (p + 5) := by
    intro hmem
    have hpm : S.m = p + 5 := by simp only [Finset.mem_Icc] at hmem; omega
    have h5B : 5 ∈ S.offsets p {S.b, S.b'} := (memB 5).2 ⟨by norm_num, by
      rw [← hpm, S.s7_anc_last]; simp⟩
    rcases h3 with ⟨-, hB⟩ | ⟨-, hB⟩
    · have : 3 ∈ S.offsets p {S.b, S.b'} := by rw [hB]; simp
      exact S.anc_not_mem_B (Or.inr (by omega)) (by omega) ((memB 3).1 this).2
    · rw [hB] at h5B; simp at h5B
  refine ⟨h0, hm, ?_⟩
  have hinner : ∀ k < 6, 0 < p + k ∧ p + k < S.m := by
    intro k hk
    constructor
    · by_contra h'; exact h0 (Finset.mem_Icc.2 ⟨by omega, by omega⟩)
    · by_contra h'; exact hm (Finset.mem_Icc.2 ⟨by omega, by omega⟩)
  have hne : ∀ k k', k < 6 → k' < 6 → k < k' → k' < k + 3 → S.anc (p + k) ≠ S.anc (p + k') := by
    intro k k' hk hk' hkk hkk' he
    have h1 := S.occupies_anc (l := p + k) (by omega)
    have h2 := S.occupies_anc (l := p + k') (by omega)
    rw [← he] at h2
    have := S.gap_three h1 h2 (by omega)
    omega
  -- the even and the odd offsets
  have structure_of : ∀ {E O : Finset V} {e₁ e₂ o₁ o₂ : V}, E = {e₁, e₂} → O = {o₁, o₂} →
      e₁ ≠ e₂ → o₁ ≠ o₂ →
      (∀ k ∈ ({0, 2, 4} : Finset ℕ), S.anc (p + k) ∈ E) →
      (∀ k ∈ ({1, 3, 5} : Finset ℕ), S.anc (p + k) ∈ O) →
      ({S.anc p, S.anc (p + 2)} : Finset V) = E ∧ S.anc (p + 4) = S.anc p ∧
        ({S.anc (p + 1), S.anc (p + 3)} : Finset V) = O ∧ S.anc (p + 5) = S.anc (p + 1) ∧
        S.anc p ≠ S.anc (p + 2) ∧ S.anc (p + 1) ≠ S.anc (p + 3) := by
    intro E O e₁ e₂ o₁ o₂ hE hO he ho hEv hOd
    have a0 := hEv 0 (by simp); have a2 := hEv 2 (by simp); have a4 := hEv 4 (by simp)
    have a1 := hOd 1 (by simp); have a3 := hOd 3 (by simp); have a5 := hOd 5 (by simp)
    rw [add_zero] at a0
    rw [hE] at a0 a2 a4
    rw [hO] at a1 a3 a5
    have n02 := hne 0 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    have n24 := hne 2 4 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    have n13 := hne 1 3 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    have n35 := hne 3 5 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    rw [add_zero] at n02
    refine ⟨?_, (eq_of_mem_pair_of_ne a0 a2 a4 n02 n24).symm, ?_,
      (eq_of_mem_pair_of_ne a1 a3 a5 n13 n35).symm, n02, n13⟩
    · rw [hE]; exact pair_eq_of_mem_of_ne he a0 a2 n02
    · rw [hO]; exact pair_eq_of_mem_of_ne ho a1 a3 n13
  rcases h3 with ⟨hA, hB⟩ | ⟨hA, hB⟩
  · obtain ⟨e1, e2, e3, e4, e5, e6⟩ := structure_of (E := {S.a, S.a'}) (O := {S.b, S.b'}) rfl rfl
      S.a_ne S.b_ne
      (fun k hk => ((memA k).1 (by rw [hA]; exact hk)).2)
      (fun k hk => ((memB k).1 (by rw [hB]; exact hk)).2)
    exact ⟨_, _, _, _, Or.inl ⟨e1, e3⟩, rfl, e2, rfl, e4, rfl, rfl, e5, e6⟩
  · obtain ⟨e1, e2, e3, e4, e5, e6⟩ := structure_of (E := {S.b, S.b'}) (O := {S.a, S.a'}) rfl rfl
      S.b_ne S.a_ne
      (fun k hk => ((memB k).1 (by rw [hB]; exact hk)).2)
      (fun k hk => ((memA k).1 (by rw [hA]; exact hk)).2)
    exact ⟨_, _, _, _, Or.inr ⟨e1, e3⟩, rfl, e2, rfl, e4, rfl, rfl, e5, e6⟩

/-! ### Loads over `Ω` -/

theorem pairLoad_add_apply (i j : ℕ) {y₁ y₂ : V} (hne : y₁ ≠ y₂) :
    S.pairLoad i j y₁ + S.pairLoad i j y₂ =
      ∑ l ∈ Icc i j, if S.anc l ∈ ({y₁, y₂} : Finset V) then S.c i j l • S.u0 l else 0 := by
  rw [S.pairLoad_apply, S.pairLoad_apply, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl (fun l _ => ?_)
  simp only [Finset.mem_insert, Finset.mem_singleton]
  split_ifs <;> simp_all

/-- Terms outside the participating positions vanish. -/
theorem sum_Icc_eq_sum_partSet (i j : ℕ) (F : ℕ → ℂ) (hF : ∀ l, S.c i j l = 0 → F l = 0) :
    ∑ l ∈ Icc i j, F l = ∑ l ∈ S.partSet i j, F l := by
  symm
  apply Finset.sum_subset
  · intro l hl; exact Finset.mem_Icc.2 (S.mem_partSet.1 hl).1
  · intro l hl hlP
    apply hF
    by_contra hc
    exact hlP (S.mem_partSet.2 ⟨Finset.mem_Icc.1 hl, hc⟩)

theorem sum_Icc_offsets (hd : Disjoint ({S.a, S.a'} : Finset V) {S.b, S.b'}) {C : Finset V}
    (hC : C = {S.a, S.a'} ∨ C = {S.b, S.b'}) {p : ℕ} (hp : p + 5 ≤ S.m) (f : ℕ → ℂ) :
    ∑ l ∈ Icc p (p + 5), (if S.anc l ∈ C then f l else 0) = ∑ k ∈ S.offsets p C, f (p + k) := by
  rw [← Finset.sum_filter]
  symm
  refine Finset.sum_nbij' (fun k => p + k) (fun l => l - p) ?_ ?_ ?_ ?_ ?_
  · intro k hk
    obtain ⟨hk6, hkC⟩ := (S.mem_offsets_iff hd hC hp).1 hk
    exact Finset.mem_filter.2 ⟨Finset.mem_Icc.2 ⟨by omega, by omega⟩, hkC⟩
  · intro l hl
    obtain ⟨hlI, hlC⟩ := Finset.mem_filter.1 hl
    have := Finset.mem_Icc.1 hlI
    exact (S.mem_offsets_iff hd hC hp).2 ⟨by omega, by rwa [Nat.add_sub_cancel' this.1]⟩
  · intro k _; simp
  · intro l hl
    have := Finset.mem_Icc.1 (Finset.mem_filter.1 hl).1
    omega
  · intro k _; rfl

theorem sum_Omega_const (hd : Disjoint ({S.a, S.a'} : Finset V) {S.b, S.b'}) {C : Finset V}
    (hC : C = {S.a, S.a'} ∨ C = {S.b, S.b'}) {p : ℕ} (hp : p + 5 ≤ S.m) {i j : ℕ} {c : ℝ}
    (hc : ∀ l ∈ Icc p (p + 5), S.c i j l = c) :
    ∑ l ∈ Icc p (p + 5), (if S.anc l ∈ C then S.c i j l • S.u0 l else 0) =
      c • ∑ k ∈ S.offsets p C, S.u0 (p + k) := by
  rw [Finset.sum_congr rfl (fun l hl => by rw [hc l hl]),
    S.sum_Icc_offsets hd hC hp (fun l => c • S.u0 l), Finset.smul_sum]

theorem sum_offsets_eq_zero_of_smul {p : ℕ} {C : Finset V} {c : ℝ} (hc : c = 1 ∨ c = -1)
    (h : c • ∑ k ∈ S.offsets p C, S.u0 (p + k) = 0) :
    ∑ k ∈ S.offsets p C, S.u0 (p + k) = 0 := by
  rcases hc with rfl | rfl
  · simpa using h
  · simpa using h

/-! ### Counting own positions -/

theorem card_Icc_own_le {lo hi : ℕ} (hhi : hi ≤ S.m) (hown : ∀ l ∈ Icc lo hi, S.IsOwn l) :
    (Icc lo hi).card ≤ ((Ioo 0 S.m).filter S.IsOwn).card + (if lo = 0 then 1 else 0) +
      (if hi = S.m then 1 else 0) := by
  have hsub : Icc lo hi ⊆ ((Ioo 0 S.m).filter S.IsOwn ∪ (if lo = 0 then {0} else ∅)) ∪
      (if hi = S.m then {S.m} else ∅) := by
    intro l hl
    have hl' := Finset.mem_Icc.1 hl
    rcases Nat.eq_zero_or_pos l with rfl | h0
    · have : lo = 0 := by omega
      simp [this]
    rcases Nat.lt_or_ge l S.m with hm | hm
    · exact Finset.mem_union_left _ (Finset.mem_union_left _
        (Finset.mem_filter.2 ⟨Finset.mem_Ioo.2 ⟨h0, hm⟩, hown l hl⟩))
    · have e1 : hi = S.m := by omega
      have e2 : l = S.m := by omega
      simp [e1, e2]
  calc _ ≤ _ := Finset.card_le_card hsub
    _ ≤ _ := Finset.card_union_le _ _
    _ ≤ _ := Nat.add_le_add (Finset.card_union_le _ _) le_rfl
    _ ≤ _ := by split_ifs <;> simp

theorem mem_B_of_own {l : ℕ} (hl : S.IsOwn l) (hA : S.anc l ∉ ({S.a, S.a'} : Finset V)) :
    S.anc l ∈ ({S.b, S.b'} : Finset V) := by
  simp only [IsOwn, AP, Finset.mem_insert, Finset.mem_singleton] at hl hA ⊢
  tauto

theorem mem_A_of_own {l : ℕ} (hl : S.IsOwn l) (hB : S.anc l ∉ ({S.b, S.b'} : Finset V)) :
    S.anc l ∈ ({S.a, S.a'} : Finset V) := by
  simp only [IsOwn, AP, Finset.mem_insert, Finset.mem_singleton] at hl hB ⊢
  tauto

omit [Fintype V] in
theorem eq_of_mem_sdiff_of_common {E F : Finset V} {e₁ e₂ : V} (hE : E = {e₁, e₂})
    (hc : ¬ Disjoint F E) {x y : V} (hx : x ∈ E) (hx' : x ∉ F) (hy : y ∈ E) (hy' : y ∉ F) :
    x = y := by
  obtain ⟨w, hwF, hwE⟩ := Finset.not_disjoint_iff.1 hc
  rw [hE] at hx hy hwE
  exact eq_of_mem_pair_of_ne hx hwE hy (fun h => hx' (h ▸ hwF)) (fun h => hy' (h ▸ hwF))

/-! ### The lengths (first part of the proof of Lemma 7.5) -/

/-- Types (T2) with `j = 2` and (T3) with `j = 3` do not occur. -/
theorem six_not_short {i j : ℕ} {α β : ℝ} (h : S.DegenPair i j α β) {T : PairType}
    (hT : S.HasType i j T) : (T = .T2 → j ≠ 2) ∧ (T = .T3 → j ≠ 3) := by
  constructor
  · rintro rfl rfl
    obtain ⟨hi0, hc, -⟩ := S.pairList_T2 h.two_le h.le_m hT
    subst hi0
    obtain ⟨-, -, hm3, -⟩ := S.turn_u0 h.two_le h.le_m hT.1
    have := h.coinc_row hc
    rw [S.s7_anc_zero] at this
    exact S.termRow_not_mem_rowSpan_zero S.a_mem_A (S.anc_not_mem_A (Or.inr rfl) (by omega)) this
  · rintro rfl rfl
    obtain ⟨hi0, -, -, -, h0, h1, h2, h3⟩ := S.pairList_T3 h.two_le h.le_m hT
    subst hi0
    obtain ⟨-, -, hm3, -, -, hu2, -⟩ := S.turn_u0 h.two_le h.le_m hT.1
    have hW : S.pairLoad 0 3 = termRow (S.u0 0) S.a (S.anc 2) := by
      unfold pairLoad termRow
      rw [show Icc 0 3 = {0, 1, 2, 3} by decide, Finset.sum_insert (by decide),
        Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton,
        h0, h1, h2 2 le_rfl (by norm_num), h3, S.s7_anc_zero, hu2]
      simp [sub_eq_add_neg]
    have := h.load_mem
    rw [hW] at this
    exact S.termRow_not_mem_rowSpan_zero S.a_mem_A (S.anc_not_mem_A (Or.inr rfl) (by omega)) this

/-- The anchor pairs are disjoint, and the lengths of the table of Lemma 7.5. -/
theorem six_lengths {i j : ℕ} {α β : ℝ} (h : S.DegenPair i j α β)
    (hown : ∀ l ∈ S.partSet i j, S.IsOwn l) {T : PairType} (hT : S.HasType i j T) :
    Disjoint ({S.a, S.a'} : Finset V) {S.b, S.b'} ∧
      (T = .U0 → j = i + 6) ∧ (T = .U1 → j = i + 7) ∧ (T = .U5 → j = i + 5) ∧
      (T = .T1 → j = 7) ∧ (T = .T2 → j = 8) ∧ (T = .T3 → j = 9) := by
  have hij := h.two_le
  have hjm := h.le_m
  obtain ⟨hIP, -, -⟩ := S.intervalI_spec h.two_le h.le_m hT
  have hIown : ∀ l ∈ intervalI T i j, S.IsOwn l := fun l hl => hown l (hIP l hl)
  obtain ⟨hn2, hn3⟩ := S.six_not_short h hT
  have h8 := S.card_own_inner_le
  by_cases hd : Disjoint ({S.a, S.a'} : Finset V) {S.b, S.b'}
  · refine ⟨hd, ?_⟩
    cases T with
    | U0 =>
      have hc := (S.pairList_U0 h.two_le h.le_m hT).1
      have hb := S.card_Icc_own_le (lo := i) (hi := j) hjm hIown
      have hnot : ¬ (i = 0 ∧ j = S.m) := by
        rintro ⟨rfl, rfl⟩
        have := S.terminals_linIndep (α := 1) (β := -1) (by
          unfold IsCoincident at hc; rw [hc]; simp)
        norm_num at this
      have h6 : (j - i) % 6 = 0 := hT.2
      rw [Nat.card_Icc] at hb
      refine ⟨fun _ => ?_, nofun, nofun, nofun,
        nofun, nofun⟩
      split_ifs at hb with e1 e2 <;> omega
    | U1 =>
      have hb := S.card_Icc_own_le (lo := i + 1) (hi := j - 1) (by omega) hIown
      have h6 : (j - i) % 6 = 1 := hT.2.1
      have h7 : 7 ≤ j - i := hT.2.2
      rw [Nat.card_Icc] at hb
      refine ⟨nofun, fun _ => ?_, nofun, nofun,
        nofun, nofun⟩
      split_ifs at hb with e1 e2 <;> omega
    | U5 =>
      have hb := S.card_Icc_own_le (lo := i) (hi := j) hjm hIown
      have h6 : (j - i) % 6 = 5 := hT.2
      rw [Nat.card_Icc] at hb
      refine ⟨nofun, nofun, fun _ => ?_, nofun,
        nofun, nofun⟩
      split_ifs at hb with e1 e2 <;> omega
    | T1 =>
      obtain ⟨h3, hi0, hm3, -⟩ := S.turn_u0 h.two_le h.le_m hT.1
      subst hi0
      have h61 : j % 6 = 1 := hT.2.1
      have hjm' : j < S.m := by
        rcases Nat.lt_or_ge j S.m with h' | h'
        · exact h'
        · have : j = S.m := le_antisymm hjm h'
          subst this; omega
      have hb := S.card_Icc_own_le (lo := 2) (hi := j) hjm hIown
      rw [Nat.card_Icc] at hb
      refine ⟨nofun, nofun, nofun, fun _ => ?_,
        nofun, nofun⟩
      split_ifs at hb with e1 e2 <;> omega
    | T2 =>
      obtain ⟨h3, hi0, hm3, -⟩ := S.turn_u0 h.two_le h.le_m hT.1
      subst hi0
      have h62 : j % 6 = 2 := hT.2
      have hj2 := hn2 rfl
      have hjm' : j < S.m := by
        rcases Nat.lt_or_ge j S.m with h' | h'
        · exact h'
        · have : j = S.m := le_antisymm hjm h'
          subst this; omega
      have hb := S.card_Icc_own_le (lo := 2) (hi := j) hjm hIown
      rw [Nat.card_Icc] at hb
      refine ⟨nofun, nofun, nofun,
        nofun, fun _ => ?_, nofun⟩
      split_ifs at hb with e1 e2 <;> omega
    | T3 =>
      obtain ⟨h3, hi0, hm3, -⟩ := S.turn_u0 h.two_le h.le_m hT.1
      subst hi0
      have h63 : j % 6 = 3 := hT.2
      have hj3 := hn3 rfl
      have hb := S.card_Icc_own_le (lo := 2) (hi := j - 1) (by omega) hIown
      rw [Nat.card_Icc] at hb
      refine ⟨nofun, nofun, nofun,
        nofun, nofun, fun _ => ?_⟩
      split_ifs at hb with e1 e2 <;> omega
  · exfalso
    have h5 := S.card_own_inner_le_of_common hd
    have hdB : ¬ Disjoint ({S.a, S.a'} : Finset V) {S.b, S.b'} := hd
    have hdA : ¬ Disjoint ({S.b, S.b'} : Finset V) {S.a, S.a'} := fun h' => hd h'.symm
    cases T with
    | U0 =>
      have hc := (S.pairList_U0 h.two_le h.le_m hT).1
      have hb := S.card_Icc_own_le (lo := i) (hi := j) hjm hIown
      have hnot : ¬ (i = 0 ∧ j = S.m) := by
        rintro ⟨rfl, rfl⟩
        have := S.terminals_linIndep (α := 1) (β := -1) (by
          unfold IsCoincident at hc; rw [hc]; simp)
        norm_num at this
      have h6 : (j - i) % 6 = 0 := hT.2
      rw [Nat.card_Icc] at hb
      split_ifs at hb with e1 e2 <;> omega
    | U1 =>
      have hb := S.card_Icc_own_le (lo := i + 1) (hi := j - 1) (by omega) hIown
      have h6 : (j - i) % 6 = 1 := hT.2.1
      have h7 : 7 ≤ j - i := hT.2.2
      rw [Nat.card_Icc] at hb
      split_ifs at hb with e1 e2 <;> omega
    | U5 =>
      have h6 : (j - i) % 6 = 5 := hT.2
      by_cases hi0 : i = 0
      · subst hi0
        have o1 := hIown 1 (Finset.mem_Icc.2 ⟨by omega, by omega⟩)
        have o2 := hIown 2 (Finset.mem_Icc.2 ⟨by omega, by omega⟩)
        have n1 := S.anc_not_mem_A (Or.inl rfl) (by omega)
        have n2 := S.anc_not_mem_A (Or.inr rfl) (by omega)
        have he := eq_of_mem_sdiff_of_common rfl hdB (S.mem_B_of_own o1 n1) n1
          (S.mem_B_of_own o2 n2) n2
        have g1 := S.occupies_anc (l := 1) (by omega)
        have g2 := S.occupies_anc (l := 2) (by omega)
        rw [← he] at g2
        have := S.gap_three g1 g2 (by norm_num)
        omega
      by_cases hjm' : j = S.m
      · subst hjm'
        have o1 := hIown (S.m - 1) (Finset.mem_Icc.2 ⟨by omega, by omega⟩)
        have o2 := hIown (S.m - 2) (Finset.mem_Icc.2 ⟨by omega, by omega⟩)
        have n1 := S.anc_not_mem_B (l := S.m - 1) (Or.inl (by omega)) (by omega)
        have n2 := S.anc_not_mem_B (l := S.m - 2) (Or.inr (by omega)) (by omega)
        have he := eq_of_mem_sdiff_of_common rfl hdA (S.mem_A_of_own o1 n1) n1
          (S.mem_A_of_own o2 n2) n2
        have g1 := S.occupies_anc (l := S.m - 2) (by omega)
        have g2 := S.occupies_anc (l := S.m - 1) (by omega)
        rw [he] at g2
        have := S.gap_three g1 g2 (by omega)
        omega
      have hb := S.card_Icc_own_le (lo := i) (hi := j) hjm hIown
      rw [Nat.card_Icc] at hb
      simp only [hi0, hjm', ↓reduceIte, add_zero] at hb
      omega
    | T1 =>
      obtain ⟨h3, hi0, hm3, -⟩ := S.turn_u0 h.two_le h.le_m hT.1
      subst hi0
      have h61 : j % 6 = 1 := hT.2.1
      have h7 : 7 ≤ j := hT.2.2
      have hb := S.card_Icc_own_le (lo := 2) (hi := j) hjm hIown
      rw [Nat.card_Icc] at hb
      split_ifs at hb with e1 e2 <;> omega
    | T2 =>
      obtain ⟨h3, hi0, hm3, -⟩ := S.turn_u0 h.two_le h.le_m hT.1
      subst hi0
      have h62 : j % 6 = 2 := hT.2
      have hj2 := hn2 rfl
      have hb := S.card_Icc_own_le (lo := 2) (hi := j) hjm hIown
      rw [Nat.card_Icc] at hb
      split_ifs at hb with e1 e2 <;> omega
    | T3 =>
      obtain ⟨h3, hi0, hm3, -⟩ := S.turn_u0 h.two_le h.le_m hT.1
      subst hi0
      have h63 : j % 6 = 3 := hT.2
      have hj3 := hn3 rfl
      have hb := S.card_Icc_own_le (lo := 2) (hi := j - 1) (by omega) hIown
      rw [Nat.card_Icc] at hb
      split_ifs at hb with e1 e2 <;> omega

/-! ### Hexagon identities -/

theorem stepRot_pow_three (s : ℝ) : s7_stepRot s ^ 3 = -1 := by
  linear_combination (s7_stepRot s + 1) * stepRot_sq s

theorem stepRot_pow_four (s : ℝ) : s7_stepRot s ^ 4 = -s7_stepRot s := by
  rw [pow_succ, stepRot_pow_three]; ring

theorem stepRot_pow_six (s : ℝ) : s7_stepRot s ^ 6 = 1 := by
  rw [show 6 = 3 * 2 by rfl, pow_mul, stepRot_pow_three]; norm_num

/-- `u_{p+q} + u_{p+q+4} = -u_{p+q+2}` along steps of one sign. -/
theorem u0_hex_opp {p : ℕ} (hunif : ∀ k, p ≤ k → k < p + 5 → S.σ k = S.σ p) {q : ℕ}
    (hq : q ≤ 1) : S.u0 (p + q) + S.u0 (p + (q + 4)) = -S.u0 (p + (q + 2)) := by
  rw [S.u0_add hunif q (by omega), S.u0_add hunif (q + 4) (by omega),
    S.u0_add hunif (q + 2) (by omega)]
  linear_combination (S.u0 p * s7_stepRot (S.σ p) ^ q *
    (s7_stepRot (S.σ p) ^ 2 + s7_stepRot (S.σ p) + 1)) * stepRot_sq (S.σ p)

/-- A combination `c₁ u + c₂ u ζ⁴` with `c₂ ≠ 0` is not a real multiple of `u ≠ 0`. -/
theorem real_combo_false {u : ℂ} (hu : u ≠ 0) (s : ℝ) {c₁ c₂ r : ℝ} (hc : c₂ ≠ 0)
    (h : c₁ • u + c₂ • (u * s7_stepRot s ^ 4) = r • u) : False := by
  rw [stepRot_pow_four] at h
  simp only [Complex.real_smul] at h
  have h' : u * (((c₁ - r : ℝ) : ℂ) + ((-c₂ : ℝ) : ℂ) * s7_stepRot s) = 0 := by
    push_cast; linear_combination h
  rcases mul_eq_zero.1 h' with h'' | h''
  · exact hu h''
  · exact hc (by linarith [(eq_zero_of_add_mul_eq_zero (stepRot_im_ne s) h'').2])

theorem compl_03 : ∀ D ∈ (range 6).powerset, Disjoint ({0, 3} : Finset ℕ) D →
    {0, 3} ∪ D = range 6 → D = {1, 2, 4, 5} := by decide

theorem compl_03' : ∀ D ∈ (range 6).powerset, Disjoint D ({0, 3} : Finset ℕ) →
    D ∪ {0, 3} = range 6 → D = {1, 2, 4, 5} := by decide

/-! ### Participating positions and loads -/

theorem partSet_eq_of {i j : ℕ} {X : Finset ℕ}
    (h : ∀ l, i ≤ l → l ≤ j → (S.c i j l ≠ 0 ↔ l ∈ X)) (hX : ∀ l ∈ X, i ≤ l ∧ l ≤ j) :
    S.partSet i j = X := by
  ext l
  rw [S.mem_partSet]
  constructor
  · rintro ⟨⟨h1, h2⟩, hc⟩; exact (h l h1 h2).1 hc
  · intro hl; obtain ⟨h1, h2⟩ := hX l hl; exact ⟨⟨h1, h2⟩, (h l h1 h2).2 hl⟩

theorem s7_sum_Icc_split {i j p : ℕ} {out : Finset ℕ}
    (hpart : S.partSet i j = Icc p (p + 5) ∪ out) (hdisj : Disjoint (Icc p (p + 5)) out)
    (F : ℕ → ℂ) (hF : ∀ l, S.c i j l = 0 → F l = 0) :
    ∑ l ∈ Icc i j, F l = ∑ l ∈ Icc p (p + 5), F l + ∑ l ∈ out, F l := by
  rw [S.sum_Icc_eq_sum_partSet i j F hF, hpart, Finset.sum_union hdisj]

/-- The span criterion for the load of a degenerate pair: `W_y + W_{y'} = 0` on an anchor pair. -/
theorem pair_sum_zero (hd : Disjoint ({S.a, S.a'} : Finset V) {S.b, S.b'}) {i j : ℕ} {α β : ℝ}
    (h : S.DegenPair i j α β) {C : Finset V} (hC : C = {S.a, S.a'} ∨ C = {S.b, S.b'}) :
    ∑ l ∈ Icc i j, (if S.anc l ∈ C then S.c i j l • S.u0 l else 0) = 0 := by
  obtain ⟨-, hsa, hsb, -, -⟩ := (S.span_criterion_disjoint hd _).1 h.load_mem
  rcases hC with rfl | rfl
  · rw [← S.pairLoad_add_apply i j S.a_ne]; exact hsa
  · rw [← S.pairLoad_add_apply i j S.b_ne]; exact hsb

theorem pair_sum_eq (hd : Disjoint ({S.a, S.a'} : Finset V) {S.b, S.b'}) {i j : ℕ} {α β : ℝ}
    (h : S.DegenPair i j α β) {p : ℕ} {out : Finset ℕ} (hp : p + 5 ≤ S.m)
    (hpart : S.partSet i j = Icc p (p + 5) ∪ out) (hdisj : Disjoint (Icc p (p + 5)) out)
    {c : ℝ} (hcΩ : ∀ l ∈ Icc p (p + 5), S.c i j l = c) {C : Finset V}
    (hC : C = {S.a, S.a'} ∨ C = {S.b, S.b'}) :
    c • ∑ k ∈ S.offsets p C, S.u0 (p + k) +
      ∑ l ∈ out, (if S.anc l ∈ C then S.c i j l • S.u0 l else 0) = 0 := by
  have h0 := S.pair_sum_zero hd h hC
  rwa [S.s7_sum_Icc_split hpart hdisj _ (fun l hl => by simp [hl]),
    S.sum_Omega_const hd hC hp hcΩ] at h0

/-- The load at an anchor occupying exactly two participating positions. -/
theorem load_two {i j p : ℕ} {out : Finset ℕ} (hpart : S.partSet i j = Icc p (p + 5) ∪ out)
    {y : V} {q₁ q₂ : ℕ} (hq : q₁ ≠ q₂) (h1 : q₁ ∈ Icc p (p + 5)) (h2 : q₂ ∈ Icc p (p + 5))
    (e1 : S.anc q₁ = y) (e2 : S.anc q₂ = y)
    (hother : ∀ l ∈ Icc p (p + 5) ∪ out, l ≠ q₁ → l ≠ q₂ → S.anc l ≠ y) :
    S.pairLoad i j y = S.c i j q₁ • S.u0 q₁ + S.c i j q₂ • S.u0 q₂ := by
  rw [S.pairLoad_apply, S.sum_Icc_eq_sum_partSet i j _ (fun l hl => by simp [hl]), hpart,
    Finset.sum_eq_add q₁ q₂ hq]
  · simp [e1, e2]
  · intro l hl hne; simp [hother l hl hne.1 hne.2]
  · intro hn; exact absurd (Finset.mem_union_left _ h1) hn
  · intro hn; exact absurd (Finset.mem_union_left _ h2) hn

/-- The span criterion at an anchor whose load is `±u_q`. -/
theorem pm_of_load (hd : Disjoint ({S.a, S.a'} : Finset V) {S.b, S.b'}) {W : V → ℂ}
    (hW : W ∈ S.rowSpan) {y y' : V} {C : Finset V} (hC : C = {S.a, S.a'} ∨ C = {S.b, S.b'})
    (hyC : ({y, y'} : Finset V) = C) {c : ℝ} (hc : c = 1 ∨ c = -1) {q : ℕ}
    (hWy : W y = c • S.u0 q) :
    S.u0 (S.termPos {y, y'}) = S.u0 q ∨ S.u0 (S.termPos {y, y'}) = -S.u0 q := by
  have hy : y ∈ C := by rw [← hyC]; simp
  rw [hyC]
  rcases hC with rfl | rfl
  · rw [S.termPos_A]
    obtain ⟨r, hr⟩ := S.span_at_a hd hW hy
    rw [hWy] at hr
    exact eq_or_eq_neg_of_smul_eq (S.norm_u0 0) (S.norm_u0 q) hc hr
  · rw [S.termPos_B hd]
    obtain ⟨r, hr⟩ := S.span_at_b hd hW hy
    rw [hWy] at hr
    exact eq_or_eq_neg_of_smul_eq (S.norm_u0 S.m) (S.norm_u0 q) hc hr

/-- Inner positions of an anchor pair: four at most, so `Ω` and one more inner position `q` of
the pair give at most four. -/
theorem card_offsets_add_one_le (hd : Disjoint ({S.a, S.a'} : Finset V) {S.b, S.b'})
    {C : Finset V} (hC : C = {S.a, S.a'} ∨ C = {S.b, S.b'}) {p : ℕ} (hp : p + 5 ≤ S.m)
    (hin : 0 < p ∧ p + 5 < S.m) {q : ℕ} (hq : p + 5 < q ∨ q < p) (hq0 : 0 < q)
    (hqm : q < S.m) (hqC : S.anc q ∈ C) : (S.offsets p C).card + 1 ≤ 4 := by
  have hnot : q ∉ (S.offsets p C).image (fun k => p + k) := by
    intro hmem
    obtain ⟨k, hk, hkq⟩ := Finset.mem_image.1 hmem
    have := (S.mem_offsets.1 hk).1
    omega
  have hinj : Function.Injective (fun k : ℕ => p + k) := fun a b h => by simpa using h
  have hcard : (insert q ((S.offsets p C).image (fun k => p + k))).card =
      (S.offsets p C).card + 1 := by
    rw [Finset.card_insert_of_notMem hnot, Finset.card_image_of_injective _ hinj]
  have hmem : ∀ l ∈ insert q ((S.offsets p C).image (fun k => p + k)),
      0 < l ∧ l < S.m ∧ S.anc l ∈ C := by
    intro l hl
    rcases Finset.mem_insert.1 hl with rfl | hl
    · exact ⟨hq0, hqm, hqC⟩
    · obtain ⟨k, hk, rfl⟩ := Finset.mem_image.1 hl
      obtain ⟨hk6, hkC⟩ := (S.mem_offsets_iff hd hC hp).1 hk
      exact ⟨by omega, by omega, hkC⟩
  rw [← hcard]
  rcases hC with rfl | rfl
  · exact S.card_inner_pair_le_four (Or.inl rfl) S.N_zero (fun l hl => by
      obtain ⟨h0, hm, h⟩ := hmem l hl
      exact ⟨h0, hm, by simpa using h⟩)
  · exact S.card_inner_pair_le_four (Or.inr rfl) S.N_last (fun l hl => by
      obtain ⟨h0, hm, h⟩ := hmem l hl
      exact ⟨h0, hm, by simpa using h⟩)

/-! ### Assembling the conclusion -/

/-- The conclusion of Lemma 7.5 after the disjointness of the anchor pairs. -/
def SixConclusion (i j : ℕ) : Prop :=
  ∃ (T : PairType) (p : ℕ) (out : Finset ℕ), S.HasType i j T ∧ SixTable T i j p out ∧
    S.partSet i j = Icc p (p + 5) ∪ out ∧
    Disjoint (S.offsets p {S.a, S.a'}) (S.offsets p {S.b, S.b'}) ∧
    S.offsets p {S.a, S.a'} ∪ S.offsets p {S.b, S.b'} = range 6 ∧
    S.offsets p {S.a, S.a'} ∈ zeroSets ∧ S.offsets p {S.b, S.b'} ∈ zeroSets ∧
    (S.SixCaseI T i j p ∨ S.SixCaseII T p)

theorem six_finish (hd : Disjoint ({S.a, S.a'} : Finset V) {S.b, S.b'}) {i j p : ℕ}
    {T : PairType} {out : Finset ℕ} (hT : S.HasType i j T) (htab : SixTable T i j p out)
    (hpart : S.partSet i j = Icc p (p + 5) ∪ out) (hp : p + 5 ≤ S.m)
    (hunif : ∀ k, p ≤ k → k < p + 5 → S.σ k = S.σ p)
    (hA : ∑ k ∈ S.offsets p {S.a, S.a'}, S.u0 (p + k) = 0)
    (hB : ∑ k ∈ S.offsets p {S.b, S.b'}, S.u0 (p + k) = 0)
    (hown : ∀ k < 6, S.IsOwn (p + k))
    (hout : ∀ C : Finset V, (C = {S.a, S.a'} ∨ C = {S.b, S.b'}) → (S.offsets p C).card = 4 →
      S.termPos C ∉ out)
    (hTb : (T = .T2 ∨ T = .T3) → (S.offsets p {S.a, S.a'}).card ≠ 4)
    (hU0 : T = .U0 → ∀ C : Finset V, (C = {S.a, S.a'} ∨ C = {S.b, S.b'}) →
      (S.offsets p C).card = 4 → S.offsets p C = {1, 2, 4, 5})
    (hII : ((S.offsets p {S.a, S.a'} = {0, 2, 4} ∧ S.offsets p {S.b, S.b'} = {1, 3, 5}) ∨
      (S.offsets p {S.a, S.a'} = {1, 3, 5} ∧ S.offsets p {S.b, S.b'} = {0, 2, 4})) →
      S.SixCaseII T p) :
    S.SixConclusion i j := by
  obtain ⟨hdisj, hunion, hzA, hzB⟩ := S.six_core hd hp hunif hown hA hB
  refine ⟨T, p, out, hT, htab, hpart, hdisj, hunion, hzA, hzB, ?_⟩
  have caseI : ∀ C : Finset V, (C = {S.a, S.a'} ∨ C = {S.b, S.b'}) →
      S.offsets p C ∈ zeroSets → (S.offsets p C).card = 4 →
      ((T = .T2 ∨ T = .T3) → C = {S.b, S.b'}) → S.SixCaseI T i j p := by
    intro C hC hz h4 hTC
    obtain ⟨hterm, hsat⟩ := S.six_caseI_core hd hp hC hz h4
    refine ⟨C, ?_, h4, hsat, hterm, ?_, hTC, fun hU => hU0 hU C hC h4⟩
    · rcases hC with rfl | rfl <;> simp
    · rw [hpart, Finset.mem_union, not_or]; exact ⟨hterm, hout C hC h4⟩
  rcases zeroSets_split _ hzA _ hzB hdisj hunion with h4 | h4 | h3 | h3
  · exact Or.inl (caseI _ (Or.inl rfl) hzA h4 (fun hT' => absurd h4 (hTb hT')))
  · exact Or.inl (caseI _ (Or.inr rfl) hzB h4 (fun _ => rfl))
  · exact Or.inr (hII (Or.inl h3))
  · exact Or.inr (hII (Or.inr h3))

/-! ### Case (II) -/

/-- Case (II) for the types (U1), (U5). -/
theorem six_caseII_unif (hd : Disjoint ({S.a, S.a'} : Finset V) {S.b, S.b'}) {i j : ℕ}
    {α β : ℝ} (h : S.DegenPair i j α β) {p : ℕ} (hp : p + 5 ≤ S.m)
    (hunif : ∀ k, p ≤ k → k < p + 5 → S.σ k = S.σ p)
    (hpart : S.partSet i j = Icc p (p + 5) ∪ ∅) {c : ℝ} (hc : c = 1 ∨ c = -1)
    (hcΩ : ∀ l ∈ Icc p (p + 5), S.c i j l = c) {T : PairType} (hTU : T = .U1 ∨ T = .U5)
    (h3 : (S.offsets p {S.a, S.a'} = {0, 2, 4} ∧ S.offsets p {S.b, S.b'} = {1, 3, 5}) ∨
      (S.offsets p {S.a, S.a'} = {1, 3, 5} ∧ S.offsets p {S.b, S.b'} = {0, 2, 4})) :
    S.SixCaseII T p := by
  obtain ⟨h0, hm, y, y', z, z', hpair, ey, ey4, ez, ez5, ey', ez', hyy', hzz'⟩ :=
    S.six_caseII_core hd hp h3
  have key : ∀ {E F : Finset V}, Disjoint E F → ({y, y'} : Finset V) = E →
      ({z, z'} : Finset V) = F → y ≠ z ∧ y ≠ z' ∧ y' ≠ z ∧ y' ≠ z' := by
    intro E F hEF hE hF
    have hy : y ∈ E := by rw [← hE]; simp
    have hy' : y' ∈ E := by rw [← hE]; simp
    have hz : z ∈ F := by rw [← hF]; simp
    have hz' : z' ∈ F := by rw [← hF]; simp
    exact ⟨fun e => Finset.disjoint_left.1 hEF hy (by rw [e]; exact hz),
      fun e => Finset.disjoint_left.1 hEF hy (by rw [e]; exact hz'),
      fun e => Finset.disjoint_left.1 hEF hy' (by rw [e]; exact hz),
      fun e => Finset.disjoint_left.1 hEF hy' (by rw [e]; exact hz')⟩
  obtain ⟨hyz, hyz', hy'z, hy'z'⟩ : y ≠ z ∧ y ≠ z' ∧ y' ≠ z ∧ y' ≠ z' := by
    rcases hpair with ⟨hE, hF⟩ | ⟨hE, hF⟩
    · exact key hd hE hF
    · exact key hd.symm hE hF
  have hW := h.load_mem
  have hmem : ∀ k ≤ 5, p + k ∈ Icc p (p + 5) := fun k hk =>
    Finset.mem_Icc.2 ⟨by omega, by omega⟩
  have hcases : ∀ l ∈ Icc p (p + 5) ∪ ∅, ∃ k ≤ 5, l = p + k := by
    intro l hl
    rw [Finset.union_empty] at hl
    have := Finset.mem_Icc.1 hl
    exact ⟨l - p, by omega, by omega⟩
  have hp0 : p ∈ Icc p (p + 5) := Finset.mem_Icc.2 ⟨le_rfl, by omega⟩
  have hWy : S.pairLoad i j y = (-c) • S.u0 (p + 2) := by
    rw [S.load_two hpart (q₁ := p) (q₂ := p + 4) (by omega) hp0 (hmem 4 (by omega)) ey ey4 ?_]
    · rw [hcΩ p hp0, hcΩ (p + 4) (hmem 4 (by omega)), ← smul_add]
      have := S.u0_hex_opp hunif (q := 0) (by omega)
      simp only [add_zero, zero_add] at this
      rw [this, smul_neg, neg_smul]
    · intro l hl hn1 hn2
      obtain ⟨k, hk, rfl⟩ := hcases l hl
      have : k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 5 := by omega
      rcases this with rfl | rfl | rfl | rfl
      · rw [ez]; exact Ne.symm hyz
      · rw [ey']; exact Ne.symm hyy'
      · rw [ez']; exact Ne.symm hyz'
      · rw [ez5]; exact Ne.symm hyz
  have hWz : S.pairLoad i j z = (-c) • S.u0 (p + 3) := by
    rw [S.load_two hpart (q₁ := p + 1) (q₂ := p + 5) (by omega) (hmem 1 (by omega))
      (hmem 5 le_rfl) ez ez5 ?_]
    · rw [hcΩ (p + 1) (hmem 1 (by omega)), hcΩ (p + 5) (hmem 5 le_rfl), ← smul_add]
      have := S.u0_hex_opp hunif (q := 1) le_rfl
      simp only [Nat.reduceAdd] at this
      rw [this, smul_neg, neg_smul]
    · intro l hl hn1 hn2
      obtain ⟨k, hk, rfl⟩ := hcases l hl
      have : k = 0 ∨ k = 2 ∨ k = 3 ∨ k = 4 := by omega
      rcases this with rfl | rfl | rfl | rfl
      · rw [add_zero, ey]; exact hyz
      · rw [ey']; exact hy'z
      · rw [ez']; exact Ne.symm hzz'
      · rw [ey4]; exact hyz
  have hcn : -c = 1 ∨ -c = -1 := by rcases hc with rfl | rfl <;> norm_num
  refine ⟨hTU, h0, hm, y, y', z, z', hpair, ey, ey4, ez, ez5, ey', ez', ?_, ?_⟩
  · rcases hpair with ⟨hE, -⟩ | ⟨hE, -⟩
    · exact S.pm_of_load hd hW (Or.inl rfl) hE hcn hWy
    · exact S.pm_of_load hd hW (Or.inr rfl) hE hcn hWy
  · rcases hpair with ⟨-, hF⟩ | ⟨-, hF⟩
    · exact S.pm_of_load hd hW (Or.inr rfl) hF hcn hWz
    · exact S.pm_of_load hd hW (Or.inl rfl) hF hcn hWz

/-- Case (II) does not occur for the types (T1), (T2), (T3). -/
theorem six_caseII_turn (hd : Disjoint ({S.a, S.a'} : Finset V) {S.b, S.b'}) {i j : ℕ}
    {α β : ℝ} (h : S.DegenPair i j α β) (hnu : ¬ S.IsUniform i j) {out : Finset ℕ}
    (hp : 2 + 5 < S.m) (hpart : S.partSet i j = Icc 2 (2 + 5) ∪ out) {c : ℝ}
    (hc : c = 1 ∨ c = -1) (hcΩ : ∀ l ∈ Icc 2 (2 + 5), S.c i j l = c)
    (hout : ∀ l ∈ out, S.anc l ∉ ({S.b, S.b'} : Finset V))
    (h3 : (S.offsets 2 {S.a, S.a'} = {0, 2, 4} ∧ S.offsets 2 {S.b, S.b'} = {1, 3, 5}) ∨
      (S.offsets 2 {S.a, S.a'} = {1, 3, 5} ∧ S.offsets 2 {S.b, S.b'} = {0, 2, 4})) : False := by
  obtain ⟨h3m, -, hm3, hσ, -, -, hu⟩ := S.turn_u0 h.two_le h.le_m hnu
  have hunif : ∀ k, 2 ≤ k → k < 2 + 5 → S.σ k = S.σ 2 := fun k h1 h2 => by
    rw [hσ k (by omega) (by omega), hσ 2 (by omega) (by omega)]
  obtain ⟨-, -, y, y', z, z', hpair, ey, ey4, ez, ez5, ey', ez', hyy', -⟩ :=
    S.six_caseII_core hd hp.le h3
  have hyA : y ∉ ({S.a, S.a'} : Finset V) := by
    rw [← ey]; exact S.anc_not_mem_A (Or.inr rfl) (by omega)
  have hyB : y ∈ ({S.b, S.b'} : Finset V) := by
    rcases hpair with ⟨hE, -⟩ | ⟨hE, -⟩
    · exact absurd (by rw [← hE]; simp) hyA
    · rw [← hE]; simp
  have hzA : z ∈ ({S.a, S.a'} : Finset V) ∧ z' ∈ ({S.a, S.a'} : Finset V) := by
    rcases hpair with ⟨hE, -⟩ | ⟨-, hF⟩
    · exact absurd (by rw [← hE]; simp) hyA
    · exact ⟨by rw [← hF]; simp, by rw [← hF]; simp⟩
  have hyz : ∀ w ∈ ({S.a, S.a'} : Finset V), w ≠ y := fun w hw e =>
    Finset.disjoint_left.1 hd hw (by rw [e]; exact hyB)
  have hW := h.load_mem
  have h2 : 2 ∈ Icc 2 (2 + 5) := Finset.mem_Icc.2 ⟨le_rfl, by omega⟩
  have h6 : 2 + 4 ∈ Icc 2 (2 + 5) := Finset.mem_Icc.2 ⟨by omega, by omega⟩
  have hWy : S.pairLoad i j y = (-c) • S.u0 (2 + 2) := by
    rw [S.load_two hpart (q₁ := 2) (q₂ := 2 + 4) (by omega) h2 h6 ey ey4 ?_]
    · rw [hcΩ 2 h2, hcΩ (2 + 4) h6, ← smul_add]
      have := S.u0_hex_opp hunif (q := 0) (by omega)
      simp only [add_zero, zero_add] at this
      rw [this, smul_neg, neg_smul]
    · intro l hl hn1 hn2
      rcases Finset.mem_union.1 hl with hl | hl
      · have hl' := Finset.mem_Icc.1 hl
        obtain ⟨k, hk, rfl⟩ : ∃ k ≤ 5, l = 2 + k := ⟨l - 2, by omega, by omega⟩
        have : k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 5 := by omega
        rcases this with rfl | rfl | rfl | rfl
        · rw [ez]; exact hyz z hzA.1
        · rw [ey']; exact Ne.symm hyy'
        · rw [ez']; exact hyz z' hzA.2
        · rw [ez5]; exact hyz z hzA.1
      · exact fun e => hout l hl (by rw [e]; exact hyB)
  obtain ⟨r, hr⟩ := S.span_at_b hd hW hyB
  rw [hWy] at hr
  have hcn : -c = 1 ∨ -c = -1 := by rcases hc with rfl | rfl <;> norm_num
  have hpm := eq_or_eq_neg_of_smul_eq (S.norm_u0 S.m) (S.norm_u0 (2 + 2)) hcn hr
  obtain ⟨t, ht⟩ := h3m
  have hm2 : S.u0 S.m = S.u0 0 * ((-1) ^ (t - 1) * s7_stepRot (S.pairSign i j)) := by
    have := hu (S.m - 2) (by omega)
    rw [show 2 + (S.m - 2) = S.m by omega, show S.m - 2 = 3 * (t - 1) + 1 by omega, pow_succ,
      pow_mul, stepRot_pow_three] at this
    exact this
  have h4 : S.u0 (2 + 2) = S.u0 0 * s7_stepRot (S.pairSign i j) ^ 2 := hu 2 (by omega)
  rw [hm2, h4] at hpm
  have hsq := stepRot_sq (S.pairSign i j)
  have hne := S.s7_u0_ne_zero 0
  have him := stepRot_im_ne (S.pairSign i j)
  have hhalf : (2 : ℂ) * s7_stepRot (S.pairSign i j) = 1 → False := fun h2 => by
    have := congrArg Complex.im h2
    simp at this
    exact him this
  rcases neg_one_pow_eq_or ℂ (t - 1) with e | e <;> rw [e] at hpm
  · rcases hpm with hpm | hpm
    · have := mul_left_cancel₀ hne hpm
      exact one_ne_zero (by linear_combination this + hsq : (1 : ℂ) = 0)
    · rw [← mul_neg] at hpm
      have := mul_left_cancel₀ hne hpm
      exact hhalf (by linear_combination this - hsq)
  · rcases hpm with hpm | hpm
    · have := mul_left_cancel₀ hne hpm
      exact hhalf (by linear_combination -this - hsq)
    · rw [← mul_neg] at hpm
      have := mul_left_cancel₀ hne hpm
      exact one_ne_zero (by linear_combination -this + hsq : (1 : ℂ) = 0)

/-! ### The six types -/

theorem six_U1 (hd : Disjoint ({S.a, S.a'} : Finset V) {S.b, S.b'}) {i j : ℕ} {α β : ℝ}
    (h : S.DegenPair i j α β) (hown : ∀ l ∈ S.partSet i j, S.IsOwn l)
    (hT : S.HasType i j .U1) (hj : j = i + 7) : S.SixConclusion i j := by
  obtain ⟨-, -, -, hci, hcj, hcin⟩ := S.pairList_U1 h.two_le h.le_m hT
  have hjm := h.le_m
  subst hj
  have hp : i + 1 + 5 ≤ S.m := by omega
  have hunif : ∀ k, i + 1 ≤ k → k < i + 1 + 5 → S.σ k = S.σ (i + 1) := fun k h1 h2 => by
    rw [hT.1 k (by omega) (by omega), hT.1 (i + 1) (by omega) (by omega)]
  have hcΩ : ∀ l ∈ Icc (i + 1) (i + 1 + 5), S.c i (i + 7) l = -1 := fun l hl => by
    have := Finset.mem_Icc.1 hl; exact hcin l (by omega) (by omega)
  have hpart : S.partSet i (i + 7) = Icc (i + 1) (i + 1 + 5) ∪ ∅ := by
    rw [Finset.union_empty]
    refine S.partSet_eq_of (fun l h1 h2 => ?_) (fun l hl => by
      have := Finset.mem_Icc.1 hl; omega)
    rw [Finset.mem_Icc]
    rcases (by omega : l = i ∨ l = i + 7 ∨ (i < l ∧ l < i + 7)) with e | e | ⟨h1', h2'⟩
    · rw [e]; exact ⟨fun hc => absurd hci hc, fun hl => absurd hl.1 (by omega)⟩
    · rw [e]; exact ⟨fun hc => absurd hcj hc, fun hl => absurd hl.2 (by omega)⟩
    · exact ⟨fun _ => ⟨by omega, by omega⟩, fun _ => by rw [hcin l h1' h2']; norm_num⟩
  have hdisj : Disjoint (Icc (i + 1) (i + 1 + 5)) ∅ := Finset.disjoint_empty_right _
  have hown' : ∀ k < 6, S.IsOwn (i + 1 + k) := fun k hk =>
    hown _ (by rw [hpart]; exact Finset.mem_union_left _ (Finset.mem_Icc.2 ⟨by omega, by omega⟩))
  have hsum : ∀ C : Finset V, (C = {S.a, S.a'} ∨ C = {S.b, S.b'}) →
      ∑ k ∈ S.offsets (i + 1) C, S.u0 (i + 1 + k) = 0 := fun C hC => by
    have := S.pair_sum_eq hd h hp hpart hdisj hcΩ hC
    rw [Finset.sum_empty, add_zero] at this
    exact S.sum_offsets_eq_zero_of_smul (Or.inr rfl) this
  exact S.six_finish hd hT ⟨by omega, rfl, rfl⟩ hpart hp hunif (hsum _ (Or.inl rfl))
    (hsum _ (Or.inr rfl)) hown' (fun _ _ _ => by simp) (by rintro (h' | h') <;> simp at h') (by intro h'; simp at h')
    (S.six_caseII_unif hd h hp hunif hpart (Or.inr rfl) hcΩ (Or.inl rfl))

theorem six_U5 (hd : Disjoint ({S.a, S.a'} : Finset V) {S.b, S.b'}) {i j : ℕ} {α β : ℝ}
    (h : S.DegenPair i j α β) (hown : ∀ l ∈ S.partSet i j, S.IsOwn l)
    (hT : S.HasType i j .U5) (hj : j = i + 5) : S.SixConclusion i j := by
  obtain ⟨-, -, -, hcl⟩ := S.pairList_U5 h.two_le h.le_m hT
  have hjm := h.le_m
  subst hj
  have hp : i + 5 ≤ S.m := hjm
  have hunif : ∀ k, i ≤ k → k < i + 5 → S.σ k = S.σ i := fun k h1 h2 => hT.1 k h1 h2
  have hcΩ : ∀ l ∈ Icc i (i + 5), S.c i (i + 5) l = 1 := fun l hl => by
    have := Finset.mem_Icc.1 hl; exact hcl l this.1 this.2
  have hpart : S.partSet i (i + 5) = Icc i (i + 5) ∪ ∅ := by
    rw [Finset.union_empty]
    refine S.partSet_eq_of (fun l h1 h2 => ?_) (fun l hl => Finset.mem_Icc.1 hl)
    rw [Finset.mem_Icc, hcl l h1 h2]
    exact ⟨fun _ => ⟨h1, h2⟩, fun _ => one_ne_zero⟩
  have hdisj : Disjoint (Icc i (i + 5)) ∅ := Finset.disjoint_empty_right _
  have hown' : ∀ k < 6, S.IsOwn (i + k) := fun k hk =>
    hown _ (by rw [hpart]; exact Finset.mem_union_left _ (Finset.mem_Icc.2 ⟨by omega, by omega⟩))
  have hsum : ∀ C : Finset V, (C = {S.a, S.a'} ∨ C = {S.b, S.b'}) →
      ∑ k ∈ S.offsets i C, S.u0 (i + k) = 0 := fun C hC => by
    have := S.pair_sum_eq hd h hp hpart hdisj hcΩ hC
    rw [Finset.sum_empty, add_zero] at this
    exact S.sum_offsets_eq_zero_of_smul (Or.inl rfl) this
  exact S.six_finish hd hT ⟨by omega, rfl, rfl⟩ hpart hp hunif (hsum _ (Or.inl rfl))
    (hsum _ (Or.inr rfl)) hown' (fun _ _ _ => by simp) (by rintro (h' | h') <;> simp at h') (by intro h'; simp at h')
    (S.six_caseII_unif hd h hp hunif hpart (Or.inl rfl) hcΩ (Or.inr rfl))

theorem six_T1 (hd : Disjoint ({S.a, S.a'} : Finset V) {S.b, S.b'}) {i j : ℕ} {α β : ℝ}
    (h : S.DegenPair i j α β) (hown : ∀ l ∈ S.partSet i j, S.IsOwn l)
    (hT : S.HasType i j .T1) (hj : j = 7) : S.SixConclusion i j := by
  obtain ⟨hi0, -, -, -, hc0, hc1, hcl⟩ := S.pairList_T1 h.two_le h.le_m hT
  obtain ⟨h3m, -, -, hσ, -, -, -⟩ := S.turn_u0 h.two_le h.le_m hT.1
  have hjm := h.le_m
  subst hi0; subst hj
  have hm9 : 9 ≤ S.m := by obtain ⟨t, ht⟩ := h3m; omega
  have hp : 2 + 5 ≤ S.m := by omega
  have hunif : ∀ k, 2 ≤ k → k < 2 + 5 → S.σ k = S.σ 2 := fun k h1 h2 => by
    rw [hσ k (by omega) (by omega), hσ 2 (by omega) (by omega)]
  have hcΩ : ∀ l ∈ Icc 2 (2 + 5), S.c 0 7 l = 1 := fun l hl => by
    have := Finset.mem_Icc.1 hl; exact hcl l (by omega) (by omega)
  have hpart : S.partSet 0 7 = Icc 2 (2 + 5) ∪ ∅ := by
    rw [Finset.union_empty]
    refine S.partSet_eq_of (fun l h1 h2 => ?_) (fun l hl => by
      have := Finset.mem_Icc.1 hl; omega)
    rw [Finset.mem_Icc]
    rcases (by omega : l = 0 ∨ l = 1 ∨ 2 ≤ l) with e | e | e
    · rw [e]; exact ⟨fun hc => absurd hc0 hc, fun hl => absurd hl.1 (by omega)⟩
    · rw [e]; exact ⟨fun hc => absurd hc1 hc, fun hl => absurd hl.1 (by omega)⟩
    · exact ⟨fun _ => ⟨e, by omega⟩, fun _ => by rw [hcl l e h2]; norm_num⟩
  have hdisj : Disjoint (Icc 2 (2 + 5)) ∅ := Finset.disjoint_empty_right _
  have hown' : ∀ k < 6, S.IsOwn (2 + k) := fun k hk =>
    hown _ (by rw [hpart]; exact Finset.mem_union_left _ (Finset.mem_Icc.2 ⟨by omega, by omega⟩))
  have hsum : ∀ C : Finset V, (C = {S.a, S.a'} ∨ C = {S.b, S.b'}) →
      ∑ k ∈ S.offsets 2 C, S.u0 (2 + k) = 0 := fun C hC => by
    have := S.pair_sum_eq hd h hp hpart hdisj hcΩ hC
    rw [Finset.sum_empty, add_zero] at this
    exact S.sum_offsets_eq_zero_of_smul (Or.inl rfl) this
  exact S.six_finish hd hT ⟨rfl, rfl, rfl⟩ hpart hp hunif (hsum _ (Or.inl rfl))
    (hsum _ (Or.inr rfl)) hown' (fun _ _ _ => by simp) (by rintro (h' | h') <;> simp at h') (by intro h'; simp at h')
    (fun h3 => (S.six_caseII_turn hd h hT.1 (by omega) hpart (Or.inl rfl) hcΩ (by simp) h3).elim)

theorem six_T2 (hd : Disjoint ({S.a, S.a'} : Finset V) {S.b, S.b'}) {i j : ℕ} {α β : ℝ}
    (h : S.DegenPair i j α β) (hown : ∀ l ∈ S.partSet i j, S.IsOwn l)
    (hT : S.HasType i j .T2) (hj : j = 8) : S.SixConclusion i j := by
  obtain ⟨hi0, hcoinc, hc0, hc1, hcl, hc8⟩ := S.pairList_T2 h.two_le h.le_m hT
  obtain ⟨h3m, -, -, hσ, -, -, hu⟩ := S.turn_u0 h.two_le h.le_m hT.1
  have hjm := h.le_m
  subst hi0; subst hj
  have hm9 : 9 ≤ S.m := by obtain ⟨t, ht⟩ := h3m; omega
  have hps := S.s7_pairSign_cases 0 8
  have hps0 : S.pairSign 0 8 ≠ 0 := by rcases hps with e | e <;> rw [e] <;> norm_num
  have hc : -S.pairSign 0 8 = 1 ∨ -S.pairSign 0 8 = -1 := by
    rcases hps with e | e <;> rw [e] <;> norm_num
  have hp : 2 + 5 ≤ S.m := by omega
  have hunif : ∀ k, 2 ≤ k → k < 2 + 5 → S.σ k = S.σ 2 := fun k h1 h2 => by
    rw [hσ k (by omega) (by omega), hσ 2 (by omega) (by omega)]
  have hcΩ : ∀ l ∈ Icc 2 (2 + 5), S.c 0 8 l = -S.pairSign 0 8 := fun l hl => by
    have := Finset.mem_Icc.1 hl; exact hcl l (by omega) (by omega)
  have hpart : S.partSet 0 8 = Icc 2 (2 + 5) ∪ {0, 8} := by
    refine S.partSet_eq_of (fun l h1 h2 => ?_) (fun l hl => ?_)
    · simp only [Finset.mem_union, Finset.mem_Icc, Finset.mem_insert, Finset.mem_singleton]
      rcases (by omega : l = 0 ∨ l = 1 ∨ (2 ≤ l ∧ l < 8) ∨ l = 8) with e | e | ⟨e1, e2⟩ | e
      · rw [e, hc0]; exact ⟨fun _ => by omega, fun _ h0 => hps0 (by linarith)⟩
      · rw [e, hc1]; exact ⟨fun hc => absurd rfl hc, fun hl => absurd hl (by omega)⟩
      · rw [hcl l e1 e2]; exact ⟨fun _ => by omega, fun _ => neg_ne_zero.2 hps0⟩
      · rw [e, hc8]; exact ⟨fun _ => by omega, fun _ h0 => hps0 (by linarith)⟩
    · simp only [Finset.mem_union, Finset.mem_Icc, Finset.mem_insert,
        Finset.mem_singleton] at hl
      omega
  have hdisj : Disjoint (Icc 2 (2 + 5)) ({0, 8} : Finset ℕ) := by
    rw [Finset.disjoint_left]
    intro l hl
    simp only [Finset.mem_Icc] at hl
    simp only [Finset.mem_insert, Finset.mem_singleton]
    omega
  have hown' : ∀ k < 6, S.IsOwn (2 + k) := fun k hk =>
    hown _ (by rw [hpart]; exact Finset.mem_union_left _ (Finset.mem_Icc.2 ⟨by omega, by omega⟩))
  have h0A : S.anc 0 ∈ ({S.a, S.a'} : Finset V) := by rw [S.s7_anc_zero]; exact S.a_mem_A
  have h0B : S.anc 0 ∉ ({S.b, S.b'} : Finset V) := Finset.disjoint_left.1 hd h0A
  have h8A : S.anc 8 ∈ ({S.a, S.a'} : Finset V) := by
    have hrow := h.coinc_row hcoinc
    by_cases e : S.anc 0 = S.anc 8
    · rw [← e]; exact h0A
    · rcases S.radial 0 e hrow with ⟨hE, -⟩ | ⟨hE, -⟩
      · rw [← hE]; simp
      · exfalso
        exact h0B (by rw [← hE]; simp)
  have h8B : S.anc 8 ∉ ({S.b, S.b'} : Finset V) := Finset.disjoint_left.1 hd h8A
  have hu8 : S.u0 8 = S.u0 0 := by
    have := hu 6 (by omega); rw [stepRot_pow_six, mul_one] at this; exact this
  have hsum : ∀ C : Finset V, (C = {S.a, S.a'} ∨ C = {S.b, S.b'}) →
      ∑ k ∈ S.offsets 2 C, S.u0 (2 + k) = 0 := fun C hC => by
    have h0 := S.pair_sum_eq hd h hp hpart hdisj hcΩ hC
    rw [Finset.sum_pair (by norm_num)] at h0
    have hout0 : (if S.anc 0 ∈ C then S.c 0 8 0 • S.u0 0 else 0) +
        (if S.anc 8 ∈ C then S.c 0 8 8 • S.u0 8 else 0) = 0 := by
      rcases hC with rfl | rfl
      · simp only [h0A, h8A, ↓reduceIte]
        rw [hc0, hc8, hu8, ← add_smul,
          show S.pairSign 0 8 / 2 + -S.pairSign 0 8 / 2 = 0 by ring, zero_smul]
      · simp only [h0B, h8B, ↓reduceIte, add_zero]
    rw [hout0, add_zero] at h0
    exact S.sum_offsets_eq_zero_of_smul hc h0
  have hA3 : (S.offsets 2 {S.a, S.a'}).card ≠ 4 := fun h4 => by
    have := S.card_offsets_add_one_le hd (Or.inl rfl) hp ⟨by norm_num, by omega⟩ (q := 8)
      (Or.inl (by norm_num)) (by norm_num) (by omega) h8A
    omega
  have hout : ∀ C : Finset V, (C = {S.a, S.a'} ∨ C = {S.b, S.b'}) →
      (S.offsets 2 C).card = 4 → S.termPos C ∉ ({0, 8} : Finset ℕ) := by
    rintro C (rfl | rfl) h4
    · exact absurd h4 hA3
    · rw [S.termPos_B hd]
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
      omega
  have hout' : ∀ l ∈ ({0, 8} : Finset ℕ), S.anc l ∉ ({S.b, S.b'} : Finset V) := by
    intro l hl
    rcases Finset.mem_insert.1 hl with rfl | hl
    · exact h0B
    · rw [Finset.mem_singleton.1 hl]; exact h8B
  exact S.six_finish hd hT ⟨rfl, rfl, rfl⟩ hpart hp hunif (hsum _ (Or.inl rfl))
    (hsum _ (Or.inr rfl)) hown' hout (fun _ => hA3) (by intro h'; simp at h')
    (fun h3 => (S.six_caseII_turn hd h hT.1 (by omega) hpart hc hcΩ hout' h3).elim)

theorem six_T3 (hd : Disjoint ({S.a, S.a'} : Finset V) {S.b, S.b'}) {i j : ℕ} {α β : ℝ}
    (h : S.DegenPair i j α β) (hown : ∀ l ∈ S.partSet i j, S.IsOwn l)
    (hT : S.HasType i j .T3) (hj : j = 9) : S.SixConclusion i j := by
  obtain ⟨hi0, -, -, -, hc0, hc1, hcl, hc9⟩ := S.pairList_T3 h.two_le h.le_m hT
  obtain ⟨-, -, -, hσ, -, hu2, hu⟩ := S.turn_u0 h.two_le h.le_m hT.1
  have hjm := h.le_m
  subst hi0; subst hj
  have hp : 2 + 5 ≤ S.m := by omega
  have hunif : ∀ k, 2 ≤ k → k < 2 + 5 → S.σ k = S.σ 2 := fun k h1 h2 => by
    rw [hσ k (by omega) (by omega), hσ 2 (by omega) (by omega)]
  have hcΩ : ∀ l ∈ Icc 2 (2 + 5), S.c 0 9 l = -1 := fun l hl => by
    have := Finset.mem_Icc.1 hl; exact hcl l (by omega) (by omega)
  have hc8 : S.c 0 9 8 = -1 := hcl 8 (by norm_num) (by norm_num)
  have hpart : S.partSet 0 9 = Icc 2 (2 + 5) ∪ {0, 8} := by
    refine S.partSet_eq_of (fun l h1 h2 => ?_) (fun l hl => ?_)
    · simp only [Finset.mem_union, Finset.mem_Icc, Finset.mem_insert, Finset.mem_singleton]
      rcases (by omega : l = 0 ∨ l = 1 ∨ (2 ≤ l ∧ l < 9) ∨ l = 9) with e | e | ⟨e1, e2⟩ | e
      · rw [e, hc0]; exact ⟨fun _ => by omega, fun _ => one_ne_zero⟩
      · rw [e, hc1]; exact ⟨fun hc => absurd rfl hc, fun hl => absurd hl (by omega)⟩
      · rw [hcl l e1 e2]; exact ⟨fun _ => by omega, fun _ => by norm_num⟩
      · rw [e, hc9]; exact ⟨fun hc => absurd rfl hc, fun hl => absurd hl (by omega)⟩
    · simp only [Finset.mem_union, Finset.mem_Icc, Finset.mem_insert,
        Finset.mem_singleton] at hl
      omega
  have hdisj : Disjoint (Icc 2 (2 + 5)) ({0, 8} : Finset ℕ) := by
    rw [Finset.disjoint_left]
    intro l hl
    simp only [Finset.mem_Icc] at hl
    simp only [Finset.mem_insert, Finset.mem_singleton]
    omega
  have hown' : ∀ k < 6, S.IsOwn (2 + k) := fun k hk =>
    hown _ (by rw [hpart]; exact Finset.mem_union_left _ (Finset.mem_Icc.2 ⟨by omega, by omega⟩))
  have h0A : S.anc 0 ∈ ({S.a, S.a'} : Finset V) := by rw [S.s7_anc_zero]; exact S.a_mem_A
  have h0B : S.anc 0 ∉ ({S.b, S.b'} : Finset V) := Finset.disjoint_left.1 hd h0A
  have hu8 : S.u0 8 = S.u0 0 := by
    have := hu 6 (by omega); rw [stepRot_pow_six, mul_one] at this; exact this
  -- the position `8` belongs to `{a, a'}`
  have h8A : S.anc 8 ∈ ({S.a, S.a'} : Finset V) := by
    by_contra h8
    have ho8 : S.IsOwn 8 := hown 8 (by rw [hpart]; simp)
    have h8B := S.mem_B_of_own ho8 h8
    have ho2 : S.IsOwn 2 := hown 2 (by rw [hpart]; simp)
    have h2B := S.mem_B_of_own ho2 (S.anc_not_mem_A (Or.inr rfl) (by omega))
    have h0 := S.pair_sum_eq hd h hp hpart hdisj hcΩ (Or.inr rfl)
    rw [Finset.sum_pair (by norm_num)] at h0
    simp only [h0B, h8B, ↓reduceIte, zero_add] at h0
    rw [hc8, hu8] at h0
    have hSig : ∑ k ∈ S.offsets 2 {S.b, S.b'}, S.u0 (2 + k) = -S.u0 0 := by
      simp only [neg_one_smul] at h0
      linear_combination -h0
    have hD := S.offsets_subset 2 {S.b, S.b'}
    have h0D : 0 ∈ S.offsets 2 {S.b, S.b'} :=
      (S.mem_offsets_iff hd (Or.inr rfl) hp).2 ⟨by norm_num, by simpa using h2B⟩
    have hcard := S.card_offsets_add_one_le hd (Or.inr rfl) hp ⟨by norm_num, by omega⟩ (q := 8)
      (Or.inl (by norm_num)) (by norm_num) (by omega) h8B
    have e1 := S.sum_u0_add le_rfl hunif hD
    rw [hSig, hu2] at e1
    have e2 : S.u0 0 * (((((∑ k ∈ S.offsets 2 {S.b, S.b'}, hexA k : ℤ) : ℝ) + 1 : ℝ) : ℂ) +
        (((∑ k ∈ S.offsets 2 {S.b, S.b'}, hexB k : ℤ) : ℝ) : ℂ) * s7_stepRot (S.σ 2)) = 0 := by
      push_cast at e1 ⊢
      linear_combination -e1
    rcases mul_eq_zero.1 e2 with e3 | e3
    · exact S.s7_u0_ne_zero 0 e3
    · have e4 := eq_zero_of_add_mul_eq_zero (stepRot_im_ne (S.σ 2)) e3
      exact hex_T3 _ (Finset.mem_powerset.2 hD) h0D (by omega)
        ⟨by exact_mod_cast (by linarith [e4.1] :
            ((∑ k ∈ S.offsets 2 {S.b, S.b'}, hexA k : ℤ) : ℝ) = -1),
          by exact_mod_cast e4.2⟩
  have h8B : S.anc 8 ∉ ({S.b, S.b'} : Finset V) := Finset.disjoint_left.1 hd h8A
  have hsum : ∀ C : Finset V, (C = {S.a, S.a'} ∨ C = {S.b, S.b'}) →
      ∑ k ∈ S.offsets 2 C, S.u0 (2 + k) = 0 := fun C hC => by
    have h0 := S.pair_sum_eq hd h hp hpart hdisj hcΩ hC
    rw [Finset.sum_pair (by norm_num)] at h0
    have hout0 : (if S.anc 0 ∈ C then S.c 0 9 0 • S.u0 0 else 0) +
        (if S.anc 8 ∈ C then S.c 0 9 8 • S.u0 8 else 0) = 0 := by
      rcases hC with rfl | rfl
      · simp only [h0A, h8A, ↓reduceIte]
        rw [hc0, hc8, hu8, one_smul, neg_one_smul, add_neg_cancel]
      · simp only [h0B, h8B, ↓reduceIte, add_zero]
    rw [hout0, add_zero] at h0
    exact S.sum_offsets_eq_zero_of_smul (Or.inr rfl) h0
  have hA3 : (S.offsets 2 {S.a, S.a'}).card ≠ 4 := fun h4 => by
    have := S.card_offsets_add_one_le hd (Or.inl rfl) hp ⟨by norm_num, by omega⟩ (q := 8)
      (Or.inl (by norm_num)) (by norm_num) (by omega) h8A
    omega
  have hout : ∀ C : Finset V, (C = {S.a, S.a'} ∨ C = {S.b, S.b'}) →
      (S.offsets 2 C).card = 4 → S.termPos C ∉ ({0, 8} : Finset ℕ) := by
    rintro C (rfl | rfl) h4
    · exact absurd h4 hA3
    · rw [S.termPos_B hd]
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
      omega
  have hout' : ∀ l ∈ ({0, 8} : Finset ℕ), S.anc l ∉ ({S.b, S.b'} : Finset V) := by
    intro l hl
    rcases Finset.mem_insert.1 hl with rfl | hl
    · exact h0B
    · rw [Finset.mem_singleton.1 hl]; exact h8B
  exact S.six_finish hd hT ⟨rfl, rfl, rfl⟩ hpart hp hunif (hsum _ (Or.inl rfl))
    (hsum _ (Or.inr rfl)) hown' hout (fun _ => hA3) (by intro h'; simp at h')
    (fun h3 => (S.six_caseII_turn hd h hT.1 (by omega) hpart (Or.inr rfl) hcΩ hout' h3).elim)

theorem six_U0 (hd : Disjoint ({S.a, S.a'} : Finset V) {S.b, S.b'}) {i j : ℕ} {α β : ℝ}
    (h : S.DegenPair i j α β) (hown : ∀ l ∈ S.partSet i j, S.IsOwn l)
    (hij : S.IsCoincident i j → S.IsOwn i ∧ S.IsOwn j) (hT : S.HasType i j .U0)
    (hj : j = i + 6) : S.SixConclusion i j := by
  obtain ⟨hcoinc, hci, hcj, hcin⟩ := S.pairList_U0 h.two_le h.le_m hT
  obtain ⟨hoi, -⟩ := hij hcoinc
  have hjm := h.le_m
  subst hj
  have hco : S.u0 i = S.u0 (i + 6) := hcoinc
  have hrow := h.coinc_row hcoinc
  have hps := S.s7_pairSign_cases i (i + 6)
  have hc : -S.pairSign i (i + 6) = 1 ∨ -S.pairSign i (i + 6) = -1 := by
    rcases hps with e | e <;> rw [e] <;> norm_num
  have hps0 : S.pairSign i (i + 6) ≠ 0 := by rcases hps with e | e <;> rw [e] <;> norm_num
  have hp : i + 5 ≤ S.m := by omega
  have hunif : ∀ k, i ≤ k → k < i + 5 → S.σ k = S.σ i := fun k h1 h2 => hT.1 k h1 (by omega)
  have hpart : S.partSet i (i + 6) = Icc i (i + 5) ∪ {i + 6} := by
    refine S.partSet_eq_of (fun l h1 h2 => ?_) (fun l hl => ?_)
    · have hmem : l ∈ Icc i (i + 5) ∪ {i + 6} := by
        simp only [Finset.mem_union, Finset.mem_Icc, Finset.mem_singleton]; omega
      refine ⟨fun _ => hmem, fun _ => ?_⟩
      rcases (by omega : l = i ∨ l = i + 6 ∨ (i < l ∧ l < i + 6)) with e | e | ⟨h1', h2'⟩
      · rw [e, hci]; intro h0; exact hps0 (by linarith)
      · rw [e, hcj]; intro h0; exact hps0 (by linarith)
      · rw [hcin l h1' h2']; exact neg_ne_zero.2 hps0
    · simp only [Finset.mem_union, Finset.mem_Icc, Finset.mem_singleton] at hl; omega
  have hdisj : Disjoint (Icc i (i + 5)) {i + 6} := by
    rw [Finset.disjoint_singleton_right]; simp
  have hown' : ∀ k < 6, S.IsOwn (i + k) := fun k hk =>
    hown _ (by rw [hpart]; exact Finset.mem_union_left _ (Finset.mem_Icc.2 ⟨by omega, by omega⟩))
  -- the anchors of `i` and `j` belong to the same pair
  have hsame : ∀ C : Finset V, (C = {S.a, S.a'} ∨ C = {S.b, S.b'}) →
      (S.anc i ∈ C ↔ S.anc (i + 6) ∈ C) := by
    by_cases heq : S.anc i = S.anc (i + 6)
    · intro C _; rw [heq]
    · have key : ∀ {E F : Finset V}, Disjoint E F →
          ({S.anc i, S.anc (i + 6)} : Finset V) = E →
          ∀ C : Finset V, (C = E ∨ C = F) → (S.anc i ∈ C ↔ S.anc (i + 6) ∈ C) := by
        intro E F hEF hE C hC
        have h1 : S.anc i ∈ E := by rw [← hE]; simp
        have h2 : S.anc (i + 6) ∈ E := by rw [← hE]; simp
        rcases hC with rfl | rfl
        · exact ⟨fun _ => h2, fun _ => h1⟩
        · exact ⟨fun h' => absurd h' (Finset.disjoint_left.1 hEF h1),
            fun h' => absurd h' (Finset.disjoint_left.1 hEF h2)⟩
      rcases S.radial i heq hrow with ⟨hE, -⟩ | ⟨hE, -⟩
      · exact key hd hE
      · intro C hC; exact key hd.symm hE C hC.symm
  -- the sums
  have hsum : ∀ C : Finset V, (C = {S.a, S.a'} ∨ C = {S.b, S.b'}) →
      ∑ k ∈ S.offsets i C, S.u0 (i + k) = 0 := by
    intro C hC
    have h0 := S.pair_sum_zero hd h hC
    rw [S.s7_sum_Icc_split hpart hdisj _ (fun l hl => by simp [hl]), Finset.sum_singleton] at h0
    have hi : i ∈ Icc i (i + 5) := Finset.mem_Icc.2 ⟨le_rfl, by omega⟩
    have hmerge : ∑ l ∈ Icc i (i + 5), (if S.anc l ∈ C then S.c i (i + 6) l • S.u0 l else 0) +
        (if S.anc (i + 6) ∈ C then S.c i (i + 6) (i + 6) • S.u0 (i + 6) else 0) =
        ∑ l ∈ Icc i (i + 5), (if S.anc l ∈ C then (-S.pairSign i (i + 6)) • S.u0 l else 0) := by
      rw [Finset.sum_eq_sum_sdiff_singleton_add hi, Finset.sum_eq_sum_sdiff_singleton_add hi
        (fun l => if S.anc l ∈ C then (-S.pairSign i (i + 6)) • S.u0 l else 0), add_assoc]
      congr 1
      · refine Finset.sum_congr rfl (fun l hl => ?_)
        have hl' := Finset.mem_sdiff.1 hl
        have h1 := Finset.mem_Icc.1 hl'.1
        have h2 : l ≠ i := by simpa using hl'.2
        rw [hcin l (by omega) (by omega)]
      · by_cases hiC : S.anc i ∈ C
        · have hjC := (hsame C hC).1 hiC
          simp only [hiC, hjC, ↓reduceIte]
          rw [hci, hcj, ← hco, ← add_smul]
          congr 1; ring
        · have hjC : S.anc (i + 6) ∉ C := fun h' => hiC ((hsame C hC).2 h')
          simp only [hiC, hjC, ↓reduceIte, add_zero]
    rw [hmerge, S.sum_Icc_offsets hd hC hp (fun l => (-S.pairSign i (i + 6)) • S.u0 l),
      ← Finset.smul_sum] at h0
    exact S.sum_offsets_eq_zero_of_smul hc h0
  obtain ⟨hdisjO, hunionO, hzA, hzB⟩ :=
    S.six_core hd hp hunif hown' (hsum _ (Or.inl rfl)) (hsum _ (Or.inr rfl))
  have hmemC : ∀ C : Finset V, (C = {S.a, S.a'} ∨ C = {S.b, S.b'}) →
      S.offsets i C ∈ zeroSets := by
    rintro C (rfl | rfl)
    · exact hzA
    · exact hzB
  -- the pair `C₁` of `a_i` has the offsets `{0, 3}`
  have claim : ∀ C : Finset V, (C = {S.a, S.a'} ∨ C = {S.b, S.b'}) → S.anc i ∈ C →
      S.offsets i C = {0, 3} := by
    intro C hC hiC
    have hjC := (hsame C hC).1 hiC
    have hz := hmemC C hC
    have memC := fun k => S.mem_offsets_iff hd hC hp (k := k)
    have h0 : 0 ∈ S.offsets i C := (memC 0).2 ⟨by norm_num, by simpa using hiC⟩
    have term_i : i = 0 → C = {S.a, S.a'} := by
      intro e
      rcases hC with hC | hC
      · exact hC
      · exfalso
        rw [e, S.s7_anc_zero, hC] at hiC
        exact Finset.disjoint_left.1 hd S.a_mem_A hiC
    have term_j : i + 6 = S.m → C = {S.b, S.b'} := by
      intro e
      rcases hC with hC | hC
      · exfalso
        rw [e, S.s7_anc_last, hC] at hjC
        exact Finset.disjoint_left.1 hd hjC S.b_mem_B
      · exact hC
    by_cases h4 : (S.offsets i C).card = 4
    · exfalso
      by_cases hterm : i = 0 ∨ i + 6 = S.m
      · rcases hterm with e | e
        · have hCA := term_i e
          rcases zeroSets_four_12 _ hz h4 with h1 | h1
          · have := ((memC 1).1 h1).2
            rw [e, zero_add, hCA] at this
            exact S.anc_not_mem_A (Or.inl rfl) (by omega) this
          · have := ((memC 2).1 h1).2
            rw [e, zero_add, hCA] at this
            exact S.anc_not_mem_A (Or.inr rfl) (by omega) this
        · have hCB := term_j e
          rcases zeroSets_four_45 _ hz h0 h4 with h1 | h1
          · have := ((memC 4).1 h1).2
            rw [hCB] at this
            exact S.anc_not_mem_B (Or.inr (by omega)) (by omega) this
          · have := ((memC 5).1 h1).2
            rw [hCB] at this
            exact S.anc_not_mem_B (Or.inl (by omega)) (by omega) this
      · have := S.card_offsets_add_one_le hd hC hp ⟨by omega, by omega⟩ (q := i + 6)
          (Or.inl (by omega)) (by omega) (by omega) hjC
        omega
    by_cases h3 : (S.offsets i C).card = 3
    · exfalso
      have hD := zeroSets_three_0 _ hz h0 h3
      have m2 : 2 ∈ S.offsets i C := by rw [hD]; simp
      have m4 : 4 ∈ S.offsets i C := by rw [hD]; simp
      have hi0 : 0 < i := by
        by_contra hi
        have e : i = 0 := by omega
        have := ((memC 2).1 m2).2
        rw [e, zero_add, term_i e] at this
        exact S.anc_not_mem_A (Or.inr rfl) (by omega) this
      have hjm' : i + 6 < S.m := by
        by_contra hj
        have e : i + 6 = S.m := by omega
        have := ((memC 4).1 m4).2
        rw [term_j e] at this
        exact S.anc_not_mem_B (Or.inr (by omega)) (by omega) this
      have a2 := ((memC 2).1 m2).2
      have a4 := ((memC 4).1 m4).2
      have hn : ∀ k, k ∉ S.offsets i C → k < 6 → S.anc (i + k) ∉ C :=
        fun k hk hk6 h' => hk ((memC k).2 ⟨hk6, h'⟩)
      have n1 := hn 1 (by rw [hD]; simp) (by norm_num)
      have n3 := hn 3 (by rw [hD]; simp) (by norm_num)
      have n5 := hn 5 (by rw [hD]; simp) (by norm_num)
      have gap : ∀ l l', l < l' → l' < l + 3 → l' ≤ S.m → S.anc l ≠ S.anc l' := by
        intro l l' h1 h2 h3' he
        have g1 := S.occupies_anc (l := l) (by omega)
        have g2 := S.occupies_anc (l := l') h3'
        rw [← he] at g2
        have := S.gap_three g1 g2 h1
        omega
      have g02 := gap i (i + 2) (by omega) (by omega) (by omega)
      have g24 := gap (i + 2) (i + 4) (by omega) (by omega) (by omega)
      have g46 := gap (i + 4) (i + 6) (by omega) (by omega) (by omega)
      obtain ⟨e₁, e₂, hCe, hne12⟩ : ∃ e₁ e₂ : V, C = {e₁, e₂} ∧ e₁ ≠ e₂ := by
        rcases hC with rfl | rfl
        · exact ⟨_, _, rfl, S.a_ne⟩
        · exact ⟨_, _, rfl, S.b_ne⟩
      have hiC' := hiC
      rw [hCe] at hiC' hjC a2 a4
      have hi4 : S.anc i = S.anc (i + 4) := eq_of_mem_pair_of_ne hiC' a2 a4 g02 g24
      have h26 : S.anc (i + 2) = S.anc (i + 6) := eq_of_mem_pair_of_ne a2 a4 hjC g24 g46
      have hij' : S.anc i ≠ S.anc (i + 6) := by rw [← h26]; exact g02
      have hWy : S.pairLoad i (i + 6) (S.anc i) =
          S.c i (i + 6) i • S.u0 i + S.c i (i + 6) (i + 4) • S.u0 (i + 4) := by
        refine S.load_two hpart (by omega) (Finset.mem_Icc.2 ⟨le_rfl, by omega⟩)
          (Finset.mem_Icc.2 ⟨by omega, by omega⟩) rfl hi4.symm ?_
        intro l hl hn1 hn2
        rcases Finset.mem_union.1 hl with hl | hl
        · have hl' := Finset.mem_Icc.1 hl
          obtain ⟨k, hk, rfl⟩ : ∃ k ≤ 5, l = i + k := ⟨l - i, by omega, by omega⟩
          have hk' : k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 5 := by omega
          rcases hk' with rfl | rfl | rfl | rfl
          · exact fun e => n1 (by rw [e]; exact hiC)
          · exact Ne.symm g02
          · exact fun e => n3 (by rw [e]; exact hiC)
          · exact fun e => n5 (by rw [e]; exact hiC)
        · rw [Finset.mem_singleton.1 hl]; exact Ne.symm hij'
      have hW := h.load_mem
      have hu4 : S.u0 (i + 4) = S.u0 i * s7_stepRot (S.σ i) ^ 4 := S.u0_add hunif 4 (by norm_num)
      obtain ⟨r, hr⟩ : ∃ r : ℝ, S.pairLoad i (i + 6) (S.anc i) = r • S.u0 i := by
        rcases S.radial i hij' hrow with ⟨hE, hpm⟩ | ⟨hE, hpm⟩
        · obtain ⟨r, hr⟩ := S.span_at_a hd hW (y := S.anc i) (by rw [← hE]; simp)
          rcases hpm with e | e
          · exact ⟨r, by rw [hr, e]⟩
          · exact ⟨-r, by rw [hr, e, smul_neg, neg_smul, neg_neg]⟩
        · obtain ⟨r, hr⟩ := S.span_at_b hd hW (y := S.anc i) (by rw [← hE]; simp)
          rcases hpm with e | e
          · exact ⟨r, by rw [hr, e]⟩
          · exact ⟨-r, by rw [hr, e, smul_neg, neg_smul, neg_neg]⟩
      rw [hWy, hu4] at hr
      exact real_combo_false (S.s7_u0_ne_zero i) (S.σ i)
        (by rw [hcin (i + 4) (by omega) (by omega)]; exact neg_ne_zero.2 hps0) hr
    exact zeroSets_two_0 _ hz h0 h3 h4
  -- the conclusion
  have hiAP : S.anc i ∈ ({S.a, S.a'} : Finset V) ∨ S.anc i ∈ ({S.b, S.b'} : Finset V) := by
    have := hoi
    simp only [IsOwn, AP, Finset.mem_insert, Finset.mem_singleton] at this ⊢
    tauto
  have hDsub := fun C => Finset.mem_powerset.2 (S.offsets_subset i C)
  rcases hiAP with hiA | hiB
  · have hA03 := claim _ (Or.inl rfl) hiA
    have hB := compl_03 (S.offsets i {S.b, S.b'}) (hDsub _) (by rw [← hA03]; exact hdisjO)
      (by rw [← hA03]; exact hunionO)
    have hjA := (hsame _ (Or.inl rfl)).1 hiA
    refine S.six_finish hd hT ⟨by omega, rfl, rfl⟩ hpart hp hunif (hsum _ (Or.inl rfl))
      (hsum _ (Or.inr rfl)) hown' ?_ (by rintro (h' | h') <;> simp at h') ?_ ?_
    · rintro C (rfl | rfl) h4
      · rw [hA03] at h4; exact absurd h4 (by decide)
      · rw [S.termPos_B hd, Finset.mem_singleton]
        intro e
        rw [← e, S.s7_anc_last] at hjA
        exact Finset.disjoint_left.1 hd hjA S.b_mem_B
    · rintro - C (rfl | rfl) h4
      · rw [hA03] at h4; exact absurd h4 (by decide)
      · exact hB
    · rintro (⟨h1, -⟩ | ⟨h1, -⟩) <;> rw [hA03] at h1 <;> exact absurd h1 (by decide)
  · have hB03 := claim _ (Or.inr rfl) hiB
    have hA := compl_03' (S.offsets i {S.a, S.a'}) (hDsub _) (by rw [← hB03]; exact hdisjO)
      (by rw [← hB03]; exact hunionO)
    refine S.six_finish hd hT ⟨by omega, rfl, rfl⟩ hpart hp hunif (hsum _ (Or.inl rfl))
      (hsum _ (Or.inr rfl)) hown' ?_ (by rintro (h' | h') <;> simp at h') ?_ ?_
    · rintro C (rfl | rfl) h4
      · rw [S.termPos_A, Finset.mem_singleton]; omega
      · rw [hB03] at h4; exact absurd h4 (by decide)
    · rintro - C (rfl | rfl) h4
      · exact hA
      · rw [hB03] at h4; exact absurd h4 (by decide)
    · rintro (⟨-, h1⟩ | ⟨-, h1⟩) <;> rw [hB03] at h1 <;> exact absurd h1 (by decide)

/-- **Lemma 7.5.** Let `i < j` be a degenerate unit or coincident pair all of whose participating
positions are own, with `i, j` own if it is coincident. Then the anchor pairs of `s₀`, `sₘ` are
disjoint, the pair is in the table (`SixTable`), the offset sets of the two anchor pairs partition
`{0, …, 5}` into two sets of (45), and case (I) or case (II) holds. -/
theorem six {i j : ℕ} {α β : ℝ} (h : S.DegenPair i j α β)
    (hown : ∀ l ∈ S.partSet i j, S.IsOwn l)
    (hij : S.IsCoincident i j → S.IsOwn i ∧ S.IsOwn j) :
    Disjoint ({S.a, S.a'} : Finset V) {S.b, S.b'} ∧
      ∃ (T : PairType) (p : ℕ) (out : Finset ℕ), S.HasType i j T ∧ SixTable T i j p out ∧
        S.partSet i j = Icc p (p + 5) ∪ out ∧
        Disjoint (S.offsets p {S.a, S.a'}) (S.offsets p {S.b, S.b'}) ∧
        S.offsets p {S.a, S.a'} ∪ S.offsets p {S.b, S.b'} = range 6 ∧
        S.offsets p {S.a, S.a'} ∈ zeroSets ∧ S.offsets p {S.b, S.b'} ∈ zeroSets ∧
        (S.SixCaseI T i j p ∨ S.SixCaseII T p) := by
  obtain ⟨T, hT⟩ := (S.pairList_iff h.two_le h.le_m).1 h.kind.symm
  obtain ⟨hd, hU0, hU1, hU5, hT1, hT2, hT3⟩ := S.six_lengths h hown hT
  refine ⟨hd, ?_⟩
  cases T with
  | U0 => exact S.six_U0 hd h hown hij hT (hU0 rfl)
  | U1 => exact S.six_U1 hd h hown hT (hU1 rfl)
  | U5 => exact S.six_U5 hd h hown hT (hU5 rfl)
  | T1 => exact S.six_T1 hd h hown hT (hT1 rfl)
  | T2 => exact S.six_T2 hd h hown hT (hT2 rfl)
  | T3 => exact S.six_T3 hd h hown hT (hT3 rfl)

end DenseSetting

end FaithfulUnitDistance
