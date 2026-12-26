module

public import FaithfulUnitDistance.DenseWalk.Foreign

@[expose] public section

/-!
# Pairs all of whose participating positions are own (Section 7.3: (45), Lemma 7.5)

For six consecutive positions `Ω = {p, …, p + 5}` the offset of `p + k` is `k`; `offsets p C` is the
set of offsets of the positions in `Ω` occupied by anchors of `C`.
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

/-- **(45)** If all steps between elements of `Ω` have the same sign, the vectors
`u_p, …, u_{p+5}` are the six directions of a regular hexagon in cyclic order, and a non-empty
proper subset of the offsets has vector sum zero iff it is one of `zeroSets`. -/
theorem sum_eq_zero_iff_mem_zeroSets {p : ℕ} (hp : p + 5 ≤ S.m)
    (hunif : ∀ k, p ≤ k → k < p + 5 → S.σ k = S.σ p) {D : Finset ℕ} (hD : D ⊆ range 6)
    (hne : D.Nonempty) (hD6 : D ≠ range 6) :
    ∑ k ∈ D, S.u0 (p + k) = 0 ↔ D ∈ zeroSets := by
  sorry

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
  sorry

end DenseSetting

end FaithfulUnitDistance
