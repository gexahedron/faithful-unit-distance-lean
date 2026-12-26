module

public import FaithfulUnitDistance.DenseWalk.OwnAux7

@[expose] public section

/-!
# Proposition 7.6: the six types

`own'` (the statement of Proposition 7.6): Lemma 7.5 gives case (I) or (II); the weights, signs
and the position of `i`, `j` relative to `Ω` are read off the table of Lemma 6.4 for each of the
six types, and `caseI`, `caseII` conclude.
-/

namespace FaithfulUnitDistance

namespace DenseSetting

open SimpleGraph Finset Complex Filter Topology
open scoped InnerProductSpace ComplexConjugate

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
  {ι : Type*} [Fintype ι] (S : DenseSetting G ι)

theorem κ_of_coinc {i j : ℕ} (h : S.IsCoincident i j) : S.κ i j = 0 := by
  unfold κ; split_ifs with hc
  · rfl
  · exact absurd h hc

theorem κ_of_not_coinc {i j : ℕ} (h : ¬ S.IsCoincident i j) : S.κ i j = 1 := by
  unfold κ; split_ifs with hc
  · exact absurd hc h
  · rfl

theorem hσ_unif {i j p : ℕ} (hu : S.IsUniform i j) (hpi : i ≤ p) (hpj : p < j) :
    ∀ k, i ≤ k → k < j → p ≤ k + 1 → k ≤ p + 5 → S.σ k = S.σ p := fun k h1 h2 _ _ => by
  rw [hu k h1 h2, hu p hpi hpj]

theorem hσ_turn {i j p : ℕ} (hp : p = 2) :
    ∀ k, i ≤ k → k < j → p ≤ k + 1 → k ≤ p + 5 → S.σ k = S.σ p := fun k _ _ h3 _ => by
  rw [S.σ_eq_one_of_pos (by omega : 1 ≤ k), S.σ_eq_one_of_pos (by omega : 1 ≤ p)]

theorem neg_τσ_of {i j p : ℕ} (hτ : S.τ i j = -S.pairSign i j) (hσ : S.σ p = S.pairSign i j) :
    -(S.τ i j * S.σ p) = 1 := by
  rw [hτ, hσ]
  rcases S.s7_pairSign_cases i j with h | h <;> rw [h] <;> norm_num

theorem disj_out {p : ℕ} {out : Finset ℕ} (h : ∀ l ∈ out, l < p ∨ p + 5 < l) :
    Disjoint (Icc p (p + 5)) out := by
  rw [Finset.disjoint_left]
  intro l hl hl'
  have := Finset.mem_Icc.1 hl
  rcases h l hl' with h | h <;> omega

/-- **Proposition 7.6** (the statement of `own`). -/
theorem own' {i j : ℕ} {α β : ℝ} (h : S.DegenPair i j α β)
    (hown : ∀ l ∈ S.partSet i j, S.IsOwn l)
    (hij : S.IsCoincident i j → S.IsOwn i ∧ S.IsOwn j) {x : ι → ℝ} (hx : S.ExtendsAt x)
    (hx' : S.LoadExtAt x) :
    ∃ q ∈ flexSpace G (S.p0 x), S.Phi i j α β x q ≠ 0 := by
  obtain ⟨hd, T, p, out, hT, htab, hpart, -, -, hzA, hzB, hcase⟩ := S.six h hown hij
  have h2 := h.two_le
  have hjm := h.le_m
  have hload := h.load
  have hCI : ∀ C : Finset V, C ∈ ({{S.a, S.a'}, {S.b, S.b'}} : Finset (Finset V)) →
      (C = {S.a, S.a'} ∨ C = {S.b, S.b'}) ∧ S.offsets p C ∈ zeroSets := by
    intro C hC
    have hC' : C = {S.a, S.a'} ∨ C = {S.b, S.b'} := by simpa using hC
    refine ⟨hC', ?_⟩
    rcases hC' with rfl | rfl
    · exact hzA
    · exact hzB
  cases T with
  | U0 =>
    obtain ⟨hji, hp, hout⟩ := htab
    have hT' := hT
    obtain ⟨hu, -⟩ := hT'
    obtain ⟨hcoinc, -, -, -⟩ := S.pairList_U0 h2 hjm hT
    rcases hcase with ⟨C, hCmem, hO4, hsat, hterm, htermP, -, hU0⟩ | ⟨hT15, -⟩
    · obtain ⟨hC, hOz⟩ := hCI C hCmem
      have hp5 : p + 5 ≤ S.m := by omega
      refine S.caseI hd hx hx' hload hpart ?_ (by omega) (by omega) hjm
        (S.hσ_unif hu (by omega) (by omega)) hC hO4 hOz hsat hterm htermP ?_
        (Or.inl (Or.inl (S.κ_of_coinc hcoinc)))
      · exact disj_out (fun l hl => by rw [hout, Finset.mem_singleton] at hl; omega)
      · intro l hl hlij
        right
        have hl' := Finset.mem_Icc.1 hl
        have hlp : l = p := by omega
        intro hlC
        have : (0 : ℕ) ∈ S.offsets p C :=
          (S.mem_offsets_iff hd hC hp5).2 ⟨by norm_num, by rw [add_zero, ← hlp]; exact hlC⟩
        rw [hU0 rfl] at this
        simp at this
    · simp at hT15
  | U1 =>
    obtain ⟨hji, hp, hout⟩ := htab
    have hT' := hT
    obtain ⟨hu, -⟩ := hT'
    obtain ⟨-, hnc, -, -, -, hcl⟩ := S.pairList_U1 h2 hjm hT
    rcases hcase with ⟨C, hCmem, hO4, hsat, hterm, htermP, -, -⟩ |
      ⟨-, h0, hmΩ, y, y', z, z', hpairs, ey0, ey4, ez1, ez5, ey2, ez3, hty, htz⟩
    · obtain ⟨hC, hOz⟩ := hCI C hCmem
      refine S.caseI hd hx hx' hload hpart ?_ (by omega) (by omega) hjm
        (S.hσ_unif hu (by omega) (by omega)) hC hO4 hOz hsat hterm htermP ?_ ?_
      · exact disj_out (fun l hl => by rw [hout] at hl; simp at hl)
      · intro l hl hlij
        have := Finset.mem_Icc.1 hl
        exfalso; omega
      · left; right
        by_cases hi : S.anc i ∈ C
        · right
          intro hj'
          have e1 := S.caseI_pos hd hC hsat hterm (by omega) hi
          have e2 := S.caseI_pos hd hC hsat hterm hjm hj'
          rcases e1 with e1 | e1
          · rcases e2 with e2 | e2
            · omega
            · have := Finset.mem_Icc.1 e2; omega
          · have := Finset.mem_Icc.1 e1; omega
        · left; exact hi
    · have hpart' : S.partSet i j = Icc p (p + 5) := by
        rw [hpart, hout, Finset.union_empty]
      refine S.caseII hd hx hx' hpart' (by omega) (by omega) hjm h0 hmΩ hpairs ey0 ey4 ez1 ez5
        ey2 ez3 hty htz ?_ (Or.inl ⟨by omega, by omega⟩)
      intro l hl
      have hl' := Finset.mem_Icc.1 hl
      exact S.c_interior' (by omega) (by omega)
        (by rw [hu (l - 1) (by omega) (by omega), hu p (by omega) (by omega)])
        (by rw [hu l (by omega) (by omega), hu p (by omega) (by omega)])
  | U5 =>
    obtain ⟨hji, hp, hout⟩ := htab
    have hT' := hT
    obtain ⟨hu, -⟩ := hT'
    obtain ⟨-, hnc, hτ, hcl⟩ := S.pairList_U5 h2 hjm hT
    have hneg : -(S.τ i j * S.σ p) = 1 := S.neg_τσ_of hτ (by
      rw [pairSign, hu (j - 1) (by omega) (by omega), hu p (by omega) (by omega)])
    rcases hcase with ⟨C, hCmem, hO4, hsat, hterm, htermP, -, -⟩ |
      ⟨-, h0, hmΩ, y, y', z, z', hpairs, ey0, ey4, ez1, ez5, ey2, ez3, hty, htz⟩
    · obtain ⟨hC, hOz⟩ := hCI C hCmem
      refine S.caseI hd hx hx' hload hpart ?_ (by omega) (by omega) hjm
        (S.hσ_unif hu (by omega) (by omega)) hC hO4 hOz hsat hterm htermP ?_
        (Or.inr ⟨S.κ_of_not_coinc hnc, hneg, by omega, by rw [hp]⟩)
      · exact disj_out (fun l hl => by rw [hout] at hl; simp at hl)
      · intro l hl _
        have := Finset.mem_Icc.1 hl
        exact Or.inl ((hcl l (by omega) (by omega)).trans hneg.symm)
    · have hpart' : S.partSet i j = Icc p (p + 5) := by
        rw [hpart, hout, Finset.union_empty]
      refine S.caseII hd hx hx' hpart' (by omega) (by omega) hjm h0 hmΩ hpairs ey0 ey4 ez1 ez5
        ey2 ez3 hty htz ?_ (Or.inr ⟨hp.symm, by omega, S.κ_of_not_coinc hnc, hneg⟩)
      intro l hl
      have := Finset.mem_Icc.1 hl
      exact (hcl l (by omega) (by omega)).trans hneg.symm
  | T1 =>
    obtain ⟨hj7, hp, hout⟩ := htab
    have hT' := hT
    obtain ⟨hnu, -⟩ := hT'
    obtain ⟨hi0, -, hnc, hτ, -, -, hcl⟩ := S.pairList_T1 h2 hjm hT
    obtain ⟨-, -, -, hσk, -, hu2, -⟩ := S.turn_u0 h2 hjm hnu
    have hneg : -(S.τ i j * S.σ p) = 1 := S.neg_τσ_of hτ (hσk p (by omega) (by omega))
    rcases hcase with ⟨C, hCmem, hO4, hsat, hterm, htermP, -, -⟩ | ⟨hT15, -⟩
    · obtain ⟨hC, hOz⟩ := hCI C hCmem
      refine S.caseI hd hx hx' hload hpart ?_ (by omega) (by omega) hjm (S.hσ_turn hp) hC hO4
        hOz hsat hterm htermP ?_
        (Or.inr ⟨S.κ_of_not_coinc hnc, hneg, by omega, by rw [hi0, hp]; exact hu2.symm⟩)
      · exact disj_out (fun l hl => by rw [hout] at hl; simp at hl)
      · intro l hl _
        have := Finset.mem_Icc.1 hl
        exact Or.inl ((hcl l (by omega) (by omega)).trans hneg.symm)
    · simp at hT15
  | T2 =>
    obtain ⟨hj8, hp, hout⟩ := htab
    obtain ⟨hi0, hcoinc, -, -, -, -⟩ := S.pairList_T2 h2 hjm hT
    rcases hcase with ⟨C, hCmem, hO4, hsat, hterm, htermP, -, -⟩ | ⟨hT15, -⟩
    · obtain ⟨hC, hOz⟩ := hCI C hCmem
      refine S.caseI hd hx hx' hload hpart ?_ (by omega) (by omega) hjm (S.hσ_turn hp) hC hO4
        hOz hsat hterm htermP ?_ (Or.inl (Or.inl (S.κ_of_coinc hcoinc)))
      · exact disj_out (fun l hl => by
          rw [hout] at hl; simp only [Finset.mem_insert, Finset.mem_singleton] at hl; omega)
      · intro l hl hlij
        have := Finset.mem_Icc.1 hl
        exfalso; omega
    · simp at hT15
  | T3 =>
    obtain ⟨hj9, hp, hout⟩ := htab
    obtain ⟨hi0, -, -, -, -, -, -, -⟩ := S.pairList_T3 h2 hjm hT
    rcases hcase with ⟨C, hCmem, hO4, hsat, hterm, htermP, hT23, -⟩ | ⟨hT15, -⟩
    · obtain ⟨hC, hOz⟩ := hCI C hCmem
      have hCB : C = {S.b, S.b'} := hT23 (Or.inr rfl)
      refine S.caseI hd hx hx' hload hpart ?_ (by omega) (by omega) hjm (S.hσ_turn hp) hC hO4
        hOz hsat hterm htermP ?_ (Or.inl (Or.inr (Or.inl ?_)))
      · exact disj_out (fun l hl => by
          rw [hout] at hl; simp only [Finset.mem_insert, Finset.mem_singleton] at hl; omega)
      · intro l hl hlij
        have := Finset.mem_Icc.1 hl
        exfalso; omega
      · rw [hCB, hi0, S.s7_anc_zero]
        exact fun hm => Finset.disjoint_left.1 hd S.a_mem_A hm
    · simp at hT15

end DenseSetting

end FaithfulUnitDistance
