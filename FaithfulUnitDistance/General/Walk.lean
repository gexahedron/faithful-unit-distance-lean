module

public import FaithfulUnitDistance.DenseWalk.Paths
public import FaithfulUnitDistance.TwoLevel.Supports

@[expose] public section

/-!
# Theorem 8.1, first part: compatible walks carrying the dense walk

The first paragraph of the proof of Theorem 8.1 of the paper: the path components of `G - A` can
be given the dense walk (Definition 6.1) or its reflection so that the walks are compatible
(Definition 3.12).

* `HexWalk.DenseOnPaths W`: on the component of every terminal, `W` is the dense walk or its
  reflection in one of the two orientations of the component (`HexWalk.CarriesDense`). This is the
  hypothesis `hdense` of `twoLevel_paths_separated` (Theorem 7.1 for all path components).
* `exists_isPathComponent`: every terminal is the first site `s₀` of an enumeration
  `s₀ s₁ ⋯ sₘ` of its path component.
* `exists_dense_hexWalk`: the dense walk on every path component, with base direction `1` at the
  chosen first site, and the direction `1` at the isolates; it satisfies (4) (`Nonparallel`), by
  (23) (`eq:terminals-nonparallel`).
* `exists_compatible_denseOnPaths`: Lemma 3.13 (`exists_compatible_reflect`) reflects some of the
  walks so that the choice is compatible; a reflected component carries the reflected dense walk
  (`ε = -1`).

## Lean route

* The enumeration of a path component is a path (`SimpleGraph.Path`) in `G - A` from the terminal
  to the other terminal of its component (`existsUnique_other_end`); `IsPathComponent` only asks
  for an injective sequence of adjacent sites between two terminals.
* The dense walk is defined at a site `v` from the position `l` of `v` on the chosen enumeration of
  its component (`denseDirAt`): `u_v = w_l`, the hexagon walk with the signs of the dense walk
  started at `1`. The hexagon step condition holds because the neighbours of `s_l` in `G - A` are
  `s_{l ± 1}` (`pc_fadj_index`), and `ω · conj ω = 1` handles the backward step.
* (4): the two terminals of a path component are `s₀` and `sₘ` (`pc_terminal_index`), with
  directions `1` and `rot (k · 60°)`, `3 ∤ k` (`walkVec_eq_rot`, `sum_denseSign`); the imaginary
  part `sin (k · 60°)` of the latter is not zero, so it is not `±1`. This is the computation of
  (23), done here without a `DenseSetting`.
-/

set_option linter.unusedSectionVars false

namespace FaithfulUnitDistance

open SimpleGraph Finset Complex
open scoped ComplexConjugate

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
  {A : Finset V}

/-- The walk `W` carries, on the path component of every terminal, the dense walk or its
reflection, in one of the two orientations of the component. -/
def HexWalk.DenseOnPaths (W : HexWalk G A) : Prop :=
  ∀ v, IsTerminal G A v → ∃ (m : ℕ) (s : ℕ → V) (ε : ℝ), (ε = 1 ∨ ε = -1) ∧
    IsPathComponent (G := G) A m s ∧ comp G A (s 0) = comp G A v ∧ W.CarriesDense m s ε

/-! ### Enumerations of the path components -/

/-- Every terminal is the first site of an enumeration `s₀ ⋯ sₘ` of its path component. -/
theorem exists_isPathComponent (hA : IsAnchorSet G A) {t : V} (ht : IsTerminal G A t) :
    ∃ (m : ℕ) (s : ℕ → V), IsPathComponent (G := G) A m s ∧ s 0 = t := by
  classical
  obtain ⟨t', ⟨htt', ht'1, hc⟩, -⟩ := existsUnique_other_end hA.2.1 hA.2.2 ht.2
  have hr : (forestGraph G A).Reachable t t' := ConnectedComponent.exact hc.symm
  let p := hr.some.toPath
  refine ⟨p.1.length, p.1.getVert, ⟨?_, ?_, ?_, ?_, ?_⟩, p.1.getVert_zero⟩
  · rcases Nat.eq_zero_or_pos p.1.length with h | h
    · exact absurd (Walk.eq_of_length_eq_zero h).symm htt'
    · exact h
  · intro l hl l' hl' h
    exact p.2.getVert_injOn (Set.mem_Iic.2 hl) (Set.mem_Iic.2 hl') h
  · intro l hl
    exact p.1.adj_getVert_succ hl
  · rw [p.1.getVert_zero]
    exact ht
  · rw [p.1.getVert_length]
    exact ⟨not_mem_of_degree_eq_one ht'1, ht'1⟩

/-- Two distinct neighbours give degree at least two. -/
theorem two_le_degree_of_adj {H : SimpleGraph V} [DecidableRel H.Adj] {v w w' : V}
    (hw : H.Adj v w) (hw' : H.Adj v w') (h : w ≠ w') : 2 ≤ H.degree v := by
  rw [← card_neighborFinset_eq_degree]
  calc 2 = ({w, w'} : Finset V).card := (card_pair h).symm
    _ ≤ _ := card_le_card (by
      intro u hu
      simp only [mem_insert, mem_singleton] at hu
      rcases hu with rfl | rfl
      · exact (mem_neighborFinset _ _ _).2 hw
      · exact (mem_neighborFinset _ _ _).2 hw')

section Path

variable {m : ℕ} {s : ℕ → V}

/-- A neighbour in `G - A` of `s_l` is `s_{l+1}` or `s_{l-1}`. -/
theorem pc_fadj_index (hA : IsAnchorSet G A) (hP : IsPathComponent (G := G) A m s) {l l' : ℕ}
    (hl : l ≤ m) (hl' : l' ≤ m) (h : (forestGraph G A).Adj (s l) (s l')) :
    l' = l + 1 ∨ l = l' + 1 := by
  classical
  have hm := hP.one_le
  have hll' : l ≠ l' := by
    rintro rfl
    exact (forestGraph G A).loopless.irrefl _ h
  by_contra hne
  push Not at hne
  obtain ⟨h1, h2⟩ := hne
  by_cases h0 : l = 0
  · subst h0
    have := two_le_degree_of_adj (hP.adj 0 (by omega)) h
      (TwoLevel.pc_ne_of_ne hP (by omega) hl' (by omega))
    rw [hP.terminal_zero.2] at this
    omega
  by_cases hlm : l = m
  · subst hlm
    have := two_le_degree_of_adj (TwoLevel.pc_fadj_pred hP (by omega) le_rfl) h
      (TwoLevel.pc_ne_of_ne hP (by omega) hl' (by omega))
    rw [hP.terminal_last.2] at this
    omega
  · have hw1 : s l' ≠ s (l - 1) := TwoLevel.pc_ne_of_ne hP hl' (by omega) (by omega)
    have hw2 : s l' ≠ s (l + 1) := TwoLevel.pc_ne_of_ne hP hl' (by omega) (by omega)
    have h12 : s (l - 1) ≠ s (l + 1) := TwoLevel.pc_ne_of_ne hP (by omega) (by omega) (by omega)
    have hsub : ({s l', s (l - 1), s (l + 1)} : Finset V) ⊆
        (forestGraph G A).neighborFinset (s l) := by
      intro v hv
      simp only [mem_insert, mem_singleton] at hv
      rcases hv with rfl | rfl | rfl
      · exact (mem_neighborFinset _ _ _).2 h
      · exact (mem_neighborFinset _ _ _).2 (TwoLevel.pc_fadj_pred hP (by omega) hl)
      · exact (mem_neighborFinset _ _ _).2 (hP.adj l (by omega))
    have h3 := card_le_card hsub
    rw [card_eq_three.2 ⟨s l', s (l - 1), s (l + 1), hw1, hw2, h12, rfl⟩,
      card_neighborFinset_eq_degree] at h3
    have := hA.2.2 (s l)
    omega

/-- The terminals of a path component are its first and its last site. -/
theorem pc_terminal_index (hP : IsPathComponent (G := G) A m s) {l : ℕ} (hl : l ≤ m)
    (ht : IsTerminal G A (s l)) : l = 0 ∨ l = m := by
  by_contra h
  push Not at h
  have := two_le_degree_of_adj (TwoLevel.pc_fadj_pred hP (by omega) hl) (hP.adj l (by omega))
    (TwoLevel.pc_ne_of_ne hP (by omega) (by omega) (by omega))
  rw [ht.2] at this
  omega

end Path

/-! ### The total rotation of the dense walk -/

theorem denseSign_cases (m l : ℕ) : denseSign m l = 1 ∨ denseSign m l = -1 := by
  unfold denseSign
  split_ifs <;> norm_num

/-- The total rotation `k · 60°` of the dense walk (`k = m` if `3 ∤ m`, `k = 2 - m` if `3 ∣ m`)
is not a multiple of `180°`. -/
theorem sin_dense_ne_zero (m : ℕ) :
    Real.sin ((if 3 ∣ m then 2 - (m : ℝ) else (m : ℝ)) * (Real.pi / 3)) ≠ 0 := by
  intro h
  obtain ⟨n, hn⟩ := Real.sin_eq_zero_iff.1 h
  by_cases h3 : 3 ∣ m
  · rw [ite_eq_left h3] at hn
    have := three_mul_eq_of_pi (n := n) (k := 2 - m) (by push_cast; linear_combination hn)
    omega
  · rw [ite_eq_right h3] at hn
    have := three_mul_eq_of_pi (n := n) (k := m) (by push_cast; linear_combination hn)
    omega

/-- **(23)** for the dense walk started at `1`: the direction `w_m` of the last site is not
real, so it is not parallel to `w₀ = 1`. -/
theorem im_walkVec_dense_ne_zero {m : ℕ} (hm : 1 ≤ m) : (walkVec (denseSign m) m).im ≠ 0 := by
  rw [walkVec_eq_rot (denseSign_cases m), sum_denseSign hm, rot_im]
  exact sin_dense_ne_zero m

/-! ### The dense walk on all path components -/

open Classical in
/-- The direction of `v` for the enumeration `S C = s₀ ⋯ s_{M C}` of the component `C`: the
dense walk started at `1`, at the position of `v`; `1` if `v` is not a site of `S C`. -/
noncomputable def denseDirAt (M : (forestGraph G A).ConnectedComponent → ℕ)
    (S : (forestGraph G A).ConnectedComponent → ℕ → V)
    (C : (forestGraph G A).ConnectedComponent) (v : V) : ℂ :=
  if h : ∃ l, l ≤ M C ∧ S C l = v then walkVec (denseSign (M C)) h.choose else 1

/-- The direction of `v` for the enumeration of its own component. -/
noncomputable def denseDir (M : (forestGraph G A).ConnectedComponent → ℕ)
    (S : (forestGraph G A).ConnectedComponent → ℕ → V) (v : V) : ℂ :=
  denseDirAt M S (comp G A v) v

theorem norm_denseDir (M : (forestGraph G A).ConnectedComponent → ℕ)
    (S : (forestGraph G A).ConnectedComponent → ℕ → V) (v : V) : ‖denseDir M S v‖ = 1 := by
  unfold denseDir denseDirAt
  split_ifs
  · exact norm_walkVec _ _
  · exact norm_one

theorem denseDir_of {M : (forestGraph G A).ConnectedComponent → ℕ}
    {S : (forestGraph G A).ConnectedComponent → ℕ → V} {C : (forestGraph G A).ConnectedComponent}
    (hP : IsPathComponent (G := G) A (M C) (S C)) (hC : comp G A (S C 0) = C) {l : ℕ}
    (hl : l ≤ M C) : denseDir M S (S C l) = walkVec (denseSign (M C)) l := by
  classical
  have hc : comp G A (S C l) = C := (TwoLevel.pc_comp_eq hP hl).trans hC
  have h : ∃ l', l' ≤ M C ∧ S C l' = S C l := ⟨l, hl, rfl⟩
  unfold denseDir
  rw [hc]
  unfold denseDirAt
  rw [dite_eq_left h]
  obtain ⟨h1, h2⟩ := h.choose_spec
  rw [hP.injOn _ h1 _ hl h2]

theorem not_isIsolate_of_fadj {s s' : V} (h : (forestGraph G A).Adj s s') : ¬ IsIsolate G A s := by
  classical
  intro hi
  have : 0 < (forestGraph G A).degree s := by
    rw [← card_neighborFinset_eq_degree]
    exact Finset.card_pos.2 ⟨s', (mem_neighborFinset _ _ _).2 h⟩
  have := hi.2
  omega

/-- **The dense walk on every path component** (Definition 6.1), for chosen enumerations of the
path components, with the direction `1` at the isolates. It satisfies (4), by (23). -/
theorem exists_dense_hexWalk (hG : IsCubicGirthFive G) (hA : IsAnchorSet G A) :
    ∃ (M : (forestGraph G A).ConnectedComponent → ℕ)
      (S : (forestGraph G A).ConnectedComponent → ℕ → V) (W : HexWalk G A),
      (∀ C, (∃ t, IsTerminal G A t ∧ comp G A t = C) →
        IsPathComponent (G := G) A (M C) (S C) ∧ comp G A (S C 0) = C) ∧
      (∀ C, (∃ t, IsTerminal G A t ∧ comp G A t = C) →
        ∀ l ≤ M C, W.u (S C l) = walkVec (denseSign (M C)) l) ∧
      W.Nonparallel := by
  classical
  -- an enumeration of every path component
  have hex : ∀ C : (forestGraph G A).ConnectedComponent, ∃ (m : ℕ) (s : ℕ → V),
      (∃ t, IsTerminal G A t ∧ comp G A t = C) →
        IsPathComponent (G := G) A m s ∧ comp G A (s 0) = C := by
    intro C
    by_cases h : ∃ t, IsTerminal G A t ∧ comp G A t = C
    · obtain ⟨t, ht, htC⟩ := h
      obtain ⟨m, s, hP, hs0⟩ := exists_isPathComponent hA ht
      exact ⟨m, s, fun _ => ⟨hP, by rw [hs0, htC]⟩⟩
    · exact ⟨0, fun _ => C.out, fun h' => absurd h' h⟩
  choose M S hMS using hex
  have hmem : ∀ {v : V} {t : V}, IsTerminal G A t → comp G A t = comp G A v →
      ∃ l ≤ M (comp G A v), S (comp G A v) l = v := by
    intro v t ht htv
    obtain ⟨hP, hC⟩ := hMS (comp G A v) ⟨t, ht, htv⟩
    exact TwoLevel.pc_mem_of_comp_eq hG hA hP hC
  let W : HexWalk G A := {
    u := denseDir M S
    norm_u := fun s _ => norm_denseDir M S s
    step := by
      intro s s' h
      obtain ⟨t, ht, htc⟩ := exists_terminal_of_not_isIsolate hA h.2.1 (not_isIsolate_of_fadj h)
      obtain ⟨hP, hC⟩ := hMS (comp G A s) ⟨t, ht, htc⟩
      obtain ⟨l, hl, hsl⟩ := TwoLevel.pc_mem_of_comp_eq hG hA hP hC
      obtain ⟨l', hl', hsl'⟩ := TwoLevel.pc_mem_of_comp_eq hG hA hP (hC.trans (comp_eq_of_adj h))
      have e1 := denseDir_of hP hC hl
      have e2 := denseDir_of hP hC hl'
      rw [hsl] at e1
      rw [hsl'] at e2
      rw [e1, e2]
      have hidx := pc_fadj_index hA hP hl hl' (by rw [hsl, hsl']; exact h)
      rcases hidx with rfl | rfl
      · rw [walkVec]
        split_ifs
        · exact Or.inl rfl
        · exact Or.inr rfl
      · rw [walkVec]
        split_ifs
        · right
          rw [mul_assoc, ω_mul_conj, mul_one]
        · left
          rw [mul_assoc, mul_comm (conj ω), ω_mul_conj, mul_one] }
  refine ⟨M, S, W, fun C hC => hMS C hC, fun C hC l hl => ?_, ?_⟩
  · obtain ⟨hP, hC'⟩ := hMS C hC
    exact denseDir_of hP hC' hl
  · rintro t t' ⟨ht, ht', htt', hc⟩
    obtain ⟨hP, hC⟩ := hMS (comp G A t) ⟨t, ht, rfl⟩
    obtain ⟨l, hl, hsl⟩ := TwoLevel.pc_mem_of_comp_eq hG hA hP hC
    obtain ⟨l', hl', hsl'⟩ := TwoLevel.pc_mem_of_comp_eq hG hA hP (hC.trans hc)
    have e1 := denseDir_of hP hC hl
    have e2 := denseDir_of hP hC hl'
    rw [hsl] at e1
    rw [hsl'] at e2
    have hl0 := pc_terminal_index hP hl (by rw [hsl]; exact ht)
    have hl0' := pc_terminal_index hP hl' (by rw [hsl']; exact ht')
    have hll' : l ≠ l' := by
      rintro rfl
      exact htt' (hsl.symm.trans hsl')
    have him := im_walkVec_dense_ne_zero (m := M (comp G A t)) hP.one_le
    show denseDir M S t' ≠ denseDir M S t ∧ denseDir M S t' ≠ -denseDir M S t
    rw [e1, e2]
    have hz0 : walkVec (denseSign (M (comp G A t))) 0 = 1 := rfl
    rcases hl0 with rfl | rfl <;> rcases hl0' with rfl | rfl
    · exact absurd rfl hll'
    · rw [hz0]
      refine ⟨fun e => him (by rw [e, one_im]), fun e => him (by rw [e, neg_im, one_im, neg_zero])⟩
    · rw [hz0]
      refine ⟨fun e => him (by rw [← e, one_im]), fun e => him ?_⟩
      have e' : walkVec (denseSign (M (comp G A t))) (M (comp G A t)) = -1 := by
        rw [← neg_neg (walkVec _ _), ← e]
      rw [e', neg_im, one_im, neg_zero]
    · exact absurd rfl hll'

/-- **Theorem 8.1**, first part (with Lemma 3.13): for a minimum set `A`, the path components of
`G - A` can be given the dense walk or its reflection so that the walks are compatible. -/
theorem exists_compatible_denseOnPaths (hG : IsCubicGirthFive G) (hA : IsMinimumSet G A) :
    ∃ W : HexWalk G A, W.Compatible ∧ W.DenseOnPaths := by
  classical
  obtain ⟨M, S, W, hMS, hdir, hnp⟩ := exists_dense_hexWalk hG hA.1
  obtain ⟨r, hr⟩ := exists_compatible_reflect hG hA W hnp
  refine ⟨W.reflect r, hr, fun v hv => ?_⟩
  obtain ⟨hP, hC⟩ := hMS (comp G A v) ⟨v, hv, rfl⟩
  refine ⟨M (comp G A v), S (comp G A v), if r (comp G A v) then -1 else 1, ?_, hP, hC, ?_⟩
  · split_ifs
    · exact Or.inr rfl
    · exact Or.inl rfl
  · intro l hl
    have hc : ∀ k ≤ M (comp G A v), comp G A (S (comp G A v) k) = comp G A v :=
      fun k hk => (TwoLevel.pc_comp_eq hP hk).trans hC
    show (if r (comp G A (S (comp G A v) (l + 1))) then conj (W.u (S (comp G A v) (l + 1)))
        else W.u (S (comp G A v) (l + 1))) =
      (if r (comp G A (S (comp G A v) l)) then conj (W.u (S (comp G A v) l))
        else W.u (S (comp G A v) l)) * _
    rw [hc l hl.le, hc (l + 1) hl, hdir _ ⟨v, hv, rfl⟩ l hl.le, hdir _ ⟨v, hv, rfl⟩ (l + 1) hl,
      walkVec]
    rcases denseSign_cases (M (comp G A v)) l with h | h <;> cases r (comp G A v) <;>
      simp [h, map_mul]
    all_goals norm_num

end FaithfulUnitDistance
