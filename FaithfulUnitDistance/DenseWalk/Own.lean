module

public import FaithfulUnitDistance.DenseWalk.OwnAux8

@[expose] public section

/-!
# Moving the own anchors (Section 7.3: Proposition 7.6, (46)–(48))

## Lean route

* `mem_K_of_saturated`: a velocity vector supported on saturated anchors of `A_P` on which the
  terminal rows vanish is put into `K` by `LoadExtAt` with `U = 0`; the triangle rows and the rows
  of `T°` other than the terminals of `P` vanish because every neighbour of a saturated anchor is
  a site of `P` (`s_mem_Tset_iff`, `N_zero`, `N_last`).
* `own` follows the paper's proof of Proposition 7.6, assembled in `OwnAux`–`OwnAux8`:
  - `exists_flex` (OwnAux): flexes with prescribed phase-`0` velocities `U` of saturated anchors
    (`q = Rot(φ) U` on `A_o`) and prescribed `Y₀ = η`; `X_flex`, `T_flex`, `T0'_flex`, `Tm'_flex`
    express `X_l`, `T_l`, `T₀'`, `Tₘ'` through `U`; `Y_succ` is the recursion (ds:Y).
  - `Phi_local`, `Phi_Omega` (OwnAux, OwnAux2): the form (ds:Phi) when only `Ω` carries motion,
    written with the polynomial `Gform` on the six offsets and the recursion `Yv`.
  - `Xw`, `Tw`, `Gform_off` (OwnAux3): the values `X_{p+k}`, `T_{p+k}` for velocities
    `u_p (wr k + wi k i)`, through the integer tables `hexA`, `hexB` of `ζ^k = A_k + B_k ζ`.
    The values of `Gform` needed in the table of the proof are polynomial identities in
    `r = Im ζ` with `r² = 3/4` (`trace_0134'`, `trace_1245'`, `trace_0235'`, `G_row2`, `G_row2'`,
    `G_row3`, `G_caseII`, `Yp_caseII`, `Ym_caseII`, `XX_caseII`), proved by `norm_num`.
  - Case (I) (OwnAux4–OwnAux6): `caseI_pos` (the anchors of `C` occupy only their terminal and
    `Ω`, by `card_inner_le_two`), `caseI_Phi_eq` ((ds:Phi) for every motion of `C`), `caseI`
    (trace of the two equal motions `w = 1, i`, (ds:trace)) and `caseI_rows` (rows two and three of
    the table; the direction `u_t` is `u_p ζ^k`, `k < 6`, by `u0_rel`, and `α = 0` or `β = 0`
    because `W_y = W_{y'} = 0`).
  - Case (II) (OwnAux7): the paper's reflection to `σ = 1` is replaced by working with
    `r = Im ζ` of either sign, and the coefficient of `ss'` is read off as
    `(Φ(1, 1) - Φ(1, -1)) / 2`; `Γ` takes the same value at both motions
    (`sq_inner_twoMotion`, `Y₀ = Y_m = 0` by `Y_const`). The excluded case `p = 1` is ruled out
    as in the paper (`u₀ = ±u₄` is impossible), so all steps from `p - 1` on have one sign.
  - `own'` (OwnAux8): the six types of Lemma 6.4 give the weights `c = -τσ_p` on `Ω`, the signs
    along `Ω`, and the positions of `i`, `j`; the special types (U5), (T1) enter case (I) through
    `κ = 1`, `c = 1`, `j = p + 5`, `u_i = u_p`.
-/

namespace FaithfulUnitDistance

namespace DenseSetting

open SimpleGraph Finset Complex Filter Topology
open scoped InnerProductSpace ComplexConjugate

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
  {ι : Type*} [Fintype ι] (S : DenseSetting G ι)

/-- The velocities of saturated anchors (lines 3071–3074): a velocity vector supported on
saturated anchors of `A_P` belongs to `K` as soon as the rows `ρ₀`, `ρₘ` vanish on it, because
all neighbours of a saturated anchor are in `P`. (From `extend_load`.) -/
theorem mem_K_of_saturated {x : ι → ℝ} (hx : S.LoadExtAt x) {ξ : V → ℂ}
    (hξ : ∀ v, ξ v ≠ 0 → v ∈ S.AP ∧ S.IsSaturated v)
    (h0 : ⟪S.u x 0, ξ S.a - ξ S.a'⟫_ℝ = 0) (hm : ⟪S.u x S.m, ξ S.b - ξ S.b'⟫_ℝ = 0) :
    ξ ∈ S.K x := by
  have hAo : ∀ v, v ∉ S.Ao → ξ v = 0 := by
    intro v hv; by_contra hne; exact hv (S.AP_subset_Ao (hξ v hne).1)
  have key : ∀ t ∈ Tset G S.A, ∀ y ∈ N G S.A t, ∀ z ∈ N G S.A t,
      ⟪S.p0 x t, ξ y - ξ z⟫_ℝ = 0 := by
    intro t ht y hy z hz
    by_cases hyz : ξ y - ξ z = 0
    · rw [hyz, inner_zero_right]
    have hw : ∃ w ∈ N G S.A t, ξ w ≠ 0 := by
      by_contra hno
      have hno' : ∀ w ∈ N G S.A t, ξ w = 0 := fun w hw => by
        by_contra hw'; exact hno ⟨w, hw, hw'⟩
      exact hyz (by rw [hno' y hy, hno' z hz, sub_self])
    obtain ⟨w, hw, hξw⟩ := hw
    have hadj : G.Adj w t := by
      have := (Finset.mem_filter.1 hw).1
      exact ((G.mem_neighborFinset t w).1 this).symm
    obtain ⟨l, hl, rfl⟩ := (hξ w hξw).2 t hadj
    rcases (S.s_mem_Tset_iff hl).1 ht with rfl | rfl
    · rw [S.N_zero] at hy hz
      rw [S.p0_s x hl]
      simp only [Finset.mem_insert, Finset.mem_singleton] at hy hz
      rcases hy with rfl | rfl <;> rcases hz with rfl | rfl
      · simp
      · exact h0
      · rw [← neg_sub, inner_neg_right, h0, neg_zero]
      · simp
    · rw [S.N_last] at hy hz
      rw [S.p0_s x hl]
      simp only [Finset.mem_insert, Finset.mem_singleton] at hy hz
      rcases hy with rfl | rfl <;> rcases hz with rfl | rfl
      · simp
      · exact hm
      · rw [← neg_sub, inner_neg_right, hm, neg_zero]
      · simp
  have := hx 0 (Submodule.zero_mem _) ξ hAo key
  rwa [zero_add] at this

/-- **Proposition 7.6.** In the situation of Lemma 7.5 the form `Φ_ij` is not identically zero on
the flexes, for all parameters at which (C1) and (C5) hold (in the paper: for which `p₀` is
regular). -/
theorem own {i j : ℕ} {α β : ℝ} (h : S.DegenPair i j α β)
    (hown : ∀ l ∈ S.partSet i j, S.IsOwn l)
    (hij : S.IsCoincident i j → S.IsOwn i ∧ S.IsOwn j) {x : ι → ℝ} (hx : S.ExtendsAt x)
    (hx' : S.LoadExtAt x) :
    ∃ q ∈ flexSpace G (S.p0 x), S.Phi i j α β x q ≠ 0 :=
  S.own' h hown hij hx hx'

end DenseSetting

end FaithfulUnitDistance
