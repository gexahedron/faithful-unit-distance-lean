module

public import FaithfulUnitDistance.Collapsed.Separation
public import FaithfulUnitDistance.Collapsed.SepOutStops

@[expose] public section

/-!
# Theorem 3.11

`outsider_a` and `outsider_b`, with the hypotheses and the conclusions of the contracts
`outsider_of_packet` and `outsider`. Part (a) follows from `separation_a` and the fact that
`u_t · U_a` does not depend on `a ∈ N_t` on `K(T')`. Part (b): if the conclusion fails, the load
`u_t[a] - u_t[x]` vanishes on `K(T')`, `vanishesOn_Kspace_iff` gives coefficients `c₀`, and
`c = c₀ - [(t, a)]` is the dependence of `Λ` of the paper, written with physical incidences.
-/

namespace FaithfulUnitDistance.Sep

open SimpleGraph Finset Complex
open scoped ComplexConjugate InnerProductSpace

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
  {A : Finset V}

section OutWrap

/-- **Theorem 3.11 (a).** -/
theorem outsider_a (hG : IsCubicGirthFive G) (hA : IsMinimumSet G A) (W : HexWalk G A)
    (hW : W.Nonparallel) {T' : Finset V} (hT' : T' ⊆ Tset G A) {t a x : V} (ht : t ∈ T')
    (ha : a ∈ N G A t)
    (h : ∃ Q, IsPacket G A Q ∧ ContainsPacket G T' Q ∧ x ∈ Q ∧ 2 ≤ (Q ∩ N G A t).card) :
    Generic (fun φ : Phase G A =>
      ∀ U ∈ Kspace G A (W.dir φ) T', ⟪W.dir φ t, U a - U x⟫_ℝ = 0) := by
  obtain ⟨Q, hQ, hQT, hxQ, h2⟩ := h
  obtain ⟨b, hb⟩ : (Q ∩ N G A t).Nonempty := card_pos.1 (by omega)
  rw [mem_inter] at hb
  refine (separation_a hG hA W hW hT' hQ hQT hb.1 hxQ).mono fun φ hφ U hU => ?_
  rw [← hφ U hU]
  exact Kspace_row hU ht ha hb.2

/-- **Theorem 3.11 (b).** -/
theorem outsider_b (hG : IsCubicGirthFive G) (hA : IsMinimumSet G A) (W : HexWalk G A)
    (hW : W.Nonparallel) {T' : Finset V} (hT' : T' ⊆ Tset G A) {t a x : V} (ht : t ∈ T')
    (ha : a ∈ N G A t) (hx : x ∈ A) (hxN : x ∉ N G A t)
    (h : ¬ ∃ Q, IsPacket G A Q ∧ ContainsPacket G T' Q ∧ x ∈ Q ∧ 2 ≤ (Q ∩ N G A t).card) :
    Generic (fun φ : Phase G A =>
      ∃ U ∈ Kspace G A (W.dir φ) T', ⟪W.dir φ t, U a - U x⟫_ℝ ≠ 0) := by
  have hsl := (generic_circuitFree hG hA W hW (outLabels G A T' t x) (fun l s hl => by
    simp only [outLabels, Sum.inl.injEq] at hl
    rw [← hl]
    exact mem_Tset.1 (hT' (elemOf_mem T' l)))).slice
  refine ((generic_dir_nonPar hG W hW).and hsl).mono fun φ ⟨hpar, hψ⟩ => ?_
  by_contra hcon
  push_neg at hcon
  have hT'A : ∀ s ∈ T', s ∉ A := fun s hs => (mem_Tset.1 (hT' hs)).1
  have haA : a ∈ A := mem_A_of_mem_N ha
  have hax : a ≠ x := fun h => hxN (h ▸ ha)
  have hvan : VanishesOn A (single a (W.dir φ t) - single x (W.dir φ t))
      (Kspace G A (W.dir φ) T') := by
    intro U hU
    rw [pairing_single_sub haA hx, ← inner_sub_right]
    exact hcon U hU
  obtain ⟨c0, hc0s, hc0b⟩ := (vanishesOn_Kspace_iff (W.dir φ) T' hT'A _).1 hvan
  obtain ⟨ψ, hcf⟩ := hψ.nonempty
  have hunit : ∀ s ∈ T', W.dir φ s ≠ 0 := fun s hs h0 => by
    have := W.sep_norm_dir φ (hT'A s hs)
    rw [h0, norm_zero] at this
    exact zero_ne_one this
  have hpar' : ∀ s ∈ T', ∀ s' ∈ T', s ≠ s' → NonPar (W.dir φ s) (W.dir φ s') :=
    fun s hs s' hs' hne => hpar s (hT' hs) s' (hT' hs') hne
  set c : V → V → ℝ := fun s v => if s = t ∧ v = a then c0 s v - 1 else c0 s v with hcdef
  have hsum0 : ∀ s ∈ T', s ≠ t → ∑ v ∈ N G A s, c s v = 0 := by
    intro s hs hst
    rw [sum_congr rfl fun v _ => (if_neg (fun h => hst h.1) : c s v = c0 s v)]
    exact hc0s s hs
  have hsumt : ∑ v ∈ N G A t, c t v = -1 := by
    have e : ∀ v, c t v = c0 t v - if v = a then 1 else 0 := by
      intro v
      by_cases hva : v = a
      · simp [hcdef, hva]
      · simp [hcdef, hva]
    rw [sum_congr rfl fun v _ => e v, sum_sub_distrib, hc0s t ht, sum_ite_eq', if_pos ha]
    ring
  have hbal : ∀ v ∈ A, v ≠ x →
      ∑ s ∈ T'.filter (fun s => v ∈ N G A s), c s v • W.dir φ s = 0 := by
    intro v hv hvx
    have e : ∀ s, c s v • W.dir φ s =
        c0 s v • W.dir φ s - (if s = t ∧ v = a then W.dir φ s else 0) := by
      intro s
      by_cases hs : s = t ∧ v = a
      · simp only [hcdef, if_pos hs, sub_smul, one_smul]
      · simp only [hcdef, if_neg hs, sub_zero]
    rw [sum_congr rfl fun s _ => e s, sum_sub_distrib, hc0b v hv]
    by_cases hva : v = a
    · rw [sum_eq_single_of_mem t (mem_filter.2 ⟨ht, hva ▸ ha⟩) (fun s _ hst => by simp [hst])]
      simp [single, Pi.single_apply, hva, hax]
    · rw [sum_eq_zero (fun s _ => by simp [hva])]
      simp [single, Pi.single_apply, hva, hvx]
  have hbalx : ∑ s ∈ T'.filter (fun s => x ∈ N G A s), c s x • W.dir φ s = -W.dir φ t := by
    rw [sum_congr rfl fun s _ => (by
      rw [show c s x = c0 s x from if_neg (fun h => hax h.2.symm)] :
        c s x • W.dir φ s = c0 s x • W.dir φ s), hc0b x hx]
    simp [single, Pi.single_apply, Ne.symm hax]
  have htri : ∀ v ∈ A, v ≠ x → (actAt G A T' c v).Nonempty → (actAt G A T' c v).card = 3 :=
    fun v hv hvx hne => (actAt_trivalent hG hT' hpar' hunit hv (hbal v hv hvx) hne).1
  have D : OutData G A T' (W.dir φ) t x c := {
    hG := hG
    hA := hA
    hT := hT'
    htT := ht
    hx := hx
    hxN := hxN
    par := hpar'
    unit := hunit
    sum0 := hsum0
    sumt := hsumt
    bal := hbal
    balx := hbalx
    forest := fun S E hSA hxS hS hE =>
      out_forest hG W φ ψ hcf hsum0 hbal htri S E hSA hxS hS hE }
  exact D.core h

end OutWrap

end FaithfulUnitDistance.Sep
