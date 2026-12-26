module

public import FaithfulUnitDistance.Collapsed.SepWrap

@[expose] public section

/-!
# Theorem 3.10(a)

`separation_a` is the first assertion of Theorem 3.10, with the hypotheses and the conclusion of
the contract `separation_of_packet`.

**Deviation from the paper.** The paper says that the solutions of the six equations
`u_{t_ab} · (U_a - U_b) = 0` on `(ℝ²)^Q` form a two-dimensional space, hence the constant
vectors. Here the dual statement is proved: the map `Φ : (Fin 6 → ℝ) → (Fin 3 → ℂ)` sending the
coefficients of the six rows to their combination on three of the four anchors of `Q` is
injective by the independence of the rows (`rowsIndep_rowComb`), hence surjective by dimension
(`6 = 6`), so every load `m[x] - m[y]` is a combination of the six rows and vanishes on
`K(T')` (`packet_load_vanishes`).
-/

namespace FaithfulUnitDistance.Sep

open SimpleGraph Finset Complex
open scoped ComplexConjugate InnerProductSpace

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
  {A : Finset V}

section SepPacket

variable {ι : Type*} [Fintype ι]

/-- The combination `Σ_i l_i (w_i[a_i] - w_i[b_i])` of rows. -/
noncomputable def rowComb (a b : ι → V) (w : ι → ℂ) (l : ι → ℝ) : V → ℂ :=
  ∑ i, l i • (single (a i) (w i) - single (b i) (w i))

theorem rowComb_apply (a b : ι → V) (w : ι → ℂ) (l : ι → ℝ) (v : V) :
    rowComb a b w l v =
      ∑ i, l i • ((if v = a i then w i else 0) - (if v = b i then w i else 0)) := by
  simp only [rowComb, Finset.sum_apply, Pi.smul_apply, Pi.sub_apply, single, Pi.single_apply]

/-- `rowComb` as a linear map in the coefficients. -/
noncomputable def rowCombₗ (a b : ι → V) (w : ι → ℂ) : (ι → ℝ) →ₗ[ℝ] (V → ℂ) where
  toFun := rowComb a b w
  map_add' l l' := by simp only [rowComb, Pi.add_apply, add_smul, sum_add_distrib]
  map_smul' r l := by
    simp only [rowComb, Pi.smul_apply, smul_eq_mul, mul_smul, RingHom.id_apply, smul_sum]

theorem rowCombₗ_apply (a b : ι → V) (w : ι → ℂ) (l : ι → ℝ) :
    rowCombₗ a b w l = rowComb a b w l := rfl

theorem rowComb_off (a b : ι → V) (w : ι → ℂ) (l : ι → ℝ) {Q : Finset V} (ha : ∀ i, a i ∈ Q)
    (hb : ∀ i, b i ∈ Q) {v : V} (hv : v ∉ Q) : rowComb a b w l v = 0 := by
  rw [rowComb_apply]
  refine sum_eq_zero fun i _ => ?_
  have h1 : v ≠ a i := fun h => hv (h ▸ ha i)
  have h2 : v ≠ b i := fun h => hv (h ▸ hb i)
  simp [h1, h2]

theorem rowComb_sum (a b : ι → V) (w : ι → ℂ) (l : ι → ℝ) {Q : Finset V} (ha : ∀ i, a i ∈ Q)
    (hb : ∀ i, b i ∈ Q) : ∑ v ∈ Q, rowComb a b w l v = 0 := by
  simp_rw [rowComb_apply]
  rw [sum_comm]
  refine sum_eq_zero fun i _ => ?_
  rw [← smul_sum, sum_sub_distrib]
  simp [ha i, hb i]

theorem pairing_rowComb (a b : ι → V) (w : ι → ℂ) (l : ι → ℝ) (U : V → ℂ) (ha : ∀ i, a i ∈ A)
    (hb : ∀ i, b i ∈ A) :
    pairing A (rowComb a b w l) U = ∑ i, l i * (⟪w i, U (a i)⟫_ℝ - ⟪w i, U (b i)⟫_ℝ) := by
  unfold pairing rowComb
  simp only [Finset.sum_apply, Pi.smul_apply, sum_inner, real_inner_smul_left]
  rw [sum_comm]
  refine sum_congr rfl fun i _ => ?_
  rw [← mul_sum]
  congr 1
  have := pairing_single_sub (A := A) (ha i) (hb i) (w i) U
  unfold pairing at this
  exact this

/-- Rows of distinct elements of an independent set of labels, one pair per label, are
independent. -/
theorem rowsIndep_rowComb [DecidableEq ι] {u : V → ℂ} {Ts : Finset V}
    (hind : RowsIndep G A u Ts) (a b t : ι → V) (ht : ∀ i, t i ∈ Ts)
    (ha : ∀ i, a i ∈ N G A (t i)) (hb : ∀ i, b i ∈ N G A (t i)) (hab : ∀ i, a i ≠ b i)
    (htinj : Function.Injective t) (l : ι → ℝ)
    (h0 : ∀ v ∈ A, rowComb a b (fun i => u (t i)) l v = 0) : l = 0 := by
  classical
  set c : V → V → ℝ := fun s v => ∑ i, if s = t i then
    ((if v = a i then l i else 0) - (if v = b i then l i else 0)) else 0 with hc
  have hdep : IsDep G A u Ts c := by
    constructor
    · intro s _
      simp only [hc]
      rw [sum_comm]
      refine sum_eq_zero fun i _ => ?_
      by_cases hsi : s = t i
      · rw [sum_congr rfl fun v _ => if_pos hsi, sum_sub_distrib, sum_ite_eq', sum_ite_eq', hsi,
          if_pos (ha i), if_pos (hb i), sub_self]
      · exact sum_eq_zero fun v _ => if_neg hsi
    · intro v hv
      have key : ∀ s, c s v • u s = ∑ i, if s = t i then
          ((if v = a i then l i else 0) - (if v = b i then l i else 0)) • u (t i) else 0 := by
        intro s
        rw [hc]
        simp only
        rw [sum_smul]
        refine sum_congr rfl fun i _ => ?_
        by_cases h : s = t i
        · rw [if_pos h, if_pos h, h]
        · rw [if_neg h, if_neg h, zero_smul]
      simp_rw [key]
      rw [sum_comm]
      refine Eq.trans ?_ (h0 v hv)
      rw [rowComb_apply]
      refine sum_congr rfl fun i _ => ?_
      rw [sum_ite_eq']
      by_cases hvN : v ∈ N G A (t i)
      · rw [if_pos (mem_filter.2 ⟨ht i, hvN⟩)]
        split_ifs <;> simp [sub_smul, smul_sub]
      · have hnm : t i ∉ Ts.filter (fun s => v ∈ N G A s) := fun h => hvN (mem_filter.1 h).2
        rw [if_neg hnm]
        have h1 : v ≠ a i := fun h => hvN (h ▸ ha i)
        have h2 : v ≠ b i := fun h => hvN (h ▸ hb i)
        simp [h1, h2]
  funext i
  have := hind c hdep (t i) (ht i) (a i) (ha i)
  simp only [hc] at this
  rw [sum_eq_single i (fun j _ hji => by rw [if_neg (fun h => hji (htinj h).symm)])
    (fun h => absurd (mem_univ i) h)] at this
  simpa [hab i] using this

/-- The six pairs of a four-element set. -/
theorem six_pairs_inj {x y p q : V} (hxy : x ≠ y) (hxp : x ≠ p) (hxq : x ≠ q) (hyp : y ≠ p)
    (hyq : y ≠ q) (hpq : p ≠ q) (i j : Fin 6)
    (h : ({![x, x, x, y, y, p] i, ![y, p, q, p, q, q] i} : Finset V) =
      {![x, x, x, y, y, p] j, ![y, p, q, p, q, q] j}) : i = j := by
  have h1 : ![x, x, x, y, y, p] i ∈
      ({![x, x, x, y, y, p] j, ![y, p, q, p, q, q] j} : Finset V) := by
    rw [← h]; exact mem_insert_self _ _
  have h2 : ![y, p, q, p, q, q] i ∈
      ({![x, x, x, y, y, p] j, ![y, p, q, p, q, q] j} : Finset V) := by
    rw [← h]; exact mem_insert_of_mem (mem_singleton_self _)
  fin_cases i <;> fin_cases j <;>
    first
    | rfl
    | (simp [hxy, hxy.symm, hxp, hxp.symm, hxq, hxq.symm, hyp, hyp.symm, hyq, hyq.symm, hpq,
        hpq.symm] at h1 h2)

theorem Kspace_row {u U : V → ℂ} {T' : Finset V} (hU : U ∈ Kspace G A u T') {t a b : V}
    (ht : t ∈ T') (ha : a ∈ N G A t) (hb : b ∈ N G A t) : ⟪u t, U a - U b⟫_ℝ = 0 :=
  hU.2 t ht a ha b hb

/-- **Theorem 3.10 (a)**, at phases with independent rows. -/
theorem packet_load_vanishes {Q : Finset V} (hQ : IsPacket G A Q) {T' : Finset V}
    (hQT : ContainsPacket G T' Q) (hT' : T' ⊆ Tset G A) {u : V → ℂ}
    (hind : RowsIndep G A u (Tset G A)) {x y : V} (hx : x ∈ Q) (hy : y ∈ Q) (hxy : x ≠ y)
    (m : ℂ) : VanishesOn A (single x m - single y m) (Kspace G A u T') := by
  classical
  have h2 : ((Q.erase x).erase y).card = 2 := by
    rw [card_erase_of_mem (mem_erase.2 ⟨hxy.symm, hy⟩), card_erase_of_mem hx, hQ.card]
  obtain ⟨p, q, hpq, hpqe⟩ := card_eq_two.1 h2
  have hpm : p ∈ (Q.erase x).erase y := by rw [hpqe]; simp
  have hqm : q ∈ (Q.erase x).erase y := by rw [hpqe]; simp
  simp only [mem_erase] at hpm hqm
  obtain ⟨hpy, hpx, hpQ⟩ := hpm
  obtain ⟨hqy, hqx, hqQ⟩ := hqm
  have hQeq : Q = {x, y, p, q} := by
    ext v
    constructor
    · intro hv
      by_cases h1 : v = x
      · rw [h1]; simp
      by_cases h1' : v = y
      · rw [h1']; simp
      have : v ∈ (Q.erase x).erase y := mem_erase.2 ⟨h1', mem_erase.2 ⟨h1, hv⟩⟩
      rw [hpqe] at this
      simp only [mem_insert, mem_singleton] at this ⊢
      tauto
    · intro hv
      simp only [mem_insert, mem_singleton] at hv
      rcases hv with rfl | rfl | rfl | rfl
      · exact hx
      · exact hy
      · exact hpQ
      · exact hqQ
  set a : Fin 6 → V := ![x, x, x, y, y, p] with hadef
  set b : Fin 6 → V := ![y, p, q, p, q, q] with hbdef
  have ha : ∀ i, a i ∈ Q := by intro i; fin_cases i <;> simp [hadef, hx, hy, hpQ]
  have hb : ∀ i, b i ∈ Q := by intro i; fin_cases i <;> simp [hbdef, hy, hpQ, hqQ]
  have hab : ∀ i, a i ≠ b i := by
    intro i
    fin_cases i <;> simp [hadef, hbdef, hxy, hpx.symm, hqx.symm, hpy.symm, hqy.symm, hpq]
  have hsite : ∀ i, ∃ s, G.Adj (a i) s ∧ G.Adj (b i) s := fun i =>
    hQ.site _ (ha i) _ (hb i) (hab i)
  choose t ht using hsite
  have htT : ∀ i, t i ∈ T' := fun i => hQT _ (ha i) _ (hb i) (hab i) _ (ht i).1 (ht i).2
  have haN : ∀ i, a i ∈ N G A (t i) := fun i => mem_N_of_adj (ht i).1.symm (hQ.subset (ha i))
  have hbN : ∀ i, b i ∈ N G A (t i) := fun i => mem_N_of_adj (ht i).2.symm (hQ.subset (hb i))
  have htinj : Function.Injective t := by
    intro i j hij
    refine six_pairs_inj hxy hpx.symm hqx.symm hpy.symm hqy.symm hpq i j ?_
    exact hQ.distinct _ (ha i) _ (hb i) _ (ha j) _ (hb j) (t i) (hab i) (hab j) (ht i).1 (ht i).2
      (hij ▸ (ht j).1) (hij ▸ (ht j).2)
  set w : Fin 6 → ℂ := fun i => u (t i) with hw
  set e : Fin 3 → V := ![x, y, p] with hedef
  let Φ : (Fin 6 → ℝ) →ₗ[ℝ] (Fin 3 → ℂ) := LinearMap.pi (fun j =>
    (LinearMap.proj (R := ℝ) (φ := fun _ : V => ℂ) (e j)).comp (rowCombₗ a b w))
  have hΦ : ∀ l j, Φ l j = rowComb a b w l (e j) := fun l j => rfl
  have hxQ' : x ∉ ({y, p, q} : Finset V) := by simp [hxy, hpx.symm, hqx.symm]
  have hyQ' : y ∉ ({p, q} : Finset V) := by simp [hpy.symm, hqy.symm]
  have hpQ' : p ∉ ({q} : Finset V) := by simp [hpq]
  have hdet : ∀ f : V → ℂ, (∀ v ∉ Q, f v = 0) → ∑ v ∈ Q, f v = 0 → f x = 0 → f y = 0 →
      f p = 0 → ∀ v, f v = 0 := by
    intro f hoff hsum h1 h2 h3 v
    by_cases hv : v ∈ Q
    · rw [hQeq, sum_insert hxQ', sum_insert hyQ', sum_insert hpQ', sum_singleton] at hsum
      have h4 : f q = 0 := by linear_combination hsum - h1 - h2 - h3
      rw [hQeq] at hv
      simp only [mem_insert, mem_singleton] at hv
      rcases hv with rfl | rfl | rfl | rfl
      · exact h1
      · exact h2
      · exact h3
      · exact h4
    · exact hoff v hv
  have hinj : Function.Injective Φ := by
    refine (injective_iff_map_eq_zero Φ).2 fun l hl => ?_
    have hz := hdet (rowComb a b w l) (fun v hv => rowComb_off a b w l ha hb hv)
      (rowComb_sum a b w l ha hb) ((hΦ l 0).symm.trans (congrFun hl 0))
      ((hΦ l 1).symm.trans (congrFun hl 1)) ((hΦ l 2).symm.trans (congrFun hl 2))
    exact rowsIndep_rowComb hind a b t (fun i => hT' (htT i)) haN hbN hab htinj l
      (fun v _ => hz v)
  have hsurj : Function.Surjective Φ :=
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
      (by simp [Module.finrank_pi_fintype, Complex.finrank_real_complex])).1 hinj
  obtain ⟨l, hl⟩ := hsurj (fun j => (single x m - single y m) (e j))
  have hsx : ∀ z ∈ Q, ∑ v' ∈ Q, single z m v' = m := by
    intro z hz
    simp [single, Pi.single_apply, hz]
  have heq : rowComb a b w l = single x m - single y m := by
    funext v
    refine sub_eq_zero.1 (hdet (fun v => rowComb a b w l v - (single x m - single y m) v)
      (fun v hv => ?_) ?_ ?_ ?_ ?_ v)
    · have h1 : v ≠ x := fun h => hv (h ▸ hx)
      have h2 : v ≠ y := fun h => hv (h ▸ hy)
      simp [rowComb_off a b w l ha hb hv, single, h1, h2]
    · simp only [Pi.sub_apply]
      rw [sum_sub_distrib, sum_sub_distrib, rowComb_sum a b w l ha hb, hsx x hx,
        hsx y hy, sub_self, sub_self]
    · exact sub_eq_zero.2 ((hΦ l 0).symm.trans (congrFun hl 0))
    · exact sub_eq_zero.2 ((hΦ l 1).symm.trans (congrFun hl 1))
    · exact sub_eq_zero.2 ((hΦ l 2).symm.trans (congrFun hl 2))
  intro U hU
  rw [← heq, pairing_rowComb a b w l U (fun i => hQ.subset (ha i)) (fun i => hQ.subset (hb i))]
  refine sum_eq_zero fun i _ => ?_
  rw [← inner_sub_right, Kspace_row hU (htT i) (haN i) (hbN i), mul_zero]

/-- **Theorem 3.10 (a)**. -/
theorem separation_a (hG : IsCubicGirthFive G) (hA : IsMinimumSet G A) (W : HexWalk G A)
    (hW : W.Nonparallel) {T' : Finset V} (hT' : T' ⊆ Tset G A) {Q : Finset V}
    (hQ : IsPacket G A Q) (hQT : ContainsPacket G T' Q) {x y : V} (hx : x ∈ Q) (hy : y ∈ Q) :
    Generic (fun φ : Phase G A => ∀ U ∈ Kspace G A (W.dir φ) T', U x = U y) := by
  refine (rowsIndep_generic hG hA W hW).mono fun φ hind => ?_
  by_cases hxy : x = y
  · intro U _; rw [hxy]
  exact eq_of_vanishesOn (hQ.subset hx) (hQ.subset hy)
    (fun m => packet_load_vanishes hQ hQT hT' hind hx hy hxy m)

end SepPacket

end FaithfulUnitDistance.Sep
