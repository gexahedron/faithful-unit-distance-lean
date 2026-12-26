module

public import FaithfulUnitDistance.DenseWalk.OwnAux2

@[expose] public section

/-!
# Proposition 7.6: values of the form on `Ω`

The values `X_{p+k}`, `T_{p+k}` for anchor velocities `u_p (w_k)` with `w_k = wr k + wi k i`
(`Xw`, `Tw`), and the values of `Gform` for the motions of the table in the proof of
Proposition 7.6: the traces of the equal motions (`trace_*`), the motions of rows two and three
(`G_row2`, `G_row2'`, `G_row3`) and the `ss'`-difference of case (II) (`G_caseII`).
-/

namespace FaithfulUnitDistance

namespace DenseSetting

open SimpleGraph Finset Complex Filter Topology
open scoped InnerProductSpace ComplexConjugate

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
  {ι : Type*} [Fintype ι] (S : DenseSetting G ι)

/-- `X` at the offset `k` for the velocity `u_p (wr k + wi k i)`. -/
noncomputable def Xw (wr wi : ℕ → ℝ) (r : ℝ) (k : ℕ) : ℝ :=
  ((hexA k : ℝ) + (hexB k : ℝ) / 2) * wr k + (hexB k : ℝ) * r * wi k

/-- `T` at the offset `k` for the velocity `u_p (wr k + wi k i)`. -/
noncomputable def Tw (wr wi : ℕ → ℝ) (r : ℝ) (k : ℕ) : ℝ :=
  -((hexB k : ℝ) * r) * wr k + ((hexA k : ℝ) + (hexB k : ℝ) / 2) * wi k

/-- The indicator of a set of offsets. -/
noncomputable def s7_ind (D : Finset ℕ) (k : ℕ) : ℝ := if k ∈ D then 1 else 0

theorem Yv_congr {X X' : ℕ → ℝ} (h : ∀ k < 6, X k = X' k) (r y₀ : ℝ) :
    ∀ k < 6, Yv X r y₀ k = Yv X' r y₀ k := by
  intro k hk
  induction k with
  | zero => rfl
  | succ k ih => simp only [Yv]; rw [ih (by omega), h k (by omega), h (k + 1) hk]

theorem Gform_congr {X X' T T' : ℕ → ℝ} (hX : ∀ k < 6, X k = X' k) (hT : ∀ k < 6, T k = T' k)
    (r y₀ : ℝ) : Gform X T r y₀ = Gform X' T' r y₀ := by
  have hY := Yv_congr hX r y₀
  unfold Gform
  congr 1
  · refine Finset.sum_congr rfl (fun k hk => ?_)
    have hk' := Finset.mem_range.1 hk
    rw [hX k hk', hT k hk', hY k hk']
  · congr 1
    refine Finset.sum_congr rfl (fun k hk => ?_)
    have hk' := Finset.mem_range.1 hk
    rw [hX k (by omega), hX (k + 1) (by omega)]

/-- The values `X_{p+k}`, `T_{p+k}` of a flex whose anchor velocities at the positions of `Ω` are
`u_p (wr k + wi k i)`. -/
theorem XT_off {x : ι → ℝ} {q : V → ℂ} (hq : q ∈ flexSpace G (S.p0 x)) {U : V → ℂ}
    (hqU : ∀ v ∈ S.Ao, q v = rot (x S.φ) * U v) {p : ℕ} (hp : p + 5 ≤ S.m)
    (hunif : ∀ k, p ≤ k → k < p + 5 → S.σ k = S.σ p) {wr wi : ℕ → ℝ}
    (hloc : ∀ k < 6, U (S.anc (p + k)) = S.u0 p * ⟨wr k, wi k⟩) :
    ∀ k < 6, S.X x q (p + k) = Xw wr wi (s7_stepRot (S.σ p)).im k ∧
      S.T x q (p + k) = Tw wr wi (s7_stepRot (S.σ p)).im k := by
  intro k hk
  rw [S.X_flex_anc hq hqU (by omega), S.T_flex hqU (by omega), hloc k hk,
    S.X_hex hunif (by omega) hk, S.T_hex hunif (by omega) hk]
  exact ⟨rfl, rfl⟩

theorem Gform_off {x : ι → ℝ} {q : V → ℂ} (hq : q ∈ flexSpace G (S.p0 x)) {U : V → ℂ}
    (hqU : ∀ v ∈ S.Ao, q v = rot (x S.φ) * U v) {p : ℕ} (hp : p + 5 ≤ S.m)
    (hunif : ∀ k, p ≤ k → k < p + 5 → S.σ k = S.σ p) {wr wi : ℕ → ℝ}
    (hloc : ∀ k < 6, U (S.anc (p + k)) = S.u0 p * ⟨wr k, wi k⟩) (y₀ : ℝ) :
    Gform (fun k => S.X x q (p + k)) (fun k => S.T x q (p + k)) (s7_stepRot (S.σ p)).im y₀ =
      Gform (Xw wr wi (s7_stepRot (S.σ p)).im) (Tw wr wi (s7_stepRot (S.σ p)).im)
        (s7_stepRot (S.σ p)).im y₀ :=
  Gform_congr (fun k hk => (S.XT_off hq hqU hp hunif hloc k hk).1)
    (fun k hk => (S.XT_off hq hqU hp hunif hloc k hk).2) _ _

/-! ### Traces of the equal motions -/

theorem trace_0134' {r : ℝ} (hr : r ^ 2 = 3 / 4) (y₀ y₁ : ℝ) :
    Gform (Xw (s7_ind {0, 1, 3, 4}) (fun _ => 0) r) (Tw (s7_ind {0, 1, 3, 4}) (fun _ => 0) r) r y₀ +
      Gform (Xw (fun _ => 0) (s7_ind {0, 1, 3, 4}) r) (Tw (fun _ => 0) (s7_ind {0, 1, 3, 4}) r) r y₁ =
      -4 / 3 := by
  simp only [Gform, Yv, Xw, Tw, s7_ind, Finset.sum_range_succ, Finset.sum_range_zero,
    Finset.mem_insert, Finset.mem_singleton]
  norm_num [hexA, hexB]
  nlinarith [hr]

theorem trace_1245' {r : ℝ} (hr : r ^ 2 = 3 / 4) (y₀ y₁ : ℝ) :
    Gform (Xw (s7_ind {1, 2, 4, 5}) (fun _ => 0) r) (Tw (s7_ind {1, 2, 4, 5}) (fun _ => 0) r) r y₀ +
      Gform (Xw (fun _ => 0) (s7_ind {1, 2, 4, 5}) r) (Tw (fun _ => 0) (s7_ind {1, 2, 4, 5}) r) r y₁ =
      -4 / 3 := by
  simp only [Gform, Yv, Xw, Tw, s7_ind, Finset.sum_range_succ, Finset.sum_range_zero,
    Finset.mem_insert, Finset.mem_singleton]
  norm_num [hexA, hexB]
  nlinarith [hr]

theorem trace_0235' {r : ℝ} (hr : r ^ 2 = 3 / 4) (y₀ y₁ : ℝ) :
    Gform (Xw (s7_ind {0, 2, 3, 5}) (fun _ => 0) r) (Tw (s7_ind {0, 2, 3, 5}) (fun _ => 0) r) r y₀ +
      Gform (Xw (fun _ => 0) (s7_ind {0, 2, 3, 5}) r) (Tw (fun _ => 0) (s7_ind {0, 2, 3, 5}) r) r y₁ =
      0 := by
  simp only [Gform, Yv, Xw, Tw, s7_ind, Finset.sum_range_succ, Finset.sum_range_zero,
    Finset.mem_insert, Finset.mem_singleton]
  norm_num [hexA, hexB]
  nlinarith [hr]

/-! ### Rows two and three -/

/-- A function on the offsets with the value `u` at `0, 3` and `v` at `2, 5`. -/
noncomputable def two03 (u v : ℝ) (k : ℕ) : ℝ :=
  if k = 0 ∨ k = 3 then u else if k = 2 ∨ k = 5 then v else 0

/-- Row two, `u_t = ±u_p`: velocity `e J u_p` for the anchor of the offsets `0, 3`. -/
theorem G_row2 {r e : ℝ} (he : e ^ 2 = 1) (y₀ : ℝ) :
    Gform (Xw (two03 0 0) (two03 e 0) r) (Tw (two03 0 0) (two03 e 0) r) r y₀ = -2 := by
  simp only [Gform, Yv, Xw, Tw, two03, Finset.sum_range_succ, Finset.sum_range_zero]
  norm_num [hexA, hexB]
  ring_nf
  rw [he]; ring

/-- Row two, `u_t = ±u_{p+2}`: velocity `e J u_{p+2}` for the anchor of the offsets `2, 5`. -/
theorem G_row2' {r e : ℝ} (hr : r ^ 2 = 3 / 4) (he : e ^ 2 = 1) (y₀ : ℝ) :
    Gform (Xw (two03 0 (-(e * r))) (two03 0 (-e / 2)) r)
      (Tw (two03 0 (-(e * r))) (two03 0 (-e / 2)) r) r y₀ = -2 := by
  have h4 : r ^ 4 = 9 / 16 := by rw [show r ^ 4 = (r ^ 2) ^ 2 by ring, hr]; norm_num
  simp only [Gform, Yv, Xw, Tw, two03, Finset.sum_range_succ, Finset.sum_range_zero]
  norm_num [hexA, hexB]
  ring_nf
  rw [he, h4, hr]; ring

/-- Row three, `u_t = ±u_{p+1}`: velocities `e (1 + J) u_{p+1}` and `e u_{p+1}` for the anchors of
the offsets `0, 3` and `2, 5`. -/
theorem G_row3 {r e : ℝ} (hr : r ^ 2 = 3 / 4) (he : e ^ 2 = 1) (y₀ : ℝ) :
    Gform (Xw (two03 (e * (1 / 2 - r)) (e / 2)) (two03 (e * (r + 1 / 2)) (e * r)) r)
      (Tw (two03 (e * (1 / 2 - r)) (e / 2)) (two03 (e * (r + 1 / 2)) (e * r)) r) r y₀ =
      -16 / 3 * r := by
  have h3 : r ^ 3 = 3 / 4 * r := by rw [pow_succ, hr]
  have h4 : r ^ 4 = 9 / 16 := by rw [show r ^ 4 = (r ^ 2) ^ 2 by ring, hr]; norm_num
  simp only [Gform, Yv, Xw, Tw, two03, Finset.sum_range_succ, Finset.sum_range_zero]
  norm_num [hexA, hexB]
  ring_nf
  rw [he, h4, h3, hr]; ring

/-! ### Case (II) -/

/-- Real parts of the velocities of case (II) (`s = 1`): `J u_{p+2}` at the offsets `0, 4`,
`s' J u_{p+3}` at the offsets `1, 5`. -/
noncomputable def wrII (r : ℝ) (k : ℕ) : ℝ := if k = 0 ∨ k = 4 then -r else 0

/-- Imaginary parts of the velocities of case (II). -/
noncomputable def wiII (s' : ℝ) (k : ℕ) : ℝ :=
  if k = 0 ∨ k = 4 then -1 / 2 else if k = 1 ∨ k = 5 then -s' else 0

theorem G_caseII {r : ℝ} (hr : r ^ 2 = 3 / 4) :
    Gform (Xw (wrII r) (wiII 1) r) (Tw (wrII r) (wiII 1) r) r (1 / 2) -
      Gform (Xw (wrII r) (wiII (-1)) r) (Tw (wrII r) (wiII (-1)) r) r (1 / 2) = -12 := by
  have h4 : r ^ 4 = 9 / 16 := by rw [show r ^ 4 = (r ^ 2) ^ 2 by ring, hr]; norm_num
  simp only [Gform, Yv, Xw, Tw, wrII, wiII, Finset.sum_range_succ, Finset.sum_range_zero]
  norm_num [hexA, hexB]
  ring_nf
  rw [h4, hr]; ring

theorem Yp_caseII {r s' : ℝ} (hr : r ^ 2 = 3 / 4) :
    -(2 * r / 3 * Xw (wrII r) (wiII s') r 0) = 1 / 2 := by
  simp only [Xw, wrII, wiII]
  norm_num [hexA, hexB]
  ring_nf
  rw [hr]; ring

theorem Ym_caseII {r s' : ℝ} (hr : r ^ 2 = 3 / 4) :
    Yv (Xw (wrII r) (wiII s') r) r (1 / 2) 5 - 2 * r / 3 * Xw (wrII r) (wiII s') r 5 = 0 := by
  simp only [Yv, Xw, wrII, wiII]
  norm_num [hexA, hexB]
  ring_nf
  rw [hr]; ring

theorem XX_caseII {r : ℝ} (hr : r ^ 2 = 3 / 4) :
    Xw (wrII r) (wiII 1) r 0 * Xw (wrII r) (wiII 1) r 5 -
      Xw (wrII r) (wiII (-1)) r 0 * Xw (wrII r) (wiII (-1)) r 5 = -3 / 2 := by
  simp only [Xw, wrII, wiII]
  norm_num [hexA, hexB]
  ring_nf
  rw [hr]; ring

end DenseSetting

end FaithfulUnitDistance
