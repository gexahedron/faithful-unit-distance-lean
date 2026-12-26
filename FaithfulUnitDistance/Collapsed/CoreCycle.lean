module

public import Mathlib.Data.Fintype.Pigeonhole
public import Mathlib.Data.Finset.Card
public import Mathlib.Algebra.Group.Fin.Basic

@[expose] public section

/-!
# Cycles of edge labels

An abstract form of the last step of the proof of Theorem 3.7: if every label active at an anchor
has exactly two active anchors, every active anchor has a second active label, and two labels share
at most one anchor, then the active labels contain a cycle of length at least three. We follow a
non-backtracking walk and take the shortest closed stretch of it.
-/

namespace FaithfulUnitDistance

open Finset

/-- A set of three elements containing two given distinct ones. -/
theorem exists_eq_triple {α : Type*} [DecidableEq α] {s : Finset α} (hs : s.card = 3) {a b : α}
    (ha : a ∈ s) (hb : b ∈ s) (hab : a ≠ b) : ∃ g, g ≠ a ∧ g ≠ b ∧ s = {a, b, g} := by
  have hb' : b ∈ s.erase a := Finset.mem_erase.2 ⟨Ne.symm hab, hb⟩
  have hc : ((s.erase a).erase b).card = 1 := by
    rw [Finset.card_erase_of_mem hb', Finset.card_erase_of_mem ha, hs]
  obtain ⟨g, hg⟩ := Finset.card_eq_one.1 hc
  have hgm : g ∈ (s.erase a).erase b := by rw [hg]; exact Finset.mem_singleton_self g
  refine ⟨g, Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hgm), Finset.ne_of_mem_erase hgm, ?_⟩
  rw [← Finset.insert_erase ha, ← Finset.insert_erase hb', hg]

theorem fin_val_add_one_eq {k : ℕ} (j : Fin (k + 3)) :
    ((j + 1 : Fin (k + 3)) : ℕ) = if (j : ℕ) = k + 2 then 0 else (j : ℕ) + 1 := by
  rw [Fin.val_add_one]
  by_cases h : (j : ℕ) = k + 2
  · rw [if_pos (Fin.ext (by simp [h])), if_pos h]
  · rw [if_neg (fun h' => h (by rw [h']; simp)), if_neg h]

variable {V L : Type*} [DecidableEq V]

/-- **Cycles.** Labels with two active anchors each, a second label at every active anchor, two
labels sharing at most one anchor: there is a cycle `x_0, e_0, x_1, …, e_{k+2}` with distinct
anchors and distinct labels. -/
theorem exists_label_cycle [Finite V] (act : L → Finset V)
    (hcard : ∀ l a, a ∈ act l → (act l).card = 2)
    (hdeg : ∀ l a, a ∈ act l → ∃ l', l' ≠ l ∧ a ∈ act l')
    (hsimple : ∀ l l' a b, a ≠ b → a ∈ act l → b ∈ act l → a ∈ act l' → b ∈ act l' → l = l')
    {l0 : L} {a0 : V} (h0 : a0 ∈ act l0) :
    ∃ (k : ℕ) (xs : Fin (k + 3) → V) (es : Fin (k + 3) → L),
      Function.Injective xs ∧ Function.Injective es ∧ ∀ i, act (es i) = {xs i, xs (i + 1)} := by
  classical
  have hother : ∀ l a, a ∈ act l → ∃ b, b ≠ a ∧ act l = {a, b} := by
    intro l a ha
    obtain ⟨x, y, hxy, he⟩ := Finset.card_eq_two.1 (hcard l a ha)
    rw [he] at ha ⊢
    rcases Finset.mem_insert.1 ha with h | h
    · subst h; exact ⟨y, Ne.symm hxy, rfl⟩
    · rw [Finset.mem_singleton] at h
      subst h; exact ⟨x, hxy, Finset.pair_comm _ _⟩
  have hstep : ∀ d : V × L, d.1 ∈ act d.2 → ∃ d' : V × L,
      d'.1 ∈ act d'.2 ∧ d'.1 ≠ d.1 ∧ act d.2 = {d.1, d'.1} ∧ d'.2 ≠ d.2 := by
    rintro ⟨a, l⟩ ha
    obtain ⟨b, hba, hl⟩ := hother l a ha
    have hb : b ∈ act l := by rw [hl]; simp
    obtain ⟨l', hl', hbl'⟩ := hdeg l b hb
    exact ⟨(b, l'), hbl', hba, hl, hl'⟩
  let nxt : V × L → V × L := fun d => if h : d.1 ∈ act d.2 then (hstep d h).choose else d
  have hnxt : ∀ d : V × L, d.1 ∈ act d.2 → (nxt d).1 ∈ act (nxt d).2 ∧ (nxt d).1 ≠ d.1 ∧
      act d.2 = {d.1, (nxt d).1} ∧ (nxt d).2 ≠ d.2 := by
    intro d hd
    simp only [nxt, dif_pos hd]
    exact (hstep d hd).choose_spec
  let sq : ℕ → V × L := fun n => nxt^[n] (a0, l0)
  have hsucc : ∀ n, sq (n + 1) = nxt (sq n) := fun n => Function.iterate_succ_apply' nxt n _
  have hP : ∀ n, (sq n).1 ∈ act (sq n).2 := by
    intro n
    induction n with
    | zero => exact h0
    | succ n ih => rw [hsucc]; exact (hnxt _ ih).1
  let a : ℕ → V := fun n => (sq n).1
  let e : ℕ → L := fun n => (sq n).2
  have hact : ∀ n, act (e n) = {a n, a (n + 1)} := by
    intro n
    simp only [a, e, hsucc]
    exact (hnxt _ (hP n)).2.2.1
  have hne : ∀ n, a (n + 1) ≠ a n := by
    intro n
    simp only [a, hsucc]
    exact (hnxt _ (hP n)).2.1
  have hback : ∀ n, e (n + 1) ≠ e n := by
    intro n
    simp only [e, hsucc]
    exact (hnxt _ (hP n)).2.2.2
  -- a repeated anchor, with the shortest gap
  have hrep : ∃ d, 0 < d ∧ ∃ i, a i = a (i + d) := by
    obtain ⟨i, j, hij, h⟩ := Finite.exists_ne_map_eq_of_infinite a
    rcases Nat.lt_or_gt_of_ne hij with h' | h'
    · exact ⟨j - i, by omega, i, by rw [h, Nat.add_sub_cancel' h'.le]⟩
    · exact ⟨i - j, by omega, j, by rw [← h, Nat.add_sub_cancel' h'.le]⟩
  obtain ⟨hd0, i, hi⟩ := Nat.find_spec hrep
  set d := Nat.find hrep with hd
  have hmin : ∀ d', 0 < d' → d' < d → ∀ i', a i' ≠ a (i' + d') := by
    intro d' hd' hlt i' h
    exact Nat.find_min hrep hlt ⟨hd', i', h⟩
  have hwin : ∀ j1 j2, j1 < d → j2 < d → a (i + j1) = a (i + j2) → j1 = j2 := by
    intro j1 j2 h1 h2 h
    by_contra hne'
    rcases Nat.lt_or_gt_of_ne hne' with h' | h'
    · exact hmin (j2 - j1) (by omega) (by omega) (i + j1)
        (by rw [show i + j1 + (j2 - j1) = i + j2 by omega]; exact h)
    · exact hmin (j1 - j2) (by omega) (by omega) (i + j2)
        (by rw [show i + j2 + (j1 - j2) = i + j1 by omega]; exact h.symm)
  have hd1 : d ≠ 1 := by
    intro h1
    rw [h1] at hi
    exact hne i hi.symm
  have hd2 : d ≠ 2 := by
    intro h2
    rw [h2] at hi
    have e1 := hact i
    have e2 := hact (i + 1)
    have hi' : a (i + 1 + 1) = a i := hi.symm
    rw [hi'] at e2
    have : e i = e (i + 1) := hsimple _ _ (a i) (a (i + 1)) (hne i).symm
      (by rw [e1]; simp) (by rw [e1]; simp) (by rw [e2]; simp) (by rw [e2]; simp)
    exact hback i this.symm
  obtain ⟨k, hk⟩ : ∃ k, d = k + 3 := ⟨d - 3, by omega⟩
  have hclose : a (i + (k + 3)) = a i := by rw [← hk]; exact hi.symm
  -- the cycle
  refine ⟨k, fun j => a (i + j), fun j => e (i + j), ?_, ?_, ?_⟩
  · intro j1 j2 h
    have h1 := j1.2
    have h2 := j2.2
    exact Fin.ext (hwin _ _ (by omega) (by omega) h)
  · intro j1 j2 h
    by_contra hne'
    have hne'' : (j1 : ℕ) ≠ j2 := fun h' => hne' (Fin.ext h')
    -- two distinct labels of the cycle with the same ends
    have key : ∀ m n : ℕ, m < n → n < k + 3 → e (i + m) = e (i + n) → False := by
      intro m n hmn hn hmn'
      have h1 := hact (i + m)
      have h2 := hact (i + n)
      rw [hmn', h2] at h1
      have hm1 : a (i + m) ∈ ({a (i + n), a (i + n + 1)} : Finset V) := by rw [h1]; simp
      have hm2 : a (i + m + 1) ∈ ({a (i + n), a (i + n + 1)} : Finset V) := by rw [h1]; simp
      rcases Finset.mem_insert.1 hm1 with h | h
      · exact absurd (hwin m n (by omega) (by omega) h) (by omega)
      · rw [Finset.mem_singleton] at h
        by_cases hlast : n + 1 < k + 3
        · exact absurd (hwin m (n + 1) (by omega) (by omega) (by rw [h, Nat.add_assoc])) (by omega)
        · have hn' : n = k + 2 := by omega
          have h' : a (i + m) = a (i + 0) := by
            rw [h, show i + n + 1 = i + (k + 3) by omega, hclose, Nat.add_zero]
          have hm0 : m = 0 := hwin m 0 (by omega) (by omega) h'
          subst hm0
          rcases Finset.mem_insert.1 hm2 with h'' | h''
          · have := hwin 1 n (by omega) (by omega) (by rw [← h'', Nat.add_zero])
            omega
          · rw [Finset.mem_singleton, show i + n + 1 = i + (k + 3) by omega, hclose] at h''
            rw [Nat.add_zero] at h''
            exact hne i h''
    rcases Nat.lt_or_gt_of_ne hne'' with h' | h'
    · exact key _ _ h' j2.2 h
    · exact key _ _ h' j1.2 h.symm
  · intro j
    beta_reduce
    rw [hact (i + j), fin_val_add_one_eq j]
    by_cases hj : (j : ℕ) = k + 2
    · rw [if_pos hj, show i + (j : ℕ) + 1 = i + (k + 3) by omega, hclose,
        show i + 0 = i from rfl]
    · rw [if_neg hj, Nat.add_assoc]

end FaithfulUnitDistance
