module

public import Mathlib.Combinatorics.SimpleGraph.Acyclic
public import Mathlib.Data.Real.Basic
public import Mathlib.Tactic.Linarith

@[expose] public section

/-!
# Potentials on forests

In an acyclic graph, an antisymmetric function on the darts has a potential on the component of
any root: summing along the unique path from the root. This is used to integrate the equations
(3.4) along the path components of `G - A` (Lemma 3.5).
-/

namespace FaithfulUnitDistance

open SimpleGraph

variable {V : Type*} {H : SimpleGraph V}

/-- The sum of an edge function along a walk. -/
noncomputable def walkSum (f : V → V → ℝ) {u v : V} (p : H.Walk u v) : ℝ :=
  (p.darts.map (fun d => f d.fst d.snd)).sum

theorem walkSum_concat (f : V → V → ℝ) {u v w : V} (p : H.Walk u v) (h : H.Adj v w) :
    walkSum f (p.concat h) = walkSum f p + f v w := by
  simp [walkSum, Walk.darts_concat]

theorem walkSum_append (f : V → V → ℝ) {u v w : V} (p : H.Walk u v) (q : H.Walk v w) :
    walkSum f (p.append q) = walkSum f p + walkSum f q := by
  simp [walkSum, Walk.darts_append]

theorem walkSum_adj (f : V → V → ℝ) {u v : V} (h : H.Adj u v) :
    walkSum f (Walk.cons h Walk.nil) = f u v := by
  simp [walkSum]

/-- **Potentials on forests.** -/
theorem IsAcyclic.exists_potential (hH : H.IsAcyclic) (f : V → V → ℝ)
    (hf : ∀ a b, H.Adj a b → f b a = -f a b) (r : V) :
    ∃ P : V → ℝ, P r = 0 ∧ ∀ a b, H.Reachable r a → H.Adj a b → P b = P a + f a b := by
  classical
  let P : V → ℝ := fun v =>
    if h : H.Reachable r v then walkSum f (h.some.toPath : H.Walk r v) else 0
  have key : ∀ v (p : H.Walk r v), p.IsPath → walkSum f p = P v := by
    intro v p hp
    have h : H.Reachable r v := ⟨p⟩
    simp only [P, dif_pos h]
    have := hH.path_unique ⟨p, hp⟩ h.some.toPath
    rw [← this]
  refine ⟨P, ?_, ?_⟩
  · rw [← key r Walk.nil Walk.IsPath.nil]; simp [walkSum]
  · intro a b hra hab
    obtain ⟨p, hp⟩ : ∃ p : H.Walk r a, p.IsPath := ⟨hra.some.toPath, hra.some.toPath.2⟩
    by_cases hb : b ∈ p.support
    · have hsplit := p.take_spec hb
      have h1 : (p.takeUntil b hb).IsPath := hp.takeUntil hb
      have h2 : (p.dropUntil b hb).IsPath := hp.dropUntil hb
      have h3 : (Walk.cons hab.symm Walk.nil : H.Walk b a).IsPath := Walk.IsPath.of_adj hab.symm
      have heq := hH.path_unique ⟨p.dropUntil b hb, h2⟩ ⟨_, h3⟩
      have heq' : p.dropUntil b hb = Walk.cons hab.symm Walk.nil := congrArg Subtype.val heq
      have hPa := key a p hp
      rw [← hsplit, walkSum_append, key b _ h1, heq', walkSum_adj, hf a b hab] at hPa
      linarith
    · have hc : (p.concat hab).IsPath := hp.concat hb hab
      rw [← key b _ hc, walkSum_concat, key a p hp]

end FaithfulUnitDistance
