module

public import FaithfulUnitDistance.General.Main
public import FaithfulUnitDistance.Exceptional.Petersen
public import FaithfulUnitDistance.Exceptional.Heawood
public import FaithfulUnitDistance.Basic.Plane

@[expose] public section

/-!
# Connected cubic graphs of girth at least five

The assembly of Theorem 8.1 and Propositions 9.1 and 9.2: a connected cubic graph of girth at
least five is the Petersen graph, the Heawood graph, or a graph to which the general case applies;
in the last case the principle (Lemma 2.3) turns the regular point with all non-adjacent pairs
separated into a faithful regular placement.
-/

namespace FaithfulUnitDistance

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]

/-- Every connected cubic graph of girth at least five has a faithful unit-distance placement that
is regular. -/
theorem cubic_faithful_regular (hG : IsCubicGirthFive G) :
    ∃ p : V → ℂ, p ∈ unitSet G ∧ IsFaithfulC G p ∧ IsRegular G p := by
  classical
  by_cases hP : IsPetersen G
  · obtain ⟨e⟩ := hP
    obtain ⟨p, -, hf, hr⟩ := petersen_faithful_regular
    have hf' := hf.comp_iso e
    exact ⟨p ∘ e, fun u v h => ((hf'.2 u v).2 h), hf', hr.comp_iso e⟩
  by_cases hH : IsHeawood G
  · obtain ⟨e⟩ := hH
    obtain ⟨p, -, hf, hr⟩ := heawood_faithful_regular
    have hf' := hf.comp_iso e
    exact ⟨p ∘ e, fun u v h => ((hf'.2 u v).2 h), hf', hr.comp_iso e⟩
  obtain ⟨p₀, hp, hreg, hsep⟩ := general_case hG hP hH
  obtain ⟨p, -, hpM, hf, hr⟩ := principle hp hreg hsep Set.univ Filter.univ_mem
  exact ⟨p, hpM, hf, hr⟩

end FaithfulUnitDistance
