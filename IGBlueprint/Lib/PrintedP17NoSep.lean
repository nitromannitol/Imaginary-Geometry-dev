import IGBlueprint.Lib.PrintedP17BdrySepLines
import IGBlueprint.Lib.PrintedP17End
import IGBlueprint.Lib.PrintedP4SharedProof

/-!
IG IV (arXiv 1302.4738), Theorem 1.7: premise 5 of the end statement follows from premise 4, for any two
starts inside any background, the plane included, and any two angles.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology

namespace IGBlueprint.PrintedIV.Domain

open IGBlueprint.Lib.N28_2Fin IGBlueprint.Lib.N28_4Fin

/-- The rule at every common point of two lines from inside (premise 4) gives that they do not leave a
shared stretch (premise 5). -/
theorem interiorNoSeparate_of (every : InteriorEveryPoint) : InteriorNoSeparate := by
  intro b k Ω _ P z θ h γ hS
  have hS' := hS
  obtain ⟨hk, hfit, hP, -, hs⟩ := hS'
  haveI := hP
  have fa := IGBlueprint.PrintedIV.NoSep.ae_ray_far hk hfit (hs 0)
  have fb := IGBlueprint.PrintedIV.NoSep.ae_ray_far hk hfit (hs 1)
  filter_upwards [every b k Ω P z θ h γ hS, fa, fb] with x he ha hb
  intro A B u₀ u₁ v₀ v₁ hu hv h0 h1 h2 h3 heq U hU hlt
  have arcA : ∀ s ∈ A.I, A.localArc s := he.1 0
  have arcB : ∀ t ∈ B.I, B.localArc t := he.1 1
  have stay : NoLeaving (points b.U) A B :=
    noLeavingOfRule k (points b.U) A B b.U.isOpen ha.1 hb.1 arcA arcB
      (fun s hs' t ht hpos _ => he.2 0 1 (by decide) s t ⟨arcA s hs', arcB t ht, hpos⟩)
  exact IGBlueprint.PrintedIV.NoSep.lines_follow b.U.isOpen ha.1 hb.1
    (fun q hq => locArc_of (arcA q hq)) (fun q hq => locArc_of (arcB q hq)) hb.2.2 stay
    hu hv h0 h1 h2 h3 heq hU hlt (fun q hq => ha.2.1 q (ha.1.out h1 hU hq))

end IGBlueprint.PrintedIV.Domain
