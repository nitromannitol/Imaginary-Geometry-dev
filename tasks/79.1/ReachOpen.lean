import IGBlueprint.Lib.N79_1HitHitRoot
import IGBlueprint.Lib.N79_1SndReach

/-! `ReachAll` (L5) from c5's `reach_all`. -/

set_option autoImplicit false
noncomputable section

namespace IGBlueprint.Root79Line2

open IGBlueprint AnnularCut IGBlueprint.Root79Transport MeasureTheory Set

theorem reachAll_of_reach (p : PairParameters) (sep : IGBlueprint.Root79Reach.SepLevels p)
    (grow : GrowSome p) (nest : Nested p) (drive : DrivenLines p)
    (rest : IGBlueprint.Root79Reach.RestLineAE p) : ReachAll BorelReader p := by
  intro I good s hs
  obtain ⟨S, hS, hsub, reach⟩ := IGBlueprint.Root79Reach.reach_all p sep grow nest drive rest I good s hs
  refine ⟨S, hS, hsub, fun X Rd _ hAg hX => ?_⟩
  filter_upwards [reach X (fun J hJ => (hAg J hJ).1) hX] with h hh
  intro _ J Φc hc
  exact hh (Reached p X I h S) (fun x J Φc c e => Reached.easy c e)
    (fun x J Φc x₁ J₁ Φ₁ Ψ m l c c₁ r₁ b e => Reached.step m l c r₁ b e) J Φc hc

end IGBlueprint.Root79Line2

#print axioms IGBlueprint.Root79Line2.reachAll_of_reach
