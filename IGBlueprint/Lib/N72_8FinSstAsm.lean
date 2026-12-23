import IGBlueprint.Lib.N72_8FinSstOn
import IGBlueprint.Lib.N72_7FinAbtNul

/-!
# Node 72.8, `StartStage`: the assembly

`startStage_of_parts : WalkFam → RimStep → StartStage`. Both parts are proved: `N72_8FinSstWlk`, `N72_8FinSstRim`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N72_8Fin.Sst

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N72_3Fin (Fit T)

/-- **A held stage runs through the start of the lap**, from the two parts. -/
theorem startStage_of_parts (hW : WalkFam) (hR : RimStep) : StartStage := by
  intro p hp hc
  obtain ⟨W, q, P, hq, hcum, hP, h1⟩ := hW p hp hc
  refine ⟨fun _ => W, P, ⟨hP.fin, hP.law, hP.held⟩, fun Γ hΓ S hS => ?_⟩
  filter_upwards [h1 Γ hΓ S hS, hR p hp hc S hS, N72_7Fin.Abt.abtNul p hp hc, N72_3Fin.pairStep p hp _ (N72_3Fin.ae_good N72_3Fin.used72 hp)]
    with x a1 a2 a3 a4 b1 b2 d hd t ht hte
  obtain ⟨v₀, hv₀, c1⟩ := a2 b1 b2 d hd
  obtain ⟨v, y, ρ, f, a, e1, e2, hN, ⟨s, hs, e3, e4⟩, n, g, hg, hT⟩ := a1 b1 b2 d hd t ht hte v₀ hv₀
  obtain ⟨δ, hδ, ν, r1, r2, r3, r4, r5⟩ := c1 v y ρ f e1 e2 hN s hs e3 e4
  exact ⟨n, g, hg, stage_at (a4 b1) hp b2 hd hc e2 (a3 b1 b2 d hd.rcd hd.glu hd.root) ht hte hN hs e3 e4 ⟨hδ, r1, r2, r3, r4, r5⟩ hT hq hcum⟩

end IGBlueprint.Lib.N72_8Fin.Sst
