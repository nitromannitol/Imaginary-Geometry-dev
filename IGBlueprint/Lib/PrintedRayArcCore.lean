import IGBlueprint.Lib.PrintedRayArcGlue
import IGBlueprint.Lib.PrintedRayArcTouch
import IGBlueprint.Lib.PrintedRayArcLost

/-!
# The statement about one ray

The half disc either lies in the exterior of the ray at the time `q` or has been cut off before it.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric Complex
open scoped Real

namespace IGBlueprint.PrintedIV.AfterLanding
open IGBlueprint IGBlueprint.PrintedP5

theorem ray_arc_core (hN : RaySidesNamedStmt) (hC : SameRayConicStmt) (hM : MeanUniformBoundStmt) :
    RayArcCoreStmt := by
  intro k α β hk hα e Tm hg hp hbk s r hsr hrT hinj hne E T' hE hEb hpre
  obtain ⟨n, hn⟩ := ray_arc_exterior_all hN hC hk hα hg hp hsr hrT hinj hne hE hEb hpre
  refine ⟨n, fun z0 f G R hR hfc hfi hfd hfm hGc hexp _ q hsq hqr hfq ρ hρ hGt => ?_⟩
  by_cases hin : ∀ w ∈ halfDisk ρ, f w - z0 ∈ e.exterior q
  · exact hn z0 f G R hR hfc hfi hfd hfm hGc hexp q hsq hqr ρ hρ hGt hin
  · exact ray_arc_lost hM hk hα hg hp hsr hrT hinj hne hEb hpre hE (n := n) hn z0 f G R hR hfc hfi hfd hfm
      hGc hexp q hsq hqr hfq (hbk q (hqr.le.trans hrT)) ρ hρ hGt hin

end IGBlueprint.PrintedIV.AfterLanding
