import IGBlueprint.Lib.N25_6OldPhaseTransport
import IGBlueprint.Lib.N25_6ExteriorAnchorSew

set_option autoImplicit false
noncomputable section
open Set Filter Topology Complex
namespace IGBlueprint.Lib.N25_6
open IGBlueprint IGBlueprint.Lib N21_3 N29_1

/-- The normalized disk logarithms give the same real exterior phase
when evaluated at the reciprocal coordinate of a physical point. -/
theorem diskExteriorPhase_jCoord {e : PlaneRay} {s : ℝ}
    (hf : reciprocalDisk (e.trace s) s (e.inv s)) {z : ℂ}
    (hz : z∈e.exterior s) :
    diskExteriorPhase e s (e.jCoord s z)=exteriorPhase e s z := by
  have hj := jCoord_mem hf hz
  unfold diskExteriorPhase exteriorPhase extQ extL
  rw [extDisc_of_ne _ hj.2,extDisc_of_ne _ hj.2,chart_jCoord hf hz]

/-- Transport the actual exterior phase along one protected physical
approach. Individual exterior phase limits are unnecessary. -/
theorem physical_phase_transport {e : PlaneRay} (he : e.generated)
    {s t : ℝ} (hst : s<t) {g : ℝ→ℝ}
    (hgap : ∀ u∈Icc s t,g u+e.U u∈Ioo 0 fullTurn)
    {L : Filter ℂ} [NeBot L] {f : ℂ→ℂ}
    (hE : ∀ u∈Icc s t,∀ᶠ w in L,f w∈e.exterior u)
    (hJ : ∀ u∈Icc s t,Tendsto (fun w=>e.jCoord u (f w)) L (𝓝[D] (cis (g u)))) :
    Tendsto (fun w=>exteriorPhase e t (f w)-exteriorPhase e s (f w))
      L (𝓝 (g t-g s)) := by
  have hs : s∈Icc s t := ⟨le_rfl,hst.le⟩
  have ht : t∈Icc s t := ⟨hst.le,le_rfl⟩
  have hold := physical_old_anchor he hst hgap hE hJ
  have hphase := old_phase_transport he hst hold
  simp only [add_sub_cancel_right] at hphase
  have hp := hphase.comp (hJ t ht)
  refine hp.congr' ?_
  filter_upwards [hE s hs,hE t ht] with w hwS hwT
  have hsew := (exterior_anchor_sew he hst hwT).1
  change diskExteriorPhase e t (e.jCoord t (f w))-
    diskExteriorPhase e s (radialInv (e.inward s).W (t-s).toNNReal (e.jCoord t (f w))) =
      exteriorPhase e t (f w)-exteriorPhase e s (f w)
  rw [←hsew,diskExteriorPhase_jCoord (N24_5Ray.atTip_of_generated he t).1 hwT,
    diskExteriorPhase_jCoord (N24_5Ray.atTip_of_generated he s).1 hwS]

end IGBlueprint.Lib.N25_6
