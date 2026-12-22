import IGBlueprint.Lib.N25_6OldAnchorTrack
import IGBlueprint.Lib.N21_2PhysicalSew
import IGBlueprint.Lib.N24_5J
import IGBlueprint.Lib.N29_1CutExteriorStep

set_option autoImplicit false
noncomputable section
open Set Filter Topology
open scoped NNReal
namespace IGBlueprint.Lib.N25_6
open IGBlueprint IGBlueprint.Lib N21_3

/-- Exact physical-point recurrence of the reciprocal chart, in both
radial directions, on the common surviving exterior. -/
theorem exterior_anchor_sew {e : PlaneRay} (he : e.generated)
    {u v : ℝ} (huv : u<v) {z : ℂ} (hz : z∈e.exterior v) :
    let T:=(v-u).toNNReal
    let W:=(e.inward u).W
    e.jCoord u z=radialInv W T (e.jCoord v z) ∧
      e.jCoord v z=radialMap W T (e.jCoord u z) := by
  intro T W
  have hT : (T:ℝ)=v-u:=Real.coe_toNNReal _ (sub_nonneg.2 huv.le)
  have hv : u+(T:ℝ)=v:=by rw [hT];ring
  have hf := (N24_5Ray.atTip_of_generated he u).1
  have hf' := (N24_5Ray.atTip_of_generated he v).1
  have hstep := N24_5.step_of_generated he u T
  have hW:=N29_1.inward_continuous he u T
  let w:=e.jCoord v z
  have hw:=jCoord_mem hf' hz
  have hwr : radialInv W T w∈(puncDisc : Set ℂ) := by
    refine ⟨?_,radialInv_ne_zero hW hw.1 hw.2⟩
    exact (recipChart_radialMap hstep ((RadGen.bijOn_radialInv hW).mapsTo hw.1)).1
  have hchart : chart (e.inv u) (radialInv W T w)=z := by
    have hc:=hstep.2.2 w (subset_closure hw.1)
    change e.inv (u+T) (pt w)=e.inv u (pt (radialInv W T w)) at hc
    rw [hv,chart_spec hf hwr,chart_spec hf' hw,chart_jCoord hf' hz] at hc
    exact pt_injective hc.symm
  have hI : e.jCoord u z=radialInv W T w := by
    rw [←hchart,jCoord_chart hf hwr]
  refine ⟨hI,?_⟩
  rw [hI,(radialInv_spec hW hw.1).2]

/-- Physical fixed old-anchor tracks need only their common exterior
approach values. The exact recurrence is supplied by generatedness. -/
theorem physical_old_anchor {e : PlaneRay} (he : e.generated)
    {s t : ℝ} (hst : s<t) {g : ℝ→ℝ}
    (hgap : ∀ u∈Icc s t,g u+e.U u∈Ioo 0 fullTurn)
    {L : Filter ℂ} [NeBot L] {f : ℂ→ℂ}
    (hE : ∀ u∈Icc s t,∀ᶠ w in L,f w∈e.exterior u)
    (hJ : ∀ u∈Icc s t,Tendsto (fun w=>e.jCoord u (f w)) L (𝓝[D] (cis (g u)))) :
    e.oldPoint s t (g s+e.U s) (g t+e.U t) := by
  apply old_point_of_anchor_track he hst hgap hJ
  · intro u hu v hv huv
    filter_upwards [hE v hv] with w hw
    exact (exterior_anchor_sew he huv hw).2
  · intro u hu v hv huv
    filter_upwards [hE v hv] with w hw
    exact (exterior_anchor_sew he huv hw).1

end IGBlueprint.Lib.N25_6
