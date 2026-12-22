import IGBlueprint.Lib.N24_3PhysicalClock
import IGBlueprint.Lib.N24_3Chart
import IGBlueprint.Lib.N5_2InverseLift

set_option autoImplicit false
noncomputable section
open Set Filter Topology
namespace IGBlueprint.Lib.N24_3
open IGBlueprint IGBlueprint.Lib N21_3

def reverseInteriorChart (c : InteriorChart) : InteriorChart :=
  ⟨c.V,c.U,c.g,c.f,fun z=> -c.a (c.f z)⟩

/-- The inverse chart uses the negative inherited real lift. This is
an exact inverse of the coordinate change at the physical seed. -/
theorem reverse_chart_good {c : InteriorChart} (hc : c.good) (h0 : (0:ℂ)∈points c.U) :
    (reverseInteriorChart c).good := by
  obtain ⟨hf,hg⟩ := chart_bijections hc
  obtain ⟨hU,hV,hf0,_,_,hi,ha⟩ := hc
  have hg0 : c.g 0=0 := by
    have h := hi.1 h0
    rwa [hf0] at h
  have hL := N5_2.inverse_lift c.V.isOpen c.U.isOpen hg.1 ha hi.2 hi.1 hf.2.mapsTo
  exact ⟨hV,hU,hg0,hg.1,hg.2,⟨hi.2,hi.1⟩,hL.2⟩

theorem reverse_image_mean {c : InteriorChart} (hc : c.good) (k : ℝ) (m : ℂ→ℝ) :
    EqOn ((reverseInteriorChart c).imageMean k (c.imageMean k m)) m (points c.U) := by
  intro z hz
  change m (c.g (c.f z))-chi k*c.a (c.f z)-chi k*(-c.a (c.f z))=m z
  rw [hc.2.2.2.2.2.1.1 hz]
  ring

/-- The actual relative arguments in the forward and backward
coordinate changes cancel at every pair of corresponding interior
disk points, before taking any boundary limit. -/
theorem reverse_relative_argument {c : InteriorChart} {e e' : PlaneRay} {s t : ℝ}
    {w v : ℂ} (hz : chart (e.inv s) w∈points c.U)
    (hc : c.good) (hcoord : chart (e'.inv t) v=c.f (chart (e.inv s) w)) :
    (2*(extQ e s w-extQ e' t v).im-(extL e s w-extL e' t v).im+
      (reverseInteriorChart c).a (chart (e.inv s) w))=
      -(2*(extQ e' t v-extQ e s w).im-(extL e' t v-extL e s w).im+
        c.a (chart (e'.inv t) v)) := by
  simp only [reverseInteriorChart,Complex.sub_im,hcoord]
  ring

/-- If both physical relative arguments extend through the reflected
circle collar, the reverse absolute lift cancels the forward lift
pointwise, including all integer turns. -/
theorem exact_reverse_circle_lift {F : ℂ→ℂ} {A B : ℂ→ℝ}
    {q : ℂ} (hq : q∈closure D) (hF : ContinuousWithinAt F D q)
    (hA : ContinuousWithinAt A D q) (hB : ContinuousWithinAt B D (F q))
    (hFD : MapsTo F D D) (hneg : ∀ w∈D,B (F w)= -A w) :
    B (F q)= -A q := by
  letI := mem_closure_iff_nhdsWithin_neBot.1 hq
  have hF' := hF.tendsto_nhdsWithin hFD
  have h := (hB.tendsto.comp hF').congr' (eventually_nhdsWithin_of_forall fun w hw=>hneg w hw)
  exact tendsto_nhds_unique h hA.tendsto.neg

end IGBlueprint.Lib.N24_3
