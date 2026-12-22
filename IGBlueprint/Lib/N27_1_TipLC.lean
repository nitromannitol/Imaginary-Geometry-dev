import IGBlueprint.Lib.N27_1TipCut
import IGBlueprint.Lib.N27_1Route
import IGBlueprint.Lib.N27_1Data
import IGBlueprint.Lib.N25_1Replay
import IGBlueprint.Lib.N22_1CutContinuity
import IGBlueprint.Lib.N27_1_CircleStop
import IGBlueprint.Lib.N27_1_ClosedImageLC

/-! Node 27.1, card 63: the stopped trace is locally connected. -/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N27_1

open IGBlueprint IGBlueprint.Lib
open TipCut

theorem TipLC {O : Window} {a : PlaneRay} (hs : a.stoppedAt O) (ha : a.admissibleTo (a.exitTime O)) :
    SphereRiemann.LocConn (tipSet a) := by
  have hc : Continuous a.η := (N22_1.continuous_stopped_plane hs ha).1.2
  obtain ⟨g, hg, hgi⟩ := N25_1.exists_trace_param hc ha.1.1 (a.exitTime tipBall)
  have hh : ContinuousOn (fun u => g u + Complex.I) (Icc (0:ℝ) 1) := hg.add continuousOn_const
  have himg : (fun u => g u + Complex.I) '' Icc (0:ℝ) 1 = tipSet a := by
    rw [tipSet, ← hgi, image_image]
  let f : Icc (0:ℝ) 1 → tipSet a := fun u => ⟨g u + Complex.I, by
    rw [← himg]
    exact mem_image_of_mem (fun u => g u + Complex.I) u.2⟩
  have hf : Continuous f := (continuousOn_iff_continuous_restrict.1 hh).subtype_mk _
  have hs' : Function.Surjective f := by
    rintro ⟨z, hz⟩
    rw [← himg] at hz
    obtain ⟨u, hu, e⟩ := hz
    exact ⟨⟨u, hu⟩, Subtype.ext e⟩
  haveI : LocallyPathConnectedSpace (Icc (0:ℝ) 1) :=
    (convex_Icc (0:ℝ) 1).locallyPathConnectedSpace
  haveI : LocallyConnectedSpace (tipSet a) := ClosedImageLC hf hs'
  exact SphereRiemann.locConn_of_locallyConnectedSpace (tipSet a)

end IGBlueprint.Lib.N27_1
