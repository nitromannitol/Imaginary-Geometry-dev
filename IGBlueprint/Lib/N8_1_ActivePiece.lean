import IGBlueprint.Lib.N8_1_ConnectMoving
import IGBlueprint.Lib.StrongMarkovJoint
import IGBlueprint.Lib.N2_3Code
import IGBlueprint.Lib.N7_3OnePass
import IGBlueprint.Lib.N8_2FoldRead
import IGBlueprint.Lib.N6_2Assembly
import IGBlueprint.Lib.N7_4PassDilLaw
import IGBlueprint.Lib.N7_3GeomActive
import IGBlueprint.Lib.N7_3GeomConnect
import IGBlueprint.Lib.N8_1_LocalChange
import IGBlueprint.Lib.N8_1_MapSimple
import IGBlueprint.Lib.N8_1_DenseHalf
import IGBlueprint.Lib.N8_1_NoRayInterval
import IGBlueprint.Lib.N8_1_FireRealized
import IGBlueprint.Lib.N4_3Start
import IGBlueprint.Lib.N8_1_AllowedChart
/-! 8.1/86: the appended active curve is a piece of weight zero. -/
set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical
namespace IGBlueprint.Lib.N8_1StageAlign
open IGBlueprint IGBlueprint.Lib N7_3Base N7_3Geometry N8_2PassPrem
open InteractingSLE LQGMetric N42_1RecordOperations N8_2CodeCont
theorem ActivePiece {k : ℝ} {s : Side} {u : Wall} {h : HField} {c : Cursor}
    (hc : CursorGeom k s u h c) (hl : c.done = false)
    {a : Stage} (ha : FireOK k s c.w a) :
    Piece8 s u c.past (a.path.map c.chart) 0 := by
  obtain ⟨hgen, hWc, hW0, hsimple, hdisj, -, -, -, -⟩ := ha
  have hcl := path_in_closure_half hgen
  have hstart : a.path.start = pt 0 := by
    rw [N4_3Start.path_start hgen]; simp [realPt]
  have hsub : a.path.trace ⊆ Allowed8 s := fun z hz =>
    ⟨hcl hz, fun hr => Set.disjoint_left.1 hdisj hz hr⟩
  obtain ⟨hBs, hfin, hint, hin⟩ := MapSimple hc hl hsimple hstart hsub
  refine ⟨hBs, hfin, hint, fun t ht => ?_⟩
  obtain ⟨hcont, -, hmaps, -⟩ := AllowedChart hc hl
  have hh : (a.path.map c.chart).openTrace ⊆ closure ((a.path.map c.chart).trace ∩ half) := by
    rintro _ ⟨r, hr, rfl⟩
    obtain ⟨z, hz, e⟩ := hin r hr
    rw [e]
    have hzcl : z ∈ closure half := by
      obtain ⟨r', hr', rfl⟩ := hz
      exact hcl ⟨r', Ioo_subset_Icc_self hr', rfl⟩
    have hd := DenseHalf hgen hWc hW0 hsimple z hz
    have h1 : c.chart z ∈ closure (c.chart '' (a.path.trace ∩ half)) :=
      ContinuousWithinAt.mem_closure_image
        ((hcont z hzcl).mono (fun w hw => hcl hw.1)) hd
    refine closure_mono ?_ h1
    rintro _ ⟨w, hw, rfl⟩
    refine ⟨?_, hmaps hw.2⟩
    rw [N7_3Base.curve_trace_map (isClosed_closure.isCompact) hcont hcl]
    exact ⟨w, hw.1, rfl⟩
  unfold local8
  exact if_neg (NoRayInterval hBs hh t ht)

end IGBlueprint.Lib.N8_1StageAlign
