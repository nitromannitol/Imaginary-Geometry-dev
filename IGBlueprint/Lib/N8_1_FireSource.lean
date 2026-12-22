import IGBlueprint.Lib.N8_1_ConnectMoving
import IGBlueprint.Lib.StrongMarkovJoint
import IGBlueprint.Lib.N2_3Code
import IGBlueprint.Lib.N7_3OnePass
import IGBlueprint.Lib.N8_2FoldRead
import IGBlueprint.Lib.N6_2Assembly
import IGBlueprint.Lib.N7_4PassDilLaw
import IGBlueprint.Lib.N1_1Cond
import IGBlueprint.Lib.N7_3GeomActive
import IGBlueprint.Lib.N7_3GeomConnect
import IGBlueprint.Lib.N8_1_FireLaw
import IGBlueprint.Lib.N8_1_BeginRealized
/-! 8.1/59: almost every fired stage comes from an actual pass. -/
set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical
namespace IGBlueprint.Lib.N8_1StageAlign
open IGBlueprint IGBlueprint.Lib N7_3Base N7_3Geometry N8_2PassPrem
open InteractingSLE LQGMetric N42_1RecordOperations N8_2CodeCont

def Source8 (k : ℝ) (s : Side) (u : Wall) (p : CodedCursor) (a : Stage) : Prop :=
  ∃ h, Reached k s u p h ∧ sampleStage (k,p.2.1,h) = a

theorem FireSource {k : ℝ} {s : Side} {u : Wall} {p : CodedCursor}
    (hk : ordinary k) (hw : PassWordOK k s p.2.1)
    (h : Realized k s u p) (hr : p.2.1.ready) :
    ∀ᵐ a ∂stageLaw k p.2.1, Source8 k s u p a := by
  haveI : IsProbabilityMeasure (p.2.1.field k) := isProbabilityMeasure_word_field hk.1 p.2.1
  obtain ⟨hA, -⟩ := FireLaw hk hw hr
  have hAm : AEMeasurable (fun f : HField => sampleStage (k,p.2.1,f)) (p.2.1.field k) := hA.1
  have hdec := StrongMarkov.ae_decode_stage hk.1 hw.1
  have hdecA : ∀ᵐ f ∂p.2.1.field k,
      N2_3.decode (N2_3.code (sampleStage (k,p.2.1,f))) = sampleStage (k,p.2.1,f) :=
    ae_of_ae_map (p := fun a => N2_3.decode (N2_3.code a) = a) hAm (by rw [hA.2]; exact hdec)
  have hsrc : ∀ᵐ f ∂p.2.1.field k,
      Source8 k s u p (N2_3.decode (N2_3.code (sampleStage (k,p.2.1,f)))) := by
    filter_upwards [h.2, hdecA] with f h1 h2
    exact ⟨f, h1, h2.symm⟩
  haveI := N2_3.standardBorelSpace_stageCode
  have hcm : AEMeasurable (fun f : HField => N2_3.code (sampleStage (k,p.2.1,f))) (p.2.1.field k) :=
    N2_3.measurable_code.comp_aemeasurable hAm
  have h1 : ∀ᵐ c ∂(p.2.1.field k).map (fun f => N2_3.code (sampleStage (k,p.2.1,f))),
      Source8 k s u p (N2_3.decode c) :=
    N7_3OnePass.ae_map_of_ae hcm (p := fun c => Source8 k s u p (N2_3.decode c)) hsrc
  have e : (p.2.1.field k).map (fun f => N2_3.code (sampleStage (k,p.2.1,f))) =
      (stageLaw k p.2.1).map N2_3.code := by
    rw [← hA.2]
    exact (AEMeasurable.map_map_of_aemeasurable N2_3.measurable_code.aemeasurable hAm).symm
  rw [e] at h1
  have h2 : ∀ᵐ a ∂stageLaw k p.2.1, Source8 k s u p (N2_3.decode (N2_3.code a)) :=
    ae_of_ae_map (p := fun c => Source8 k s u p (N2_3.decode c))
      N2_3.measurable_code.aemeasurable h1
  filter_upwards [h2, hdec] with a h3 h4
  rwa [h4] at h3

end IGBlueprint.Lib.N8_1StageAlign
