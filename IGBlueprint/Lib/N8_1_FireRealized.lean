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
import IGBlueprint.Lib.N8_1_FireGiven
import IGBlueprint.Lib.N8_1_FireLaw
import IGBlueprint.Lib.N8_1_GivenSections
import IGBlueprint.Lib.N8_1_FireSource
import IGBlueprint.Lib.N8_1_AdvanceFire
import IGBlueprint.Lib.N8_1_BeginRealized
/-! 8.1/61: realization propagates through almost every fired stage. -/
set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical
namespace IGBlueprint.Lib.N8_1StageAlign
open IGBlueprint IGBlueprint.Lib N7_3Base N7_3Geometry N8_2PassPrem
open InteractingSLE LQGMetric N42_1RecordOperations N8_2CodeCont

theorem FireRealized {k : ℝ} {s : Side} {u : Wall} {p : CodedCursor}
    (hk : ordinary k) (hw : PassWordOK k s p.2.1)
    (h : Realized k s u p) (hr : p.2.1.ready) :
    ∀ᵐ a ∂stageLaw k p.2.1, FireOK k s p.2.1 a ∧ 0 < a.life ∧
      Source8 k s u p a ∧ (a.life ≠ ⊤ → Realized k s u (afterFire p a)) := by
  haveI : IsProbabilityMeasure (p.2.1.field k) := isProbabilityMeasure_word_field hk.1 p.2.1
  obtain ⟨hA, hreg⟩ := FireLaw hk hw hr
  have hAm : AEMeasurable (fun f : HField => sampleStage (k,p.2.1,f)) (p.2.1.field k) := hA.1
  have hOKP : ∀ᵐ f ∂p.2.1.field k, FireOK k s p.2.1 (sampleStage (k,p.2.1,f)) :=
    ae_of_ae_map (p := fun a => FireOK k s p.2.1 a) hAm (by rw [hA.2]; exact hreg)
  have hT : MeasurableSet {a : Stage | a.life < ⊤} :=
    measurableSet_lt PathMeasurable.measurable_life measurable_const
  have hnull : NullMeasurableSet {f : HField | (sampleStage (k,p.2.1,f)).life < ⊤}
      (p.2.1.field k) :=
    (PathMeasurable.measurable_life.comp_aemeasurable hAm).nullMeasurable measurableSet_Iio
  have hR : ∀ᵐ f ∂(p.2.1.field k).restrict {f : HField | (sampleStage (k,p.2.1,f)).life < ⊤},
      Reached k s u (afterFire p (sampleStage (k,p.2.1,f)))
        (N62_4.activeCode k (sampleStage (k,p.2.1,f)) f (sampleStage (k,p.2.1,f)).life.toNNReal) := by
    filter_upwards [ae_restrict_of_ae h.2, ae_restrict_of_ae hOKP, ae_restrict_mem₀ hnull]
      with f h1 h2 h3
    exact AdvanceFire hk h1 hr rfl h2 (lt_top_iff_ne_top.1 h3)
  have e : ((p.2.1.field k).restrict {f : HField | (sampleStage (k,p.2.1,f)).life < ⊤}).map
        (fun f => sampleStage (k,p.2.1,f)) =
      (stageLaw k p.2.1).restrict {a : Stage | a.life < ⊤} := by
    rw [← hA.2]
    exact (Measure.restrict_map_of_aemeasurable hAm hT).symm
  haveI := N2_3.standardBorelSpace_stageCode
  have hdec := StrongMarkov.ae_decode_stage hk.1 hw.1
  have hsec := GivenSections (FireGiven hk hw hr) N2_3.measurable_code
    (read := N2_3.decode) (by rw [e]; exact ae_restrict_of_ae hdec)
    (R := fun a y => Reached k s u (afterFire p a) y) hR
  rw [e] at hsec
  have hsec' := (ae_restrict_iff' hT).1 hsec
  filter_upwards [hreg, N6_2Assembly.ae_life_pos hk hr, FireSource hk hw h hr, hsec']
    with a h1 h2 h3 h4
  refine ⟨h1, h2, h3, fun ht => ⟨?_, ?_⟩⟩
  · unfold afterFire
    simp only [if_neg ht]
  · have hword : (afterFire p a).2.1 = N42_1WordReads.rewordC a p.2.1 a.life.toNNReal := by
      unfold afterFire
      simp only [if_neg ht]
    rw [hword]
    exact h4 (lt_top_iff_ne_top.2 ht)

end IGBlueprint.Lib.N8_1StageAlign
