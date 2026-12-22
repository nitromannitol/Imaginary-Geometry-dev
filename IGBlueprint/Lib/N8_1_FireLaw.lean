import IGBlueprint.Lib.N8_1_ConnectMoving
import IGBlueprint.Lib.StrongMarkovJoint
import IGBlueprint.Lib.N2_3Code
import IGBlueprint.Lib.N7_3OnePass
import IGBlueprint.Lib.N1_1Cond
import IGBlueprint.Lib.N62_4RestartRead
import IGBlueprint.Lib.N7_3ActiveStep
import IGBlueprint.Lib.N8_2Chain

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical
namespace IGBlueprint.Lib.N8_1StageAlign
open IGBlueprint IGBlueprint.Lib N7_3Base N7_3Geometry N8_2PassPrem
open IGBlueprint.Lib.N7_3ActiveStep
open InteractingSLE LQGMetric

def FireOK (k : ℝ) (s : Side) (w : Word) (a : Stage) : Prop :=
  a.generated ∧ Continuous a.W ∧ a.W 0 = 0 ∧ a.path.Simple ∧
        Disjoint a.path.trace s.opp.physicalRay ∧
        (a.life = ⊤ → a.path.finish = pole) ∧
        (∀ t : ℝ≥0, (t : ℝ≥0∞) = a.life →
          PassWordOK k s (a.reword w t) ∧ sepSiteCount s (a.reword w t) < sepSiteCount s w ∧
          ¬ (a.reword w t).ready ∧
          (∀ i : Fin w.left.length, a.toDrive.left w i t =
            -MartChar.RealFlow.rightImg (fun r => -a.toDrive.realDriver r) (-w.xL i) t) ∧
          (∀ j : Fin w.right.length, a.toDrive.right w j t =
            MartChar.RealFlow.rightImg a.toDrive.realDriver (w.xR j) t)) ∧
        (a.life ≠ ⊤ → ContinuousOn (a.zipChart a.life.toNNReal) (closure half) ∧
          MapsTo (a.zipChart a.life.toNNReal) (closure half) (closure half) ∧
          (∀ z ∈ QuantumZipper.H, a.zipChart a.life.toNNReal (pt z) = pt (a.unzip a.life.toNNReal z)) ∧
          a.zipChart a.life.toNNReal (pt 0) = pt (a.η a.life.toNNReal) ∧
          a.zipChart a.life.toNNReal pole = pole) ∧
        a.toDrive.frozen w

set_option maxHeartbeats 1000000 in
attribute [local irreducible] sampleStage N42_1WordReads.rewordC N62_4.activeCode in
/-- The stage law of a ready word, with its regularity. -/
theorem FireLaw {k : ℝ} {s : Side} {w : Word}
    (hk : ordinary k) (hw : PassWordOK k s w) (hr : w.ready) :
    HasLawOn (w.field k) (fun h => sampleStage (k,w,h)) (stageLaw k w) ∧
      ∀ᵐ a ∂stageLaw k w, FireOK k s w a := by
  have hA : Measurable fun h : HField => sampleStage (k,w,h) :=
    sampler_sampleStage.1.comp (measurable_const.prodMk (measurable_const.prodMk measurable_id))
  have hAh : Measurable fun h : HField => (sampleStage (k,w,h), h) := hA.prodMk measurable_id
  have hmap : (w.field k).map (fun h => sampleStage (k,w,h)) = stageLaw k w := by
    have h := congrArg (Measure.map Prod.fst) (map_sampleStage_field_eq_coupled hk hr)
    rw [Measure.map_map measurable_fst hAh, N8_2Chain.coupled_stage hk.1 hw.1] at h
    exact h
  refine ⟨⟨hA.aemeasurable, hmap⟩, ?_⟩
  haveI := isProbabilityMeasure_word_field hk.1 w
  obtain ⟨G₀, -, hsub, hae⟩ := exists_measurable_regular_set hk s
  have hreg : ∀ᵐ h ∂w.field k, FireOK k s w (sampleStage (k,w,h)) :=
    (hae hw).mono fun h hh => hsub hh hr
  have hdec : ∀ᵐ h ∂w.field k,
      N2_3.decode (N2_3.code (sampleStage (k,w,h))) = sampleStage (k,w,h) := by
    have h := StrongMarkov.ae_decode_stage hk.1 hw.1
    rw [← hmap] at h
    exact ae_of_ae_map hA.aemeasurable h
  haveI := N2_3.standardBorelSpace_stageCode
  have hz : ∀ᵐ h ∂w.field k,
      FireOK k s w (N2_3.decode (N2_3.code (sampleStage (k,w,h)))) := by
    filter_upwards [hreg, hdec] with h h1 h2
    rwa [h2]
  have hz' := N7_3OnePass.ae_map_of_ae (P := w.field k)
    (f := fun h => N2_3.code (sampleStage (k,w,h)))
    (p := fun z => FireOK k s w (N2_3.decode z)) (N2_3.measurable_code.comp hA).aemeasurable hz
  have hmm : (w.field k).map (fun h => N2_3.code (sampleStage (k,w,h))) =
      (stageLaw k w).map N2_3.code := by
    rw [← hmap, Measure.map_map N2_3.measurable_code hA]
    rfl
  rw [hmm] at hz'
  filter_upwards [ae_of_ae_map N2_3.measurable_code.aemeasurable hz',
    StrongMarkov.ae_decode_stage hk.1 hw.1] with a h1 h2
  rwa [h2] at h1

end IGBlueprint.Lib.N8_1StageAlign
