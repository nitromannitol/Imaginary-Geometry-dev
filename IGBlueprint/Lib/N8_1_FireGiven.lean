import IGBlueprint.Lib.N8_1_ConnectMoving
import IGBlueprint.Lib.StrongMarkovJoint
import IGBlueprint.Lib.N2_3Code
import IGBlueprint.Lib.N7_3OnePass
import IGBlueprint.Lib.N1_1Cond
import IGBlueprint.Lib.N62_4RestartRead
import IGBlueprint.Lib.N7_3ActiveStep

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical
namespace IGBlueprint.Lib.N8_1StageAlign
open IGBlueprint IGBlueprint.Lib N7_3Base N7_3Geometry N8_2PassPrem
open IGBlueprint.Lib.N7_3ActiveStep
open InteractingSLE LQGMetric

set_option maxHeartbeats 1000000 in
attribute [local irreducible] sampleStage N42_1WordReads.rewordC N62_4.activeCode in
/-- The fresh field after a finite stage, conditionally on the stage. -/
theorem FireGiven {k : ℝ} {s : Side} {w : Word}
    (hk : ordinary k) (hw : PassWordOK k s w) (hr : w.ready) :
    let A := fun h : HField => sampleStage (k,w,h)
    Given ((w.field k).restrict {h | (A h).life < ⊤}) A
      (fun h => N62_4.activeCode k (A h) h (A h).life.toNNReal)
      (fun a => (N42_1WordReads.rewordC a w a.life.toNNReal).field k) := by
  intro A
  have hAeq : ∀ h, A h = sampleStage (k,w,h) := fun _ => rfl
  clear_value A
  have hAf : A = fun h => sampleStage (k,w,h) := funext hAeq
  have hA : Measurable A := by
    rw [hAf]
    exact sampler_sampleStage.1.comp (measurable_const.prodMk (measurable_const.prodMk measurable_id))
  have ht := ENNReal.measurable_toNNReal.comp (PathMeasurable.measurable_life.comp hA)
  have hG := (N62_4.measurable_activeCode k).comp ((hA.prodMk ht).prodMk measurable_id)
  have hK := (measurable_word_field k hk.1).comp (measurable_reword_stage.comp
    ((measurable_id.prodMk (measurable_const (a := w))).prodMk
      (ENNReal.measurable_toNNReal.comp PathMeasurable.measurable_life)))
  refine ⟨hA.aemeasurable, hG.aemeasurable, hK.aemeasurable,
    ae_of_all _ fun a => isProbabilityMeasure_word_field hk.1 _, fun U V hU hV => ?_⟩
  have hset : MeasurableSet {h | A h ∈ U ∧ N62_4.activeCode k (A h) h (A h).life.toNNReal ∈ V} :=
    (hA hU).inter (hG hV)
  rw [Measure.restrict_apply hset, Measure.restrict_restrict (hA hU)]
  obtain ⟨G₀, -, hsub, hae⟩ := exists_measurable_regular_set hk s
  have hreg : ∀ᵐ h ∂w.field k, Continuous (A h).W ∧ (A h).W 0 = 0 ∧ (A h).toDrive.frozen w := by
    filter_upwards [hae hw] with h hh
    obtain ⟨-, hc, h0, -, -, -, -, -, hfz⟩ := hsub hh hr
    rw [hAeq]
    exact ⟨hc, h0, hfz⟩
  have hL : w.field k ({h | A h ∈ U ∧ N62_4.activeCode k (A h) h (A h).life.toNNReal ∈ V} ∩
        {h | (A h).life < ⊤}) =
      w.field k {h | A h ∈ U ∧ (A h).life < ⊤ ∧ (A h).active k h (A h).life.toNNReal ∈ V} := by
    refine measure_congr ?_
    filter_upwards [hreg] with h hh
    refine propext ?_
    show (A h ∈ U ∧ N62_4.activeCode k (A h) h (A h).life.toNNReal ∈ V) ∧ (A h).life < ⊤ ↔
      A h ∈ U ∧ (A h).life < ⊤ ∧ (A h).active k h (A h).life.toNNReal ∈ V
    rw [N62_4.activeCode_eq hh.1 hh.2.1]
    tauto
  have hD := (active_step_disintegration hk hw hr).1 U V hU hV
  simp only [← hAeq] at hD
  rw [hL, hD]
  refine (lintegral_congr_ae (ae_restrict_of_ae ?_)).symm
  filter_upwards [hreg] with h hh
  rw [N42_1WordReads.rewordC_eq hh.2.2]

end IGBlueprint.Lib.N8_1StageAlign
