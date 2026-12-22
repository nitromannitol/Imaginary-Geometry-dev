import IGBlueprint.Lib.N8_1_ConnectMoving
import IGBlueprint.Lib.StrongMarkovJoint
import IGBlueprint.Lib.N2_3Code
import IGBlueprint.Lib.N7_3OnePass
import IGBlueprint.Lib.N1_1Cond
import IGBlueprint.Lib.N62_4RestartRead
import IGBlueprint.Lib.N7_3ActiveStep
import IGBlueprint.Lib.N8_1_PassValueMeas
import IGBlueprint.Lib.N8_1_CursorMoves

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical
namespace IGBlueprint.Lib.N8_1StageAlign
open IGBlueprint IGBlueprint.Lib N7_3Base N7_3Geometry N8_2PassPrem
open InteractingSLE LQGMetric

set_option maxHeartbeats 1000000 in
attribute [local irreducible] sampleStage N42_1WordReads.rewordC N62_4.activeCode in
/-- One walking move of the cursor preserves the value. -/
theorem WalkValue {k : ℝ} {s : Side} {p : CodedCursor} (hk : ordinary k)
    (hw : PassWordOK k s p.2.1) (hd : p.2.2.1 = false) (hr : ¬p.2.1.ready)
    (N : ℕ) {f : CodedCursor → ℝ} (hf : Measurable f)
    {C : ℝ} (hC : 0 ≤ C) (hb : ∀ p, |f p| ≤ C) :
    passValue k s (N+1) f p = passValue k s N f (afterWalk k s p) := by
  have hrun := (PassValueMeas hk s N hf hC hb).1
  have hpeel : passValue k s (N+1) f p =
      ∫ h, runTest k s N f (stepCode k s (p,h)) ∂p.2.1.field k := by
    unfold passValue runTest
    simp only [Function.iterate_succ_apply]
  rw [hpeel]
  by_cases hE : p.2.1.sites s ∩ s.ray = ∅
  · have hstep : ∀ h, stepCode k s (p,h) = (afterWalk k s p, h) := by
      intro h
      unfold stepCode afterWalk
      dsimp only
      rw [if_neg (by simp [hd]), if_neg hr, if_pos hE, if_pos hE]
    have hword : (afterWalk k s p).2.1 = p.2.1 := by
      unfold afterWalk
      rw [if_pos hE]
    simp only [hstep]
    unfold passValue
    rw [hword]
  · have hstep : ∀ h, stepCode k s (p,h) = (afterWalk k s p,
        pullAdd hWin (fun z => z + (N7_3Geometry.connectX s p.2.1 : ℂ)) (fun _ => 0) h) := by
      intro h
      unfold stepCode afterWalk
      dsimp only
      rw [if_neg (by simp [hd]), if_neg hr, if_neg hE, if_neg hE]
    have hword : (afterWalk k s p).2.1 =
        p.2.1.atNewRoot k (N7_3Geometry.connectX s p.2.1) := by
      unfold afterWalk
      rw [if_neg hE]
      exact N42_1UpdateExact.root_eq hw.1 k _
    have hlaw := hasLawOn_translate_word hk.1 p.2.1 (N7_3Geometry.connectX s p.2.1)
    simp only [hstep]
    unfold passValue
    rw [hword, ← hlaw.2, integral_map hlaw.1
      (f := fun y => runTest k s N f (afterWalk k s p, y))
      (hrun.comp (measurable_const.prodMk measurable_id)).aestronglyMeasurable]

end IGBlueprint.Lib.N8_1StageAlign
