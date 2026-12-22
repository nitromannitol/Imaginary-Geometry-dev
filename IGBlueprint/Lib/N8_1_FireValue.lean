import IGBlueprint.Lib.N8_1_ConnectMoving
import IGBlueprint.Lib.StrongMarkovJoint
import IGBlueprint.Lib.N2_3Code
import IGBlueprint.Lib.N7_3OnePass
import IGBlueprint.Lib.N1_1Cond
import IGBlueprint.Lib.N62_4RestartRead
import IGBlueprint.Lib.N7_3ActiveStep
import IGBlueprint.Lib.N8_1_PassValueMeas
import IGBlueprint.Lib.N8_1_CursorMoves
import IGBlueprint.Lib.N8_1_FireGiven
import IGBlueprint.Lib.N8_1_GivenIntegral
import IGBlueprint.Lib.N8_1_FireLaw

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical
namespace IGBlueprint.Lib.N8_1StageAlign
open IGBlueprint IGBlueprint.Lib N7_3Base N7_3Geometry N8_2PassPrem
open InteractingSLE LQGMetric

set_option maxHeartbeats 1000000 in
attribute [local irreducible] sampleStage N42_1WordReads.rewordC N62_4.activeCode in
/-- One stage firing, as an average over the stage law. -/
theorem FireValue {k : ℝ} {s : Side} {p : CodedCursor} (hk : ordinary k)
    (hw : PassWordOK k s p.2.1) (hd : p.2.2.1 = false) (hr : p.2.1.ready)
    (N : ℕ) {f : CodedCursor → ℝ} (hf : Measurable f)
    {C : ℝ} (hC : 0 ≤ C) (hb : ∀ p, |f p| ≤ C) :
    passValue k s (N+1) f p =
      ∫ a, passValue k s N f (afterFire p a) ∂stageLaw k p.2.1 := by
  haveI : IsProbabilityMeasure (p.2.1.field k) := isProbabilityMeasure_word_field hk.1 p.2.1
  have hA : Measurable fun h : HField => sampleStage (k,p.2.1,h) :=
    sampler_sampleStage.1.comp (measurable_const.prodMk (measurable_const.prodMk measurable_id))
  have hlaw := (FireLaw hk hw hr).1
  obtain ⟨hrun, hval, hbd, hdone, -⟩ := PassValueMeas hk s N hf hC hb
  have haf := (CursorMoves k s p).1
  rw [← hlaw.2, integral_map hlaw.1 (f := fun a => passValue k s N f (afterFire p a))
    (hval.comp haf).aestronglyMeasurable]
  have hpeel : passValue k s (N+1) f p =
      ∫ h, runTest k s N f (stepCode k s (p,h)) ∂p.2.1.field k := by
    unfold passValue runTest
    simp only [Function.iterate_succ_apply]
  rw [hpeel]
  have hS : MeasurableSet {h : HField | (sampleStage (k,p.2.1,h)).life < ⊤} :=
    measurableSet_lt (PathMeasurable.measurable_life.comp hA) measurable_const
  have hgint : Integrable (fun h => runTest k s N f (stepCode k s (p,h))) (p.2.1.field k) :=
    Integrable.of_bound (hrun.comp ((measurable_stepCode k s).comp
      (measurable_const.prodMk measurable_id))).aestronglyMeasurable C
      (ae_of_all _ fun h => by rw [Real.norm_eq_abs]; exact hb _)
  have hVint : Integrable (fun h => passValue k s N f (afterFire p (sampleStage (k,p.2.1,h))))
      (p.2.1.field k) :=
    Integrable.of_bound (hval.comp (haf.comp hA)).aestronglyMeasurable C
      (ae_of_all _ fun h => by rw [Real.norm_eq_abs]; exact hbd _)
  rw [← integral_add_compl hS hgint, ← integral_add_compl hS hVint]
  congr 1
  · have hstep : ∀ h ∈ {h : HField | (sampleStage (k,p.2.1,h)).life < ⊤},
        stepCode k s (p,h) = (afterFire p (sampleStage (k,p.2.1,h)),
          N62_4.activeCode k (sampleStage (k,p.2.1,h)) h
            (sampleStage (k,p.2.1,h)).life.toNNReal) := by
      intro h hh
      have hne : (sampleStage (k,p.2.1,h)).life ≠ ⊤ := ne_of_lt hh
      unfold stepCode afterFire
      dsimp only
      rw [if_neg (by simp [hd]), if_pos hr, if_neg hne, if_neg hne]
    have hu : Measurable fun q : Stage × HField => runTest k s N f (afterFire p q.1, q.2) :=
      hrun.comp ((haf.comp measurable_fst).prodMk measurable_snd)
    haveI : Nonempty HField := ⟨0⟩
    have hgiven := FireGiven hk hw hr
    have hI := GivenIntegral hgiven hu (C := C) (fun q => hb _)
    rw [setIntegral_congr_fun hS (fun h hh => by rw [hstep h hh])]
    refine hI.trans (setIntegral_congr_fun hS (fun h hh => ?_))
    have hne : (sampleStage (k,p.2.1,h)).life ≠ ⊤ := ne_of_lt hh
    have hword : (afterFire p (sampleStage (k,p.2.1,h))).2.1 =
        N42_1WordReads.rewordC (sampleStage (k,p.2.1,h)) p.2.1
          (sampleStage (k,p.2.1,h)).life.toNNReal := by
      unfold afterFire
      dsimp only
      rw [if_neg hne]
    dsimp only
    unfold passValue
    rw [hword]
  · refine setIntegral_congr_fun hS.compl (fun h hh => ?_)
    have htop : (sampleStage (k,p.2.1,h)).life = ⊤ := by
      by_contra hc
      exact hh (lt_top_iff_ne_top.mpr hc)
    have hstep : stepCode k s (p,h) = (afterFire p (sampleStage (k,p.2.1,h)), h) := by
      unfold stepCode afterFire
      dsimp only
      rw [if_neg (by simp [hd]), if_pos hr, if_pos htop, if_pos htop]
    have hdn : (afterFire p (sampleStage (k,p.2.1,h))).2.2.1 = true := by
      unfold afterFire
      dsimp only
      rw [if_pos htop]
    have hfix : stepCode k s (afterFire p (sampleStage (k,p.2.1,h)), h) =
        (afterFire p (sampleStage (k,p.2.1,h)), h) := by
      generalize afterFire p (sampleStage (k,p.2.1,h)) = c at hdn ⊢
      unfold stepCode
      dsimp only
      rw [if_pos hdn]
    rw [hstep, hdone _ hdn]
    unfold runTest
    rw [Function.iterate_fixed hfix]

end IGBlueprint.Lib.N8_1StageAlign
