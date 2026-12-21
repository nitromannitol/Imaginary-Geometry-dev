import IGBlueprint.Lib.N21_1ParamWordKill

set_option autoImplicit false
set_option maxHeartbeats 1000000
noncomputable section

open Set Filter Topology MeasureTheory
open scoped NNReal ENNReal Real

namespace IGBlueprint.Lib.N21_1Pair

open InteractingSLE.Sec2.Assembly (dyad)

/-- The frozen tail and unused-coordinate conditions are jointly Borel in
fixed-length word parameters and continuous path codes. -/
theorem measurable_paramFrozen {N : ℕ} :
    Measurable (fun p : ParamWord N × RadialCode => codeFrozen (paramWord N p.1) p.2) := by
  let u : ParamWord N := (0,fun _ => (0,0,0))
  have he : (fun p : ParamWord N × RadialCode => codeFrozen (paramWord N p.1) p.2) =
      fun p => codeFrozen (paramWord N u) p.2 := by
    funext p
    simp only [codeFrozen,paramWord_length]
  rw [he]
  exact (measurable_codeFrozen (paramWord N u)).comp measurable_snd

/-- The existence of an exact threshold contact before the lifetime is
jointly Borel, even when signed weights cancel on a coalescing group. -/
theorem measurable_paramEarlyKilled {N : ℕ} :
    Measurable (fun p : ParamWord N × RadialCode => ∃ t : ℝ≥0,(t:ℝ≥0∞)<p.2.2.2 ∧
      ((decodeRadial p.2).atCut (paramWord N p.1) t).killed) := by
  simp only [CircleWord.killed,and_or_left,exists_or]
  exact (measurable_paramEarlyAtGap 0).or (measurable_paramEarlyAtGap (2*π))

/-- The full exact solution relation on continuous experiments is jointly
Borel in the finite signed word, including all lifetime conditions. -/
theorem measurable_paramCodeSolves {N : ℕ} (q μ : ℝ) :
    Measurable (fun p : ParamWord N × RadialExperimentCode => codeSolves q μ (paramWord N p.1) p.2) := by
  let g : ParamWord N × RadialExperimentCode → ParamWord N × RadialCode := fun p => (p.1,p.2.2)
  have hg : Measurable g := measurable_fst.prodMk measurable_snd.snd
  have hl : Measurable (fun p : ParamWord N × RadialExperimentCode => p.2.2.2.2) := measurable_snd.snd.snd.snd
  have hL := ENNReal.measurable_toNNReal.comp hl
  have hn : Measurable (fun p : ParamWord N × RadialExperimentCode => p.2.2.2.2 ≠ ⊤) :=
    measurableSet_setOfPred.1 ((measurableSet_eq_fun hl measurable_const).compl)
  unfold codeSolves
  exact (measurable_paramFrozen.comp hg).and
    ((Measurable.forall fun j => Measurable.forall fun k =>
      (measurableSet_setOfPred.1 (measurableSet_lt measurable_const hl)).imp
        (measurable_paramCodeAt q μ (measurable_const (a := dyad j k)))).and
      ((hn.imp (measurable_paramCodeAt q μ hL)).and
        ((measurable_paramEarlyKilled.comp hg).not.and
          (hn.imp ((measurable_paramKilled_at (hT := ENNReal.measurable_toNNReal.comp
            (measurable_snd.snd.snd : Measurable (fun p : ParamWord N × RadialCode => p.2.2.2)))).comp hg)))))

end IGBlueprint.Lib.N21_1Pair
