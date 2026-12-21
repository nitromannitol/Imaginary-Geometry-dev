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
  have hF : Measurable (fun p : ParamWord N × RadialExperimentCode => codeFrozen (paramWord N p.1) p.2.2) :=
    measurable_paramFrozen.comp hg
  have hD : Measurable (fun p : ParamWord N × RadialExperimentCode => ∀ j k,
      (dyad j k:ℝ≥0∞)<p.2.2.2.2 → codeAt q μ (paramWord N p.1) p.2 (dyad j k)) := by
    apply Measurable.forall; intro j
    apply Measurable.forall; intro k
    exact (measurableSet_setOfPred.1 (measurableSet_lt measurable_const hl)).imp
      (measurable_paramCodeAt q μ (measurable_const (a := dyad j k)))
  have hEnd : Measurable (fun p : ParamWord N × RadialExperimentCode =>
      p.2.2.2.2 ≠ ⊤ → codeAt q μ (paramWord N p.1) p.2 p.2.2.2.2.toNNReal) :=
    hn.imp (measurable_paramCodeAt q μ hL)
  have hEarly : Measurable (fun p : ParamWord N × RadialExperimentCode =>
      ¬ ∃ t : ℝ≥0,(t:ℝ≥0∞)<p.2.2.2.2 ∧ ((decodeRadial p.2.2).atCut (paramWord N p.1) t).killed) :=
    (measurable_paramEarlyKilled.comp hg).not
  have hKill : Measurable (fun p : ParamWord N × RadialCode =>
      ((decodeRadial p.2).atCut (paramWord N p.1) p.2.2.2.toNNReal).killed) :=
    measurable_paramKilled_at (ENNReal.measurable_toNNReal.comp measurable_snd.snd.snd)
  have hKillE : Measurable (fun p : ParamWord N × RadialExperimentCode =>
      ((decodeRadial p.2.2).atCut (paramWord N p.1) p.2.2.2.2.toNNReal).killed) := by
    change Measurable ((fun p : ParamWord N × RadialCode =>
      ((decodeRadial p.2).atCut (paramWord N p.1) p.2.2.2.toNNReal).killed) ∘ g)
    exact hKill.comp hg
  have hKill' : Measurable (fun p : ParamWord N × RadialExperimentCode =>
      p.2.2.2.2 ≠ ⊤ → ((decodeRadial p.2.2).atCut (paramWord N p.1) p.2.2.2.2.toNNReal).killed) := by
    exact hn.imp hKillE
  unfold codeSolves
  apply Measurable.and
  · exact hF
  apply Measurable.and
  · exact hD
  apply Measurable.and
  · exact hEnd
  exact hEarly.and hKill' 

end IGBlueprint.Lib.N21_1Pair
#print axioms IGBlueprint.Lib.N21_1Pair.measurable_paramFrozen
#print axioms IGBlueprint.Lib.N21_1Pair.measurable_paramEarlyKilled
#print axioms IGBlueprint.Lib.N21_1Pair.measurable_paramCodeSolves
