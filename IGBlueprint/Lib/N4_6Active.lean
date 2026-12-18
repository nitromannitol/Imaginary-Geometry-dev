import IGBlueprint.Lib.N4_6Ver
import IGBlueprint.Lib.N4_6Unzip
import InteractingSLE.Spec.Sec7.LocalExtGChart

/-! Identification of the stopped-history field in the coupling with the exact
active field of the frozen stage, at times strictly before the lifetime. -/

set_option autoImplicit false
noncomputable section

open Set Filter Topology MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal

namespace IGBlueprint.Lib.N4_6Active

open IGBlueprint InteractingSLE IGBlueprint.Lib.N2_3KK IGBlueprint.Lib.N4_6
open Sec7 LocalExt Sec5.Markov

variable {Ω : Type} {w : Word} {W : ℝ≥0 → Ω → ℝ}
  {VL : Fin w.left.length → ℝ≥0 → Ω → ℝ} {VR : Fin w.right.length → ℝ≥0 → Ω → ℝ}
  {ζ : Ω → ℝ≥0∞} {B : ℝ≥0 → Ω → ℝ}

/-- The chart read from the stopped history is the chart of the frozen stage at the
same capacity time. -/
theorem histChart_eq_stage {k : ℝ} {T : Ω → ℝ≥0} {ω : Ω}
    (hp : IsIntegratedSLEPath k w.xL w.xR w.ρL w.ρR (fun t => W t ω)
      (fun i t => VL i t ω) (fun j t => VR j t ω) (fun t => B t ω) (ζ ω))
    (hg : StageLaw.Good k w (fun t => B t ω) (ζ ω) (fun t => W t ω)
      (fun i t => VL i t ω) (fun j t => VR j t ω))
    (hT : (T ω : ℝ≥0∞) < ζ ω) :
    histChart (stoppedHistory (completedState W VL VR ζ) (fun ω => (T ω : WithTop ℝ≥0)) ω) =
      N37_3.lchart (stageOfC w W VL VR ζ ω).toDrive.realDriver (T ω) := by
  rw [← restartChart_eq_histChart hp.2.2.2.1 hp.1 hT]
  obtain ⟨t',htt',ht'ζ⟩ := ENNReal.lt_iff_exists_nnreal_btwn.1 hT
  have ht' : (T ω : ℝ) < t' := by exact_mod_cast htt'
  have hWc : ContinuousOn (fun t : ℝ => W t.toNNReal ω) (Icc 0 (t' : ℝ)) := by
    refine hp.2.2.2.1.comp continuous_real_toNNReal.continuousOn fun s hs => ?_
    exact (ENNReal.coe_le_coe.2 (Real.toNNReal_le_iff_le_coe.2 hs.2)).trans_lt ht'ζ
  have hFc : Continuous (stageOfC w W VL VR ζ ω).toDrive.realDriver :=
    hg.1.1.comp continuous_real_toNNReal
  unfold restartChart N37_3.lchart
  refine id_loewner_congr hWc hFc.continuousOn (T ω).coe_nonneg ht' fun s hs => ?_
  exact (hg.2.2 s.toNNReal ((ENNReal.coe_le_coe.2 (Real.toNNReal_le_iff_le_coe.2 hs.2)).trans_lt hT)).1.symm

/-- The history field agrees with the frozen active field for every input field. -/
theorem restartField_eq_active {k : ℝ} {T : Ω → ℝ≥0} {ω : Ω} (h : HField)
    (hp : IsIntegratedSLEPath k w.xL w.xR w.ρL w.ρR (fun t => W t ω)
      (fun i t => VL i t ω) (fun j t => VR j t ω) (fun t => B t ω) (ζ ω))
    (hg : StageLaw.Good k w (fun t => B t ω) (ζ ω) (fun t => W t ω)
      (fun i t => VL i t ω) (fun j t => VR j t ω))
    (hT : (T ω : ℝ≥0∞) < ζ ω) :
    restartField k (h,stoppedHistory (completedState W VL VR ζ) (fun ω => (T ω : WithTop ℝ≥0)) ω) =
      (stageOfC w W VL VR ζ ω).active k h (T ω) := by
  have hFc : Continuous (stageOfC w W VL VR ζ ω).toDrive.realDriver :=
    hg.1.1.comp continuous_real_toNNReal
  have hF0 : (stageOfC w W VL VR ζ ω).toDrive.realDriver 0 = 0 := by
    show (stageOfC w W VL VR ζ ω).W (0 : ℝ).toNNReal = 0
    rw [Real.toNNReal_zero]
    exact hg.2.1.1
  rw [N37_3.active_eq _ hFc hF0]
  unfold restartField
  -- Proof irrelevance handles the conformal witness after rewriting the chart.
  congr 1
  exact histChart_eq_stage hp hg hT

end IGBlueprint.Lib.N4_6Active
