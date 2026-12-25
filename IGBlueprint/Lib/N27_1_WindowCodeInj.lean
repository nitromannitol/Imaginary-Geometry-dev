import IGBlueprint.Lib.N21_2FieldSequence
import IGBlueprint.Lib.N2_3Restrict
import IGBlueprint.Lib.N27_1Decoder
import IGBlueprint.Lib.N27_1_ViewBasisExists
import IGBlueprint.Lib.N27_1_WindowCodeMeas

/-! 27.1: the window code determines the field. -/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N27_1
open IGBlueprint IGBlueprint.Lib LQGMetric

theorem WindowCodeInj {U : ℕ → Window} (hU : viewBasis U) {V : Window} (hV : V ≤ hWin) :
    Function.Injective (windowCode U V) := by
  intro T S h
  refine DFunLike.ext _ _ fun φ => ?_
  obtain ⟨n, hs, hv⟩ := hU.2 V hV (tsupport φ) φ.hasCompactSupport φ.tsupport_subset
  let ψ : Test (U n) := ⟨φ, φ.contDiff, φ.hasCompactSupport, hs⟩
  have h1 := congrFun h n
  simp only [windowCode, if_pos hv] at h1
  have h2 := DFunLike.congr_fun h1 ψ
  rw [N2_3R.restrictField_apply hv, N2_3R.restrictField_apply hv] at h2
  have e : asTest V ψ = φ := TestFunction.ext fun z => N21_2.asTest_apply_of_le hv ψ z
  rwa [e] at h2

end IGBlueprint.Lib.N27_1
