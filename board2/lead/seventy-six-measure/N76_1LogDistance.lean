import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.Complex.Basic

/-! Pointwise logarithmic estimate used for the paired energy difference.
It needs only actual nearby coupled locations and a nonzero self-distance. -/

set_option autoImplicit false
noncomputable section

namespace IGBlueprint.Lib.N76_1LogDistance

theorem log_one_add_le_sqrt {x : ℝ} (hx : 0≤x) : Real.log (1+x)≤2*Real.sqrt x := by
  have hs : 0≤Real.sqrt x := Real.sqrt_nonneg _
  have h : 1+x≤(1+Real.sqrt x)^2 := by nlinarith [Real.sq_sqrt hx]
  have hh := Real.log_le_log (by linarith : 0<1+x) h
  rw [Real.log_pow] at hh
  have hl := Real.log_le_sub_one_of_pos (by linarith : 0<1+Real.sqrt x)
  norm_num at hh
  linarith

/-- The cross logarithm is bounded by a square-root inverse-distance
singularity under the actual coupling with displacement at most `D`. -/
theorem log_ratio_le {x y y' : ℂ} {D : ℝ} (hD : 0≤D)
    (hyy : ‖y-y'‖≤D) (hxy : x≠y) (hxy' : x≠y') :
    Real.log (‖x-y'‖/‖x-y‖)≤2*(Real.sqrt D/Real.sqrt ‖x-y‖) := by
  have hn : 0<‖x-y‖ := norm_pos_iff.2 (sub_ne_zero.2 hxy)
  have hn' : 0<‖x-y'‖ := norm_pos_iff.2 (sub_ne_zero.2 hxy')
  have htri : ‖x-y'‖≤‖x-y‖+D := by
    calc
      _ = ‖(x-y)+(y-y')‖ := by congr 1; ring
      _ ≤ ‖x-y‖+‖y-y'‖ := norm_add_le _ _
      _ ≤ _ := add_le_add_right hyy _
  have hq : ‖x-y'‖/‖x-y‖≤1+D/‖x-y‖ := by
    rw [←div_self hn.ne',←add_div]
    exact div_le_div_of_nonneg_right htri hn.le
  exact (Real.log_le_log (div_pos hn' hn) hq).trans (by
    rw [←Real.sqrt_div hD]
    exact log_one_add_le_sqrt (div_nonneg hD hn.le))

end IGBlueprint.Lib.N76_1LogDistance

#print axioms IGBlueprint.Lib.N76_1LogDistance.log_one_add_le_sqrt
#print axioms IGBlueprint.Lib.N76_1LogDistance.log_ratio_le
