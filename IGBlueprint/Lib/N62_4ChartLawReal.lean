import IGBlueprint.Lib.N62_4ChartLawRoom

/-!
# Q007 §1: normalization and real symmetry of the codes

Advisor answer 007 §1: "The maps `R_X` fix zero, respect conjugation and have positive derivative
at zero."

* `coef_zero`, `hasDerivAt_primCode_zero`: `A_X(0) = X_0` and `R_X'(0) = exp X_0 > 0`.
* `logCode_ofReal_im`, `primCode_ofReal_im`: `A_X` and `R_X` are real on the real axis, so
  `Im A_X` vanishes on the real diameter.
* `conj_mem_ball`: the disk is conjugation invariant.
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory Set Metric Filter Topology
namespace IGBlueprint.Lib.N62_4ChartLaw

theorem coef_zero (X : ℕ → ℝ) : coef X 0 = (X 0 : ℂ) := by
  simp [coef]

/-- **Positive derivative at zero**: `R_X'(0) = exp X_0`. -/
theorem hasDerivAt_primCode_zero {X : ℕ → ℝ} (hX : AbsGood X) :
    HasDerivAt (primCode X) (Real.exp (X 0) : ℂ) 0 := by
  have h := hasDerivAt_primCode hX (mem_ball_self one_pos)
  rwa [logCode_zero, coef_zero, ← Complex.ofReal_exp] at h

theorem logCode_ofReal_im (X : ℕ → ℝ) (x : ℝ) : (logCode X x).im = 0 := by
  have h := logCode_conj X x
  rw [Complex.conj_ofReal] at h
  exact Complex.conj_eq_iff_im.1 h.symm

theorem primCode_ofReal_im (X : ℕ → ℝ) (x : ℝ) : (primCode X x).im = 0 := by
  have h := primCode_conj X x
  rw [Complex.conj_ofReal] at h
  exact Complex.conj_eq_iff_im.1 h.symm

theorem conj_mem_ball {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1) : starRingEnd ℂ z ∈ ball (0 : ℂ) 1 := by
  rw [mem_ball_zero_iff, Complex.norm_conj]
  exact mem_ball_zero_iff.1 hz

end IGBlueprint.Lib.N62_4ChartLaw
