import IGBlueprint.Lib.N24_4Exit
import IGBlueprint.Lib.N24_5DCore
import InteractingSLE.Spec.Supplement.FlowDilateCov

/-! The zero-boundary covariance transforms for all plane tests,
including those whose support meets the stopped path. -/
set_option autoImplicit false
noncomputable section
open Set MeasureTheory
namespace IGBlueprint.Lib.N24_4
open N24_5 InteractingSLE.FlowDilate

theorem push_aff {d : ℝ} (hd : (Real.exp d : ℂ) ≠ 0) (φ : PlaneTest) :
    (push hd φ : ℂ → ℝ) =
      fun z => (Real.exp (-d))^2 * φ (aff (Real.exp (-d)) 0 z) := by
  funext z
  rw [push_apply,aff,Complex.real_smul,Complex.ofReal_zero,add_zero,
    Real.exp_neg,Complex.ofReal_inv,Complex.norm_real,Real.norm_of_nonneg (Real.exp_pos d).le,
    div_eq_mul_inv z,mul_comm z,inv_pow,div_eq_mul_inv,mul_comm]

theorem green_view (e : PlaneRay) (s d : ℝ) (hd : (Real.exp d : ℂ) ≠ 0) (φ : PlaneTest) :
    greenCov (e.outside (s+d)) (push hd φ) (push hd φ) =
      greenCov ((e.viewedAt d).outside s) φ φ := by
  have he : aff (Real.exp (-d)) 0 '' e.outside (s+d) = (e.viewedAt d).outside s := by
    ext z
    rw [outside_view]
    have hscale (x : ℂ) : aff (Real.exp (-d)) 0 x = (Real.exp d : ℂ)⁻¹ * x := by
      simp only [aff, Complex.real_smul, Complex.ofReal_zero, add_zero, Real.exp_neg, Complex.ofReal_inv]
    constructor
    · rintro ⟨x,hx,rfl⟩
      rwa [hscale,mul_inv_cancel_left₀ hd]
    · exact fun hz => ⟨_,hz,by rw [hscale,inv_mul_cancel_left₀ hd]⟩
  rw [push_aff hd φ]
  exact (zeroGFFTestCov_comp_aff (m := 0) (Real.exp_pos (-d)) _ φ φ).trans
    (congrArg (fun U => greenCov U φ φ) he)

end IGBlueprint.Lib.N24_4
