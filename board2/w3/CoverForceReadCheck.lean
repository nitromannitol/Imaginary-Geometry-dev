import IGBlueprint.Lib.N23_1CoverDomain
import IGBlueprint.Lib.N23_1CoverNear

set_option autoImplicit false
noncomputable section
open Set Topology Metric
open scoped NNReal Real

namespace IGBlueprint.Lib.N23_1
open IGBlueprint IGBlueprint.Lib

/-- In a short window, the known physical impression of a circle force
has a unique lifted representative close to the current force angle.
Thus reading that angle gives the exact real impression with no deck
shift. -/
theorem radialCoverInv_real_read {W : Angle} (hW : Continuous W) {t : ℝ≥0}
    (hg : diskGenerated W t) {ε : ℝ} (hε : ε ≤ 1/4)
    (hnear : ∀ z ∈ D, ‖radialInv W t z-z‖ ≤ ε) {v a : ℝ}
    (hread : radialInv W t (cis v) = cis a) (hsep : |v-a| < π) :
    radialCoverInv W t v = (a : ℂ) := by
  let F := radialCoverInv W t
  have he := (radialCoverInv_spec hW hg).2.2.2.2.2.1 (v : ℂ) (by simp)
  rw [show Complex.exp (Complex.I*(v : ℂ)) = cis v by unfold cis; rw [mul_comm],hread] at he
  have ha : Complex.exp (Complex.I*(a : ℂ)) = cis a := by unfold cis; rw [mul_comm]
  obtain ⟨k,hk⟩ := deck_eq_of_cover_exp_eq (he.trans ha.symm)
  have hre : (F v).re = a+2*π*(k : ℝ) := by
    have h := congrArg Complex.re hk
    simp only [Complex.add_re,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,
      Complex.intCast_re,Complex.intCast_im,zero_mul,mul_zero,sub_zero] at h
    norm_num at h
    exact h
  have hnorm := radialCoverInv_norm_sub_le hW hg hε hnear (z := (v : ℂ)) (by simp)
  have hdist := (Complex.abs_re_le_norm (F v-(v : ℂ))).trans hnorm
  rw [Complex.sub_re,Complex.ofReal_re,hre] at hdist
  have htotal : |2*π*(k : ℝ)| < 2*π := by
    calc
      |2*π*(k : ℝ)| = |(a+2*π*(k : ℝ)-v)+(v-a)| := by congr 1; ring
      _ ≤ |a+2*π*(k : ℝ)-v|+|v-a| := abs_add_le ..
      _ < 2*π := by linarith [Real.pi_gt_three]
  rw [abs_mul,abs_of_pos (by positivity : 0 < 2*π),mul_lt_iff_lt_one_right (by positivity : 0 < 2*π)] at htotal
  have hki : |k| < 1 := by exact_mod_cast htotal
  have hk0 := Int.abs_lt_one_iff.1 hki
  simpa [hk0] using hk

end IGBlueprint.Lib.N23_1

#print axioms IGBlueprint.Lib.N23_1.radialCoverInv_real_read
