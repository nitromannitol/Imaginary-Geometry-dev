import IGBlueprint.Lib.N23_1RadialCover
import IGBlueprint.Lib.N29_1Slope
import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds

set_option autoImplicit false
noncomputable section
open Set Filter Topology Metric
open scoped NNReal Real

namespace IGBlueprint.Lib.N23_1
open IGBlueprint IGBlueprint.Lib

/-- The normalized logarithm of a radial inverse that is uniformly
near identity stays on the principal branch throughout the disk.
The bound includes all boundary accesses. -/
theorem radialCoverLog_norm_le {W : Angle} {t : ℝ≥0} (hW : Continuous W)
    (hg : diskGenerated W t) {ε : ℝ} (hε : ε ≤ 1/4)
    (hnear : ∀ z ∈ D, ‖radialInv W t z-z‖ ≤ ε) :
    ∀ z ∈ closure D, ‖radialCoverLog W t z‖ ≤ 3*ε := by
  let F := radialInv W t
  let R : ℂ → ℂ := fun z => if z = 0 then deriv F 0 else F z/z
  obtain ⟨hRc,hRn,hRd,hR0⟩ := radial_ratio_closed hW hg
  change R 0 = Complex.exp (-(t : ℝ)) at hR0
  have hF0 := radialInv_zero (RadSew.contW hW t)
  have hRds (z : ℂ) : R z = dslope F 0 z := by
    by_cases h : z = 0
    · simp [R,h,dslope_same]
    · rw [dslope_of_ne _ h,slope_def_field,show F 0=0 from hF0,sub_zero,sub_zero]
      exact if_neg h
  have hRn' (z : ℂ) (hz : z ∈ D) : ‖R z-1‖ ≤ 2*ε := by
    rw [hRds]
    exact N29_1.dslope_near hW hnear z hz
  have hRslit (z : ℂ) (hz : z ∈ D) : R z ∈ Complex.slitPlane := by
    rw [show R z = 1+(R z-1) by ring]
    exact Complex.mem_slitPlane_of_norm_lt_one (by linarith [hRn' z hz])
  obtain ⟨hLc,hL0,hLe⟩ := radialCoverLog_spec hW hg
  have hlogc : ContinuousOn (Complex.log ∘ R) D := fun z hz =>
    (hRc z (subset_closure hz)).mono subset_closure |>.clog (hRslit z hz)
  have hEq : ∀ z ∈ D, radialCoverLog W t z = Complex.log (R z) := by
    apply eq_of_exp_eq_on_D (hLc.mono subset_closure) hlogc
    · intro z hz
      rw [hLe z (subset_closure hz),Function.comp_apply,Complex.exp_log (hRn z (subset_closure hz))]
    · change radialCoverLog W t 0 = Complex.log (R 0)
      rw [hL0,hR0,Complex.log_exp]
      · simp [Real.pi_pos]
      · simp [Real.pi_pos.le]
  have hbound (z : ℂ) (hz : z ∈ D) : ‖radialCoverLog W t z‖ ≤ 3*ε := by
    rw [hEq z hz,show R z = 1+(R z-1) by ring]
    have h := Complex.norm_log_one_add_half_le_self (show ‖R z-1‖ ≤ 1/2 by linarith [hRn' z hz])
    exact h.trans (by linarith [hRn' z hz])
  intro z hz
  haveI : (𝓝[D] z).NeBot := mem_closure_iff_nhdsWithin_neBot.1 hz
  have ht := ((hLc z hz).tendsto.mono_left (nhdsWithin_mono _ subset_closure)).norm
  apply le_of_tendsto ht
  filter_upwards [self_mem_nhdsWithin] with u hu
  exact hbound u hu

/-- The normalized cover chart moves every point of the closed
half-plane by a uniformly small amount when the disk map is close
to the identity. -/
theorem radialCoverInv_norm_sub_le {W : Angle} {t : ℝ≥0} (hW : Continuous W)
    (hg : diskGenerated W t) {ε : ℝ} (hε : ε ≤ 1/4)
    (hnear : ∀ z ∈ D, ‖radialInv W t z-z‖ ≤ ε) {z : ℂ} (hz : 0 ≤ z.im) :
    ‖radialCoverInv W t z-z‖ ≤ 3*ε := by
  have he : Complex.exp (Complex.I*z) ∈ closure D := by
    rw [D,closure_ball _ one_ne_zero,mem_closedBall_zero_iff,Complex.norm_exp,Complex.mul_re,
      Complex.I_re,Complex.I_im,zero_mul,one_mul,zero_sub,Real.exp_le_one_iff]
    linarith
  unfold radialCoverInv
  rw [show z-Complex.I*radialCoverLog W t (Complex.exp (Complex.I*z))-z =
    -(Complex.I*radialCoverLog W t (Complex.exp (Complex.I*z))) by ring,
    norm_neg,norm_mul,Complex.norm_I,one_mul]
  exact radialCoverLog_norm_le hW hg hε hnear _ he

end IGBlueprint.Lib.N23_1
