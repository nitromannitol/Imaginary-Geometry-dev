import IGBlueprint.Lib.RadialLog
import IGBlueprint.Lib.N24_3HerglotzFamily

set_option autoImplicit false
noncomputable section
open Set Filter Topology Metric Complex
namespace IGBlueprint.Lib.N24_3
open IGBlueprint IGBlueprint.Lib

/-- The normalized inverse map of a radial hull increment has a
holomorphic logarithmic generator with nonnegative real part.
The derivative at the marked centre supplies the normalization. -/
theorem normalized_log_generator {F : ℂ→ℂ} {h : ℝ} (hh : 0< h)
    (hd : DifferentiableOn ℂ F D) (hF0 : F 0=0)
    (hi : InjOn F D) (hm : MapsTo F D D)
    (hder : deriv F 0=Complex.exp (-(h:ℂ))) :
    ∃ Q : ℂ→ℂ, DifferentiableOn ℂ Q D ∧ Q 0=1 ∧
      (∀ z∈D,0≤(Q z).re) ∧
      ∀ z∈D,F z=z*Complex.exp (-(h:ℂ)*Q z) := by
  have h0D : (0:ℂ)∈D := mem_ball_self one_pos
  let q := dslope F 0
  have hqd : DifferentiableOn ℂ q D :=
    (Complex.differentiableOn_dslope (isOpen_ball.mem_nhds h0D)).2 hd
  have hq0 : q 0=Complex.exp (-(h:ℂ)) := by
    dsimp [q]
    rw [dslope_same,hder]
  have hqeq (z : ℂ) (hz : z≠0) : q z=F z/z := by
    dsimp [q]
    rw [dslope_of_ne _ hz,slope_def_field,hF0,sub_zero,sub_zero]
  have hqn (z : ℂ) (hz : z∈D) : q z≠0 := by
    by_cases he : z=0
    · rw [he,hq0]
      exact Complex.exp_ne_zero _
    · rw [hqeq z he]
      exact div_ne_zero (fun hf=>he (hi hz h0D (hf.trans hF0.symm))) he
  obtain ⟨f,hfc,hfe⟩ := Complex.exists_continuousOn_eqOn_exp_comp
    isSimplyConnected_D isOpen_ball hqd.continuousOn (by
      rintro ⟨z,hz,he⟩
      exact hqn z hz he)
  have hfd : DifferentiableOn ℂ f D := fun z hz=>
    (differentiableAt_of_exp_eq isOpen_ball hqd hfc (fun w hw=>hfe hw) hz).differentiableWithinAt
  have hf0 : Complex.exp (f 0)=Complex.exp (-(h:ℂ)) := (hfe h0D).trans hq0
  obtain ⟨n,hn⟩ := Complex.exp_eq_exp_iff_exists_int.1 hf0
  let L := fun z=>f z-n*(2*Real.pi*Complex.I)
  have hLd : DifferentiableOn ℂ L D := hfd.sub_const _
  have hL0 : L 0= -(h:ℂ) := by
    dsimp [L]
    rw [hn]
    ring
  have hLexp (z : ℂ) (hz : z∈D) : Complex.exp (L z)=q z := by
    dsimp [L]
    rw [Complex.exp_sub,Complex.exp_int_mul_two_pi_mul_I,div_one]
    exact hfe hz
  let Q := fun z=>L z/(-(h:ℂ))
  have hhC : (h:ℂ)≠0 := Complex.ofReal_ne_zero.mpr hh.ne'
  refine ⟨Q,hLd.div_const _,?_,?_,?_⟩
  · simp [Q,hL0,hhC]
  · intro z hz
    have hnorm : ‖q z‖≤1 := by
      by_cases he : z=0
      · rw [he,hq0,Complex.norm_exp,Complex.neg_re,Complex.ofReal_re]
        exact Real.exp_le_one_iff.mpr (neg_nonpos.mpr hh.le)
      · have hmap : MapsTo F D (closedBall (F 0) 1) := by
          rw [hF0]
          exact hm.mono_right ball_subset_closedBall
        have hs := Complex.dist_le_dist_of_mapsTo_ball hd hmap hz
        rw [hF0,dist_zero_right,dist_zero_right] at hs
        rw [hqeq z he,norm_div,div_le_one (norm_pos_iff.2 he)]
        exact hs
    rw [←hLexp z hz,Complex.norm_exp,Real.exp_le_one_iff] at hnorm
    change 0≤(L z/(-(h:ℂ))).re
    rw [←Complex.ofReal_neg,Complex.div_ofReal_re]
    exact div_nonneg_of_nonpos hnorm (neg_nonpos.mpr hh.le)
  · intro z hz
    have he : -(h:ℂ)*Q z=L z := by
      dsimp [Q]
      field_simp
    rw [he,hLexp z hz]
    by_cases hz0 : z=0
    · simp [hz0,hF0]
    · rw [hqeq z hz0]
      field_simp

end IGBlueprint.Lib.N24_3
