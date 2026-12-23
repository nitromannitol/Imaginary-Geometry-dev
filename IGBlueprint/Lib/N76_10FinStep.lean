import IGBlueprint.Lib.N76_10FinChart

/-! # Node 76.10: one step of the boundary log

`step_in`: at a point of the disk the boundary logs at the times `s` and `s + c` differ by at most `c + 3 ε` if the inverse map of the flow from `s`
moves the points of the disk by at most `ε`. `step_bd`: the same at a point `ζ` of the circle; the earlier log is taken at a point `y` close to `ζ`
which the earlier chart sends to the value of the later chart at `ζ`. No continuity of the restarted flow at the circle is used. `escape`: the
flow leaves a point of the disk, and this point is a limit of points which stay. -/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric
open scoped NNReal Real

namespace IGBlueprint.Lib.N76_10Fin

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N74_1Ray IGBlueprint.Lib.N29_1
open QuantumZipper.CA
open IGBlueprint.Lib.RadSew (shiftW continuous_shiftW)

variable {W : Angle}

theorem mem_cl {z : ℂ} : z ∈ closure D ↔ ‖z‖ ≤ 1 := by rw [closure_D_eq, mem_closedBall_zero_iff]

theorem norm_cis_one (a : ℝ) : ‖cis a‖ = 1 := by unfold cis; exact Complex.norm_exp_ofReal_mul_I a

/-- **A point of the disk is lost in positive time**, and it is a limit of points which are not lost. -/
theorem escape {V : Angle} (hV : Continuous V) {c : ℝ≥0} (hc : 0 < c) :
    ∃ a ∈ D, a ∉ radialDomain V c ∧ a ∈ closure (radialDomain V c) := by
  have hW := RadSew.contW hV c
  have hsub : radialDomain V c ⊆ D := by
    rw [← (RadGen.bijOn_radialInv hW).image_eq]
    rintro _ ⟨z, hz, rfl⟩
    exact RadSew.radialInv_mem_D hV hz
  have hne : ¬ D ⊆ radialDomain V c := fun h => by
    have he : radialDomain V c = D := hsub.antisymm h
    have hd := radialInv_differentiableOn hW
    have hi := RadGen.injOn_radialInv hW
    have himg : radialInv V c '' D = D := (RadGen.bijOn_radialInv hW).image_eq.trans he
    have h1 := differentiableOn_univalentOPH_symm RadGen.isOpen_D hd hi
    rw [himg] at h1
    have h2 : DifferentiableOn ℂ (radialMap V c) D := h1.congr fun y hy => by
      obtain ⟨z, hz, rfl⟩ : y ∈ radialInv V c '' D := by rw [himg]; exact hy
      rw [(RadGen.invOn_radial hW).1 hz]
      exact (univalentOPH_symm_apply_apply RadGen.isOpen_D hd hi hz).symm
    have h3 : MapsTo (radialMap V c) (ball (0 : ℂ) 1) (closedBall (radialMap V c 0) 1) := fun z hz => by
      rw [RadGen.radialMap_zero hW]
      exact ball_subset_closedBall (radialMap_mem (he.symm ▸ hz : z ∈ radialDomain V c))
    have h4 := Complex.norm_deriv_le_one_of_mapsTo_ball h2 h3 one_pos
    rw [RadGen.deriv_radialMap_zero hW, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le] at h4
    have h5 : 1 < Real.exp c := Real.one_lt_exp_iff.2 (by exact_mod_cast hc)
    linarith
  by_contra hcon
  push Not at hcon
  refine hne ?_
  have hO := RadGen.isOpen_radialDomain hW
  refine RadGen.isPreconnected_D.subset_of_closure_inter_subset hO ⟨0, zero_D, RadGen.zero_mem_radialDomain hW⟩ ?_
  rintro z ⟨hz, hzD⟩
  by_contra h
  exact hcon z hzD h hz

/-- The near identity estimate for the flow from `s`. -/
theorem near (hW : Continuous W) {s c : ℝ≥0} {κ : ℝ} (hκ : 0 < κ) (hκ4 : κ ≤ 1 / 4) (hc : (c : ℝ) ≤ κ ^ 2)
    (hosc : ∀ r ≤ c, |W (s + r) - W s| ≤ κ) : ∀ z ∈ D, ‖radialInv (shiftW W s) c z - z‖ ≤ 20 * κ := by
  refine radialInv_near_of_osc (continuous_shiftW hW s) hκ hκ4 hc fun r hr => ?_
  show |W (s + r.toNNReal) - W (s + 0)| ≤ κ
  rw [add_zero]
  exact hosc _ (Real.toNNReal_le_iff_le_coe.2 hr.2)

theorem flow_ne (hW : Continuous W) {s c : ℝ≥0} {z : ℂ} (hz : z ∈ D) (h0 : z ≠ 0) : radialInv (shiftW W s) c z ≠ 0 :=
  radialInv_ne_zero (RadSew.contW (continuous_shiftW hW s) c) hz h0

/-- **One step of the log in the disk.** -/
theorem step_in (hF : Flow W) {s c : ℝ≥0} {ε : ℝ} (hε4 : ε ≤ 1 / 4) (hε : ∀ z ∈ D, ‖radialInv (shiftW W s) c z - z‖ ≤ ε) {z : ℂ}
    (hz : z ∈ D) (hz0 : z ≠ 0) : ‖lg W (s + c) z - lg W s (radialInv (shiftW W s) c z)‖ ≤ c + 3 * ε := by
  have hW' := continuous_shiftW hF.cont s
  have hcW := RadSew.contW hW' c
  set g := radialInv (shiftW W s) c with hg
  have hgd : DifferentiableOn ℂ g D := radialInv_differentiableOn hcW
  have g0 : g 0 = 0 := radialInv_zero hcW
  have hgD : ∀ z ∈ D, g z ∈ D := fun z hz => RadSew.radialInv_mem_D hW' hz
  have hg0 : ∀ z ∈ D, z ≠ 0 → g z ≠ 0 := fun z hz h => radialInv_ne_zero hcW hz h
  have hgder : HasDerivAt g (Complex.exp (-(((c : ℝ) : ℂ)))) 0 := radialInv_hasDerivAt_zero hcW
  set H := dslope g 0
  have hHn : ∀ z ∈ D, ‖H z - 1‖ ≤ 2 * ε := dslope_near hW' hε
  have hHs : ∀ z ∈ D, H z ∈ Complex.slitPlane := fun z hz => by
    rw [show H z = 1 + (H z - 1) by ring]
    exact Complex.mem_slitPlane_of_norm_lt_one (by linarith [hHn z hz])
  have hHc : ContinuousOn H D := ((Complex.differentiableOn_dslope D_mem_nhds_zero).2 hgd).continuousOn
  have hH0 : H 0 = Complex.exp (-(((c : ℝ) : ℂ))) := by
    show dslope g 0 0 = _
    rw [dslope_same, hgder.deriv]
  have hHz : ∀ z, z ≠ 0 → H z = g z / z := fun z hz => by
    show dslope g 0 z = _
    rw [dslope_of_ne _ hz, slope_def_field, g0, sub_zero, sub_zero]
  set lam := fun z => -(((c : ℝ) : ℂ)) - Complex.log (H z)
  have hlamc : ContinuousOn lam D := continuousOn_const.sub fun z hz => ContinuousWithinAt.clog (hHc z hz) (hHs z hz)
  obtain ⟨hF0d, hF00, hF0e⟩ := logAt_diskB (chart hF.cont (hF.gen s)) (zero_mem_hull W s)
  obtain ⟨hF1d, hF10, hF1e⟩ := logAt_diskB (chart hF.cont (hF.gen (s + c))) (zero_mem_hull W (s + c))
  have hval : ∀ (t : ℝ≥0) (z : ℂ), localCoord (out W t) z = (radialInv W t z)⁻¹ := fun t z => value_invert (pt (radialInv W t z))
  have hid : ∀ z ∈ D, logAt D (diskB (s + c : ℝ≥0) (out W (s + c))) 0 0 z = logAt D (diskB s (out W s)) 0 0 (g z) + lam z := by
    apply eq_of_exp_eq_on_D hF1d.continuousOn
    · exact (hF0d.continuousOn.comp (hgd.continuousOn) (fun z hz => hgD z hz)).add hlamc
    · intro z hz
      rw [hF1e z hz, Complex.exp_add, hF0e (g z) (hgD z hz)]
      show _ = diskB s (out W s) (g z) * Complex.exp (-(((c : ℝ) : ℂ)) - Complex.log (H z))
      rw [Complex.exp_sub, Complex.exp_log (Complex.slitPlane_ne_zero (hHs z hz))]
      by_cases hz0 : z = 0
      · subst hz0
        rw [g0, hH0, div_self (Complex.exp_ne_zero _)]
        simp [diskB]
      · have hgz := hg0 z hz hz0
        have h1 := inv_ne_zero' hF.cont (hF.gen s) (subset_closure (hgD z hz)) hgz
        rw [diskB_of_ne hz0, diskB_of_ne hgz, hHz z hz0, hval, hval, RadSew.radialInv_add hF.cont hz, ← hg]
        have he : (Real.exp (-((s + c : ℝ≥0) : ℝ)) : ℂ) = (Real.exp (-s) : ℂ) * Complex.exp (-(((c : ℝ) : ℂ))) := by
          rw [NNReal.coe_add, neg_add, Real.exp_add, Complex.ofReal_mul, Complex.ofReal_exp (-(c : ℝ))]
          push_cast
          rfl
        rw [he]
        field_simp
    · rw [hF10, g0, hF00, zero_add]
      show (0 : ℂ) = -(((c : ℝ) : ℂ)) - Complex.log (H 0)
      rw [hH0, Complex.log_exp]
      · ring
      · simp [Real.pi_pos]
      · simp [Real.pi_pos.le]
  rw [lg_eq hF.cont (hF.gen _) hz hz0, lg_eq hF.cont (hF.gen s) (hgD z hz) (hg0 z hz hz0), hid z hz, add_sub_cancel_left]
  have hlog : ‖Complex.log (H z)‖ ≤ 3 / 2 * (2 * ε) := by
    have h5 : ‖H z - 1‖ ≤ 1 / 2 := by linarith [hHn z hz]
    have := Complex.norm_log_one_add_half_le_self h5
    rw [add_sub_cancel] at this
    linarith [hHn z hz]
  calc ‖-(((c : ℝ) : ℂ)) - Complex.log (H z)‖ ≤ ‖-(((c : ℝ) : ℂ))‖ + ‖Complex.log (H z)‖ := norm_sub_le _ _
    _ ≤ c + 3 * ε := by
      rw [norm_neg, Complex.norm_real, Real.norm_of_nonneg c.coe_nonneg]
      linarith

/-- **One step of the log at a point of the circle.** -/
theorem step_bd (hF : Flow W) {s c : ℝ≥0} {ε : ℝ} (hε4 : ε ≤ 1 / 4) (hε : ∀ z ∈ D, ‖radialInv (shiftW W s) c z - z‖ ≤ ε) {ζ : ℂ}
    (hζ : ‖ζ‖ = 1) : ∃ y ∈ closure D, ‖y - ζ‖ ≤ ε ∧ radialInv W s y = radialInv W (s + c) ζ ∧ ‖lg W (s + c) ζ - lg W s y‖ ≤ c + 3 * ε := by
  have hcl : ζ ∈ closure D := mem_cl.2 hζ.le
  have hζ0 : ζ ≠ 0 := norm_pos_iff.1 (by rw [hζ]; exact one_pos)
  obtain ⟨z, hz, hzl⟩ := mem_closure_iff_seq_limit.1 hcl
  set g := radialInv (shiftW W s) c
  have hgD : ∀ z ∈ D, g z ∈ D := fun z hz => RadSew.radialInv_mem_D (continuous_shiftW hF.cont s) hz
  obtain ⟨y, hy, φ, hφ, hl⟩ := (isCompact_closedBall (0 : ℂ) 1).tendsto_subseq fun n => ball_subset_closedBall (hgD (z n) (hz n))
  have hyc : y ∈ closure D := by rw [closure_D_eq]; exact hy
  have hzφ := hzl.comp hφ.tendsto_atTop
  have hy1 : ‖y - ζ‖ ≤ ε := le_of_tendsto (hl.sub hzφ).norm (Eventually.of_forall fun n => hε _ (hz _))
  have hy0 : y ≠ 0 := by
    rintro rfl
    rw [zero_sub, norm_neg, hζ] at hy1
    linarith
  have hin : Tendsto (fun n => z (φ n)) atTop (𝓝[closure D] ζ) :=
    tendsto_nhdsWithin_iff.2 ⟨hzφ, Eventually.of_forall fun n => subset_closure (hz _)⟩
  have hin' : Tendsto (fun n => g (z (φ n))) atTop (𝓝[closure D] y) :=
    tendsto_nhdsWithin_iff.2 ⟨hl, Eventually.of_forall fun n => subset_closure (hgD _ (hz _))⟩
  refine ⟨y, hyc, hy1, ?_, ?_⟩
  · refine tendsto_nhds_unique (((hF.gen s).1 y hyc).tendsto.comp hin') ((((hF.gen (s + c)).1 ζ hcl).tendsto.comp hin).congr fun n => ?_)
    exact RadSew.radialInv_add hF.cont (hz _)
  · have h1 := ((lg_props hF.cont (hF.gen (s + c)) hcl hζ0).1.tendsto.comp hin).sub ((lg_props hF.cont (hF.gen s) hyc hy0).1.tendsto.comp hin')
    refine le_of_tendsto h1.norm ?_
    filter_upwards [hzφ.eventually (isOpen_ne.mem_nhds hζ0)] with n hn
    exact step_in hF hε4 hε (hz _) hn

end IGBlueprint.Lib.N76_10Fin
