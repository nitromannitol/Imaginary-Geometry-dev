import IGBlueprint.Lib.N29_1T
import IGBlueprint.Lib.N29_1S
import IGBlueprint.Lib.RadSewB

/-!
# Node 29.1, step 5b: one step of the log tip

With the step relation `inv (σ+c) = inv σ ∘ g` (`g` the inverse radial map of the inward chain
at time `c`), the normalized logs satisfy `log B_{σ+c} = log B_σ ∘ g + λ` on the disk, where
`λ = -c - log (g(z)/z)`. If `g` moves points of the disk by at most `ε`, the maximum principle
gives `|g(z)/z - 1| ≤ 2ε`, so at the driver the boundary log at time `σ+c` is the boundary log at
time `σ` at the tip of the inward chain, up to `c + 3ε`.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology
open scoped NNReal

namespace IGBlueprint.Lib.N29_1

open IGBlueprint

theorem dslope_near {W : Angle} (hW : Continuous W) {c : ℝ≥0} {ε : ℝ}
    (hε : ∀ z ∈ D, ‖radialInv W c z - z‖ ≤ ε) :
    ∀ z ∈ D, ‖dslope (radialInv W c) 0 z - 1‖ ≤ 2 * ε := by
  set g := radialInv W c
  have hcW := RadSew.contW hW c
  have hgd : DifferentiableOn ℂ g D := radialInv_differentiableOn hcW
  have hH : DifferentiableOn ℂ (dslope g 0) D :=
    (Complex.differentiableOn_dslope D_mem_nhds_zero).2 hgd
  have g0 : g 0 = 0 := radialInv_zero hcW
  have hε0 : 0 ≤ ε := by
    have := hε 0 zero_mem_D
    rw [g0, sub_zero, norm_zero] at this
    exact this
  intro z hz
  have hz1 : ‖z‖ < 1 := norm_lt_one_of_mem_D hz
  set ρ := (max ‖z‖ (1 / 2) + 1) / 2 with hρdef
  have hm1 : max ‖z‖ (1 / 2) < 1 := max_lt hz1 (by norm_num)
  have hρ1 : ρ < 1 := by linarith
  have hρz : ‖z‖ < ρ := by linarith [le_max_left ‖z‖ (1 / 2)]
  have hρh : 3 / 4 ≤ ρ := by linarith [le_max_right ‖z‖ (1 / 2)]
  have hρ0 : 0 < ρ := by linarith
  have hsub : Metric.closedBall (0 : ℂ) ρ ⊆ D := by
    intro w hw
    show w ∈ Metric.ball (0 : ℂ) 1
    rw [mem_ball_zero_iff]
    exact lt_of_le_of_lt (mem_closedBall_zero_iff.1 hw) hρ1
  have hdc : DiffContOnCl ℂ (fun w => dslope g 0 w - 1) (Metric.ball 0 ρ) := by
    apply DifferentiableOn.diffContOnCl
    rw [closure_ball _ hρ0.ne']
    exact (hH.sub_const 1).mono hsub
  apply Complex.norm_le_of_forall_mem_frontier_norm_le Metric.isBounded_ball hdc
  · intro w hw
    rw [frontier_ball _ hρ0.ne', mem_sphere_zero_iff_norm] at hw
    have hw0 : w ≠ 0 := by
      intro h
      rw [h, norm_zero] at hw
      linarith
    have hwD : w ∈ D := hsub (mem_closedBall_zero_iff.2 hw.le)
    rw [dslope_of_ne _ hw0, slope_def_field, g0, sub_zero, sub_zero]
    have : g w / w - 1 = (g w - w) / w := by field_simp
    rw [this, norm_div, hw, div_le_iff₀ hρ0]
    calc ‖g w - w‖ ≤ ε := hε w hwD
      _ ≤ 2 * ε * ρ := by nlinarith
  · rw [closure_ball _ hρ0.ne']
    exact mem_closedBall_zero_iff.2 hρz.le

theorem cis_add (a b : ℝ) : cis (a + b) = cis a * cis b := by
  unfold cis
  rw [← Complex.exp_add]
  push_cast
  ring_nf

theorem continuous_inward_W {e : PlaneRay} (hU : Continuous e.U) (σ : ℝ) :
    Continuous (e.inward σ).W := by
  show Continuous fun t : ℝ≥0 => e.w σ - (e.U (σ + t) - e.U σ)
  exact continuous_const.sub ((hU.comp (continuous_const.add NNReal.continuous_coe)).sub
    continuous_const)

theorem cis_inward_W (e : PlaneRay) (σ : ℝ) (c : ℝ≥0) :
    cis ((e.inward σ).W c) = cis (-e.U (σ + c)) := by
  show cis (-fracTurn (e.U σ) - (e.U (σ + c) - e.U σ)) = _
  have : -fracTurn (e.U σ) - (e.U (σ + c) - e.U σ) =
      -fracTurn (e.U σ) + (e.U σ - e.U (σ + c)) := by ring
  rw [this, cis_add, cis_neg_fracTurn, ← cis_add]
  congr 1
  ring

/-- The tip of the inward chain is within `ε` of the driver. -/
theorem norm_tip_sub_le {W : Angle} (hW : Continuous W) {c : ℝ≥0}
    (hgc : ContinuousOn (radialInv W c) (closure D)) {ε : ℝ}
    (hε : ∀ z ∈ D, ‖radialInv W c z - z‖ ≤ ε) {v : ℂ} (hv : v ∈ closure D) :
    ‖radialInv W c v - v‖ ≤ ε := by
  haveI : (𝓝[D] v).NeBot := mem_closure_iff_nhdsWithin_neBot.1 hv
  have ht : Tendsto (fun z => radialInv W c z - z) (𝓝[D] v) (𝓝 (radialInv W c v - v)) :=
    ((hgc v hv).tendsto.mono_left (nhdsWithin_mono _ subset_closure)).sub
      (tendsto_id.mono_left nhdsWithin_le_nhds)
  have := ht.norm
  apply le_of_tendsto this
  filter_upwards [self_mem_nhdsWithin] with z hz
  exact hε z hz

/-- **One step of the boundary log.** -/
theorem bdLog_step {e : PlaneRay} {σ : ℝ} {c : ℝ≥0} (hU : Continuous e.U) (hstep : e.step σ c)
    (hσ : e.atTip σ) (hσc : e.atTip (σ + c)) (hη : e.η (σ + c) ≠ 0) {ε : ℝ} (hε4 : ε ≤ 1 / 4)
    (hε : ∀ z ∈ D, ‖(e.inward σ).inv c z - z‖ ≤ ε) :
    ‖bdLog (σ + c) (e.inv (σ + c)) (cis (-e.U (σ + c))) -
      bdLog σ (e.inv σ) ((e.inward σ).tip c)‖ ≤ c + 3 * ε := by
  set W := (e.inward σ).W
  have hW : Continuous W := continuous_inward_W hU σ
  have hcW := RadSew.contW hW c
  set g := radialInv W c
  have hgdef : (e.inward σ).inv c = g := rfl
  rw [hgdef] at hε
  have hgcl : ContinuousOn g (closure D) := hstep.1.1
  have hgd : DifferentiableOn ℂ g D := radialInv_differentiableOn hcW
  have g0 : g 0 = 0 := radialInv_zero hcW
  have hgD : ∀ z ∈ D, g z ∈ D := fun z hz => RadSew.radialInv_mem_D hW hz
  have hg0 : ∀ z ∈ D, z ≠ 0 → g z ≠ 0 := fun z hz h => radialInv_ne_zero hcW hz h
  have hgder : HasDerivAt g (Complex.exp (-(((c : ℝ) : ℂ)))) 0 := radialInv_hasDerivAt_zero hcW
  set H := dslope g 0
  have hHn : ∀ z ∈ D, ‖H z - 1‖ ≤ 2 * ε := dslope_near hW hε
  have hHs : ∀ z ∈ D, H z ∈ Complex.slitPlane := by
    intro z hz
    have hsplit : H z = 1 + (H z - 1) := by ring
    rw [hsplit]
    exact Complex.mem_slitPlane_of_norm_lt_one (by linarith [hHn z hz])
  have hHc : ContinuousOn H D :=
    ((Complex.differentiableOn_dslope D_mem_nhds_zero).2 hgd).continuousOn
  have hH0 : H 0 = Complex.exp (-(((c : ℝ) : ℂ))) := by
    show dslope g 0 0 = _
    rw [dslope_same, hgder.deriv]
  have hHz : ∀ z, z ≠ 0 → H z = g z / z := by
    intro z hz
    show dslope g 0 z = _
    rw [dslope_of_ne _ hz, slope_def_field, g0, sub_zero, sub_zero]
  set lam := fun z => -(((c : ℝ) : ℂ)) - Complex.log (H z)
  have hlamc : ContinuousOn lam D := by
    apply continuousOn_const.sub
    intro z hz
    exact ContinuousWithinAt.clog (hHc z hz) (hHs z hz)
  -- the logs
  have hK0 : (0 : ℂ) ∈ e.trace σ := mem_insert _ _
  have hK1 : (0 : ℂ) ∈ e.trace (σ + c) := mem_insert _ _
  obtain ⟨hF0d, hF00, hF0e⟩ := logAt_diskB hσ.1 hK0
  obtain ⟨hF1d, hF10, hF1e⟩ := logAt_diskB hσc.1 hK1
  set F0 := logAt D (diskB σ (e.inv σ)) 0 0
  set F1 := logAt D (diskB (σ + c) (e.inv (σ + c))) 0 0
  have hstepz : ∀ z ∈ closure D, e.inv (σ + c) (pt z) = e.inv σ (pt (g z)) := hstep.2.2
  have hid : ∀ z ∈ D, F1 z = F0 (g z) + lam z := by
    apply eq_of_exp_eq_on_D hF1d.continuousOn
    · exact (hF0d.continuousOn.comp (hgd.continuousOn) (fun z hz => hgD z hz)).add hlamc
    · intro z hz
      rw [hF1e z hz, Complex.exp_add, hF0e (g z) (hgD z hz)]
      show diskB (σ + c) (e.inv (σ + c)) z =
        diskB σ (e.inv σ) (g z) * Complex.exp (-(((c : ℝ) : ℂ)) - Complex.log (H z))
      rw [Complex.exp_sub, Complex.exp_log (Complex.slitPlane_ne_zero (hHs z hz))]
      by_cases hz0 : z = 0
      · subst hz0
        rw [g0, hH0, div_self (Complex.exp_ne_zero _)]
        simp [diskB]
      · have hgz := hg0 z hz hz0
        rw [diskB_of_ne hz0, diskB_of_ne hgz, hHz z hz0]
        show _ * z * value (e.inv (σ + c) (pt z)) = _ * g z * value (e.inv σ (pt (g z))) * _
        rw [hstepz z (subset_closure hz)]
        have he : (Real.exp (-((σ : ℝ) + (c : ℝ))) : ℂ) =
            (Real.exp (-σ) : ℂ) * Complex.exp (-(((c : ℝ) : ℂ))) := by
          rw [neg_add, Real.exp_add, Complex.ofReal_mul, Complex.ofReal_exp]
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
  -- boundary limits
  set ξ := cis (-e.U (σ + c))
  have hξ : cis (W c) = ξ := cis_inward_W e σ c
  have hξcl : ξ ∈ closure D := RadSew.mem_closure_D_cis _
  have hξ0 : ξ ≠ 0 := by
    intro h
    have := norm_cis (-e.U (σ + c))
    rw [show cis (-e.U (σ + c)) = ξ from rfl, h, norm_zero] at this
    exact zero_ne_one this
  have htip : (e.inward σ).tip c = g ξ := by
    show radialInv W c (cis (W c)) = g ξ
    rw [hξ]
  set p := g ξ
  have hpcl : p ∈ closure D := RadSew.radialInv_mem_closure hW hgcl hξcl
  have hfp : e.inv σ (pt p) = pt (e.η (σ + c)) := by
    rw [← htip]
    exact hstep.2.1
  obtain ⟨-, -, hF0lim⟩ := bdLog_props hσ.1 hK0 hpcl hη hfp
  have hgt : Tendsto g (𝓝[D] ξ) (𝓝[D] p) := by
    rw [tendsto_nhdsWithin_iff]
    refine ⟨(hgcl ξ hξcl).tendsto.mono_left (nhdsWithin_mono _ subset_closure), ?_⟩
    filter_upwards [self_mem_nhdsWithin] with z hz
    exact hgD z hz
  have h1 : Tendsto (fun z => F0 (g z)) (𝓝[D] ξ) (𝓝 (bdLog σ (e.inv σ) p)) := hF0lim.comp hgt
  have hHt : Tendsto H (𝓝[D] ξ) (𝓝 (g ξ / ξ)) := by
    have h2 : Tendsto (fun z => g z / z) (𝓝[D] ξ) (𝓝 (g ξ / ξ)) :=
      ((hgcl ξ hξcl).tendsto.mono_left (nhdsWithin_mono _ subset_closure)).div
        (tendsto_id.mono_left nhdsWithin_le_nhds) hξ0
    apply h2.congr'
    filter_upwards [mem_nhdsWithin_of_mem_nhds (isOpen_ne.mem_nhds hξ0)] with z hz
    exact (hHz z hz).symm
  haveI : (𝓝[D] ξ).NeBot := mem_closure_iff_nhdsWithin_neBot.1 hξcl
  have hHξ : ‖g ξ / ξ - 1‖ ≤ 2 * ε := by
    apply le_of_tendsto ((hHt.sub_const 1).norm)
    filter_upwards [self_mem_nhdsWithin] with z hz
    exact hHn z hz
  have hslξ : g ξ / ξ ∈ Complex.slitPlane := by
    have hsplit : g ξ / ξ = 1 + (g ξ / ξ - 1) := by ring
    rw [hsplit]
    exact Complex.mem_slitPlane_of_norm_lt_one (by linarith)
  have h3 : Tendsto lam (𝓝[D] ξ) (𝓝 (-(((c : ℝ) : ℂ)) - Complex.log (g ξ / ξ))) :=
    tendsto_const_nhds.sub ((continuousAt_clog hslξ).tendsto.comp hHt)
  have h4 : Tendsto F1 (𝓝[D] ξ)
      (𝓝 (bdLog σ (e.inv σ) p + (-(((c : ℝ) : ℂ)) - Complex.log (g ξ / ξ)))) := by
    apply (h1.add h3).congr'
    filter_upwards [self_mem_nhdsWithin] with z hz
    exact (hid z hz).symm
  have hbd : bdLog (σ + c) (e.inv (σ + c)) ξ =
      bdLog σ (e.inv σ) p + (-(((c : ℝ) : ℂ)) - Complex.log (g ξ / ξ)) := h4.limUnder_eq
  rw [htip, hbd, add_sub_cancel_left]
  have hlog : ‖Complex.log (g ξ / ξ)‖ ≤ 3 / 2 * (2 * ε) := by
    have h5 : ‖g ξ / ξ - 1‖ ≤ 1 / 2 := by linarith
    have := Complex.norm_log_one_add_half_le_self h5
    rw [add_sub_cancel] at this
    nlinarith [norm_nonneg (g ξ / ξ - 1)]
  calc ‖-(((c : ℝ) : ℂ)) - Complex.log (g ξ / ξ)‖ ≤ ‖(((c : ℝ) : ℂ))‖ + ‖Complex.log (g ξ / ξ)‖ := by
        rw [sub_eq_add_neg, ← neg_add]
        rw [norm_neg]
        exact norm_add_le _ _
    _ ≤ c + 3 * ε := by
        rw [Complex.norm_real, Real.norm_of_nonneg c.coe_nonneg]
        linarith

end IGBlueprint.Lib.N29_1
