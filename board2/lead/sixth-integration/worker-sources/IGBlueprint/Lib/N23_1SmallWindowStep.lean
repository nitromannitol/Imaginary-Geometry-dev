import IGBlueprint.Lib.N23_1SeparatedEnd
import IGBlueprint.Lib.N23_1SmallCaps
import IGBlueprint.Lib.N20_1T

set_option autoImplicit false
noncomputable section
open Set Filter Topology Metric
open scoped NNReal Real

namespace IGBlueprint.Lib.N23_1
open IGBlueprint IGBlueprint.Lib WinDet ChartPath GapPath RadSew

/-- A fixed clamping level works uniformly for small driver oscillation
and short time around any pole in the opposite semicircle. -/
theorem canonical_window_clear_of_osc {w : ℝ → ℝ} {y T : ℝ}
    (hw : Continuous w) (hy : y ∈ Icc (π/2) (3*π/2))
    (hT : 0 ≤ T) (hTc : Real.cot (1/8)*T ≤ 1/4)
    (hosc : ∀ a ∈ Icc 0 T, |w a-w 0| ≤ 1/4) :
    ∀ a ∈ Icc 0 T, Yp (1/4) y w a ∈ Icc 1 (2*π-1) := by
  have hε : (0 : ℝ) < 1/4 := by norm_num
  have hεπ : (1/4 : ℝ) < π := by linarith [Real.pi_gt_three]
  have hcot : 0 ≤ Real.cot (1/8) := by
    rw [Real.cot_eq_cos_div_sin]
    exact div_nonneg (Real.cos_nonneg_of_mem_Icc ⟨by linarith [Real.pi_pos],by linarith [Real.pi_gt_three]⟩)
      (Real.sin_pos_of_mem_Ioo ⟨by norm_num,by linarith [Real.pi_gt_three]⟩).le
  intro a ha
  have hI := intervalIntegral.norm_integral_le_of_norm_le_const (a := 0) (b := a)
    (C := Real.cot (1/8)) (f := Zp (1/4) y w) (fun v _ => by
      rw [Real.norm_eq_abs]
      have hh := abs_gDrift_le (a := 1) (m := 0) (by norm_num) hε hεπ (Yp (1/4) y w v)
      norm_num [Zp,show (1/4 : ℝ)/2 = 1/8 by norm_num] at hh ⊢
      exact hh)
  rw [Real.norm_eq_abs,sub_zero,abs_of_nonneg ha.1] at hI
  have hb := abs_le.1 (hI.trans ((mul_le_mul_of_nonneg_left ha.2 hcot).trans hTc))
  have ho := abs_le.1 (hosc a ha)
  rw [Yp_eq hw hε hεπ ha.1]
  exact ⟨by linarith [hy.1,hb.1,ho.2,Real.pi_gt_three],by linarith [hy.2,hb.2,ho.1,Real.pi_gt_three]⟩

/-- A small actual forward window with separated endpoints supplies every
input of the periodic induction from the canonical geometry and read. -/
theorem PeriodicFrontier.step_of_small_window {W g : Angle} {s t : ℝ≥0} {pole y T : ℝ} {k : ℤ}
    (h : PeriodicFrontier W g s) (hW : Continuous W)
    (hg : ∀ r ≤ s+t, diskGenerated W r) (ht : 0 < t) (htT : (t : ℝ) < T)
    (hgeom : RadialWindowGeometry (shiftW W s) pole y (g s) T)
    (hread : RadialWindowForceRead (shiftW W s) (shiftW g s) T)
    (hc : ContinuousOn (radialTip (shiftW W s)) {r : ℝ≥0 | (r : ℝ) ≤ T})
    (hy : y ∈ Icc (π/2) (3*π/2)) (hpole : pole = W s+y+2*π*k)
    (hgap : g s ∈ Ioo (0 : ℝ) (2*π)) (hendgap : g (s+t) ∈ Ioo (0 : ℝ) (2*π))
    (htsmall : (t : ℝ) ≤ (1/100 : ℝ)^2)
    (hosc : ∀ r ≤ t, |W (s+r)-W s| ≤ 1/100)
    (hmotion : |W (s+t)+g (s+t)-(W s+g s)| < π/2) :
    PeriodicFrontier W g (s+t) := by
  let U := shiftW W s
  have hUc := continuous_shiftW hW s
  have hU0 : U 0 = W s := by simp [U,shiftW]
  have hgen (r : ℝ≥0) (hr : r ≤ t) : diskGenerated U r := hgeom.1 r ((NNReal.coe_le_coe.2 hr).trans htT.le)
  have hc' : ContinuousOn (radialTip U) (Iic t) := hc.mono (fun r hr => (NNReal.coe_le_coe.2 hr).trans htT.le)
  have hc'' : ContinuousOn (radialTip U) (Icc 0 t) := hc'.mono Icc_subset_Iic_self
  have hosc' (r : ℝ≥0) (hr : r ≤ t) : |U r-U 0| ≤ 1/100 := by
    simpa [U,shiftW] using hosc r hr
  have hL := continuousOn_radialCoverTip_short hUc hgen hc' (κ := 1/100) (by norm_num) (by norm_num) htsmall hosc'
  have hcap (r : ℝ≥0) (hr : r ≤ t) : |(radialCoverTip U r).re-W s| < π/4 := by
    have h := radialCoverTip_small hUc (hgen r hr) (κ := 1/100) (by norm_num) (by norm_num)
      ((NNReal.coe_le_coe.2 hr).trans htsmall) (fun a ha => hosc' a (ha.trans hr))
    have h' := (Complex.abs_re_le_norm (radialCoverTip U r-(U 0 : ℂ))).trans h
    rw [Complex.sub_re,Complex.ofReal_re,hU0] at h'
    linarith [Real.pi_gt_three]
  have hphys (r : ℝ≥0) (hr : r ≤ t) : dist (radialTip U r) (cis (W s)) < 1/2 := by
    rw [←hU0]
    apply radialTip_small_cap (hgen r hr) (by norm_num)
    · exact ((NNReal.coe_le_coe.2 hr).trans htsmall).trans_lt (by norm_num)
    · intro a ha
      rw [dist_eq_norm]
      exact (N20_1T.norm_cis_sub_le _ _).trans ((hosc' a.toNNReal ((Real.toNNReal_le_iff_le_coe.2 ha.2).trans hr)).trans (by norm_num))
  have hnear : ∀ z ∈ D, ‖radialInv U t z-z‖ ≤ 20*(1/100) :=
    N29_1.radialInv_near_of_osc hUc (by norm_num) (by norm_num) htsmall
      (fun a ha => hosc' a.toNNReal (Real.toNNReal_le_iff_le_coe.2 ha.2))
  have hEnd : 0 < (radialCoverTip U t).im := short_window_end_interior (g := shiftW g s) (k := k)
    hUc ht htT (by simpa [shiftW] using hgeom) hread hy (by rw [hU0]; exact hpole)
    (by simpa [shiftW] using show g s ∈ Icc (0 : ℝ) (2*π) from ⟨hgap.1.le,hgap.2.le⟩)
    hendgap hc'' (by rw [hU0]; exact hcap) (by rw [hU0]; exact hphys)
  exact h.step_of_window hW hg ht htT hgeom hread hy hpole hgap hendgap hc'' (hL.mono Icc_subset_Iic_self)
    hcap hphys hEnd hmotion (by norm_num) hnear

end IGBlueprint.Lib.N23_1
