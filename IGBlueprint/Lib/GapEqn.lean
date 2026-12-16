import IGBlueprint.Lib.GapProps

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Interval

/-! # The limit gap path solves the gap equation

Splitting the regularized drift at the level `η` into the bounded interior part
`qη = (1 - cut2 η) gDrift_η` and the localized part, the defect
`X_t - x - e B_t - ∫₀ᵗ (a cot(X/2) - m)` is bounded by `liminf_k Y_{ε_k}(t)` pathwise
(`ofReal_abs_defect_le`), and Fatou's lemma makes this `liminf` vanish almost surely
(`ae_liminf_Yv_eq_zero`). Hence almost surely the limit path solves the gap equation for all
times (`ae_gapSolution`). -/

namespace IGBlueprint.Lib.GapEqn

open InteractingSLE.Bessel IGBlueprint.Lib.GapPath IGBlueprint.Lib.GapTest
  IGBlueprint.Lib.GapEst IGBlueprint.Lib.GapLimit IGBlueprint.Lib.GapFatou
  IGBlueprint.Lib.GapProps

variable {a m : ℝ}

/-! ### The interior part of the drift -/

def qη (a m η y : ℝ) : ℝ := (1 - cut2 η y) * gDrift a m η y

theorem cut2_le_one {η : ℝ} (hη0 : 0 < η) (hη : η ≤ π / 2) (y : ℝ) : cut2 η y ≤ 1 := by
  have hpi := pi_gt_two
  unfold cut2
  rcases lt_or_ge y (2 * η) with h | h
  · rw [cut_eq_zero hη0 (by linarith : 2 * η ≤ 2 * π - y), add_zero]; exact cut_le_one _ _
  · rw [cut_eq_zero hη0 h, zero_add]; exact cut_le_one _ _

theorem cut2_eq_one_of_not_mem {η y : ℝ} (hη0 : 0 < η) (hη : η ≤ π / 2)
    (hy : y ∉ Icc η (2 * π - η)) : cut2 η y = 1 := by
  have hpi := pi_gt_two
  simp only [mem_Icc, not_and_or, not_le] at hy
  unfold cut2
  rcases hy with h | h
  · rw [cut_eq_one hη0 h.le, cut_eq_zero hη0 (by linarith : 2 * η ≤ 2 * π - y)]; ring
  · rw [cut_eq_one hη0 (by linarith : 2 * π - y ≤ η), cut_eq_zero hη0 (by linarith : 2 * η ≤ y)]
    ring

theorem qη_eq {ε η : ℝ} (hε : 0 < ε) (hεη : ε ≤ η) (hη : η ≤ π / 2) (y : ℝ) :
    (1 - cut2 η y) * gDrift a m ε y = qη a m η y := by
  have hη0 : 0 < η := hε.trans_le hεη
  unfold qη
  by_cases hy : y ∈ Icc η (2 * π - η)
  · rw [gDrift_of_mem hy, gDrift_of_mem ⟨hεη.trans hy.1, by linarith [hy.2]⟩]
  · rw [cut2_eq_one_of_not_mem hη0 hη hy]; ring

theorem abs_qη_le {η y : ℝ} (hη0 : 0 < η) (hη : η ≤ π / 2) (hy : y ∈ Ioo 0 (2 * π)) :
    |qη a m η y| ≤ |a * Real.cot (y / 2) - m| := by
  unfold qη
  by_cases hy' : y ∈ Icc η (2 * π - η)
  · rw [gDrift_of_mem hy', abs_mul]
    have h1 := cut2_le_one hη0 hη y
    have h0 := cut2_nonneg η y
    rw [abs_of_nonneg (by linarith : 0 ≤ 1 - cut2 η y)]
    have := abs_nonneg (a * Real.cot (y / 2) - m)
    nlinarith
  · rw [cut2_eq_one_of_not_mem hη0 hη hy']; simp

theorem continuous_qη (ha : 0 ≤ a) {η : ℝ} (hη0 : 0 < η) (hη : η < π) :
    Continuous (qη a m η) :=
  (continuous_const.sub (continuous_cut2 η)).mul (continuous_gDrift ha hη0 hη)

theorem abs_qη_le_dB (ha : 0 ≤ a) {η : ℝ} (hη0 : 0 < η) (hη : η ≤ π / 2) (y : ℝ) :
    |qη a m η y| ≤ dB a m η := by
  have hpi := pi_gt_two
  have h1 := cut2_le_one hη0 hη y
  have h0 := cut2_nonneg η y
  have h2 := abs_gDrift_le (m := m) ha hη0 (by linarith) y
  unfold qη
  rw [abs_mul, abs_of_nonneg (by linarith : 0 ≤ 1 - cut2 η y)]
  have h3 : |gDrift a m η y| ≤ dB a m η := h2
  have := abs_nonneg (gDrift a m η y)
  nlinarith

theorem tendsto_qη (ha : 0 < a) {y : ℝ} (hy : y ∈ Ioo 0 (2 * π)) {e : ℝ} :
    Tendsto (fun k => qη a m (eps a m e k) y) atTop (𝓝 (a * Real.cot (y / 2) - m)) := by
  have hpi := pi_gt_two
  have hpos : 0 < min y (2 * π - y) / 2 := by
    have := lt_min hy.1 (by linarith [hy.2] : 0 < 2 * π - y); linarith
  have hev : ∀ᶠ k in atTop, eps a m e k < min y (2 * π - y) / 2 :=
    (tendsto_eps ha).eventually (gt_mem_nhds hpos)
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [hev] with k hk
  have hk0 := eps_pos (m := m) (e := e) ha k
  have h1 := min_le_left y (2 * π - y)
  have h2 := min_le_right y (2 * π - y)
  have hc : cut2 (eps a m e k) y = 0 := by
    unfold cut2
    rw [cut_eq_zero hk0 (by linarith), cut_eq_zero hk0 (by linarith)]; ring
  unfold qη
  rw [hc, gDrift_of_mem ⟨by linarith, by linarith⟩]; ring

/-! ### The pathwise defect bound -/

section Pathwise

variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {B : ℝ≥0 → Ω → ℝ} {e x : ℝ}

theorem Yv_mono (hBc : ∀ ω, Continuous (B · ω)) (ha : 0 < a) (η : ℝ) {s t : ℝ≥0} (hst : s ≤ t)
    (ω : Ω) : Yv a m e x B η s ω ≤ Yv a m e x B η t ω := by
  have hpi := pi_gt_two
  refine liminf_le_liminf (Eventually.of_forall fun n => ENNReal.ofReal_le_ofReal ?_)
  exact gJ_mono hBc ha.le (eps_pos ha n) (by linarith [eps_le_pi (m := m) (e := e) ha n]) η hst ω

/-- Step one: the defect relative to the interior drift at level `η`. -/
theorem abs_defect_n_le (hBc : ∀ ω, Continuous (B · ω)) (ha : 0 < a) {η : ℝ} {n : ℕ}
    (hn : eps a m e n ≤ η) (hη : η ≤ π / 2) (t : ℝ≥0) (ω : Ω) :
    |U a m e x B n t ω - x - B t ω * e -
        ∫ r in (0 : ℝ)..t, qη a m η (U a m e x B n r.toNNReal ω)|
      ≤ gJ a m (eps a m e n) e x η B t ω := by
  have hpi := pi_gt_two
  have hε := eps_pos (m := m) (e := e) ha n
  have hεπ : eps a m e n < π := by linarith
  have hη0 : 0 < η := hε.trans_le hn
  have hU := gProc_integralEq (m := m) (e := e) (x := x) hBc ha.le hε hεπ ω t
  have hc1 : Continuous fun r : ℝ => gDrift a m (eps a m e n) (U a m e x B n r.toNNReal ω) :=
    continuous_gDrift_gProc hBc ha.le hε hεπ ω
  have hcq : Continuous fun r : ℝ => qη a m η (U a m e x B n r.toNNReal ω) :=
    (continuous_qη ha.le hη0 (by linarith)).comp
      ((continuous_gProc hBc ha.le hε hεπ ω).comp continuous_real_toNNReal)
  have hcc : Continuous fun r : ℝ => cut2 η (U a m e x B n r.toNNReal ω) *
      gDrift a m (eps a m e n) (U a m e x B n r.toNNReal ω) :=
    ((continuous_cut2 η).comp ((continuous_gProc hBc ha.le hε hεπ ω).comp
      continuous_real_toNNReal)).mul hc1
  have hsplit : ∫ r in (0 : ℝ)..t, gDrift a m (eps a m e n)
        (gProc a m (eps a m e n) e x B r.toNNReal ω)
      = (∫ r in (0 : ℝ)..t, qη a m η (U a m e x B n r.toNNReal ω)) +
        ∫ r in (0 : ℝ)..t, cut2 η (U a m e x B n r.toNNReal ω) *
          gDrift a m (eps a m e n) (U a m e x B n r.toNNReal ω) := by
    rw [← intervalIntegral.integral_add (hcq.intervalIntegrable 0 t) (hcc.intervalIntegrable 0 t)]
    refine intervalIntegral.integral_congr fun r _ => ?_
    show gDrift a m (eps a m e n) (U a m e x B n r.toNNReal ω) =
      qη a m η (U a m e x B n r.toNNReal ω) + cut2 η (U a m e x B n r.toNNReal ω) *
        gDrift a m (eps a m e n) (U a m e x B n r.toNNReal ω)
    rw [← qη_eq hε hn hη]; ring
  have hUe : U a m e x B n t ω = gProc a m (eps a m e n) e x B t ω := rfl
  rw [hUe, hU, smul_eq_mul, hsplit]
  have : x + ((∫ r in (0 : ℝ)..t, qη a m η (U a m e x B n r.toNNReal ω)) +
      ∫ r in (0 : ℝ)..t, cut2 η (U a m e x B n r.toNNReal ω) *
        gDrift a m (eps a m e n) (U a m e x B n r.toNNReal ω)) + B t ω * e - x - B t ω * e -
      ∫ r in (0 : ℝ)..t, qη a m η (U a m e x B n r.toNNReal ω)
      = ∫ r in (0 : ℝ)..t, cut2 η (U a m e x B n r.toNNReal ω) *
        gDrift a m (eps a m e n) (U a m e x B n r.toNNReal ω) := by ring
  rw [this, gJ]
  refine (intervalIntegral.abs_integral_le_integral_abs t.coe_nonneg).trans (le_of_eq ?_)
  refine intervalIntegral.integral_congr fun r _ => ?_
  simp only [abs_mul, abs_of_nonneg (cut2_nonneg _ _)]
  rfl

theorem tendsto_integral_qη (hBc : ∀ ω, Continuous (B · ω)) (ha : 0 < a) {ω : Ω}
    (hω : Good a m e x B ω) {η : ℝ} (hη0 : 0 < η) (hη : η ≤ π / 2) (t : ℝ≥0) :
    Tendsto (fun n => ∫ r in (0 : ℝ)..t, qη a m η (U a m e x B n r.toNNReal ω)) atTop
      (𝓝 (∫ r in (0 : ℝ)..t, qη a m η (gLim a m e x B r.toNNReal ω))) := by
  have hpi := pi_gt_two
  have hq := continuous_qη (m := m) ha.le hη0 (by linarith : η < π)
  refine intervalIntegral.tendsto_integral_filter_of_dominated_convergence (fun _ => dB a m η)
    (Eventually.of_forall fun n => ?_) (Eventually.of_forall fun n => ae_of_all _ fun r _ => ?_)
    intervalIntegrable_const (ae_of_all _ fun r _ => ?_)
  · exact (hq.comp ((continuous_gProc hBc ha.le (eps_pos ha n)
      (by linarith [eps_le_pi (m := m) (e := e) ha n]) ω).comp
      continuous_real_toNNReal)).aestronglyMeasurable
  · rw [Real.norm_eq_abs]; exact abs_qη_le_dB ha.le hη0 hη _
  · exact (hq.tendsto _).comp (tendsto_U hBc ha hω r.toNNReal)

/-- Step two: `ofReal |defect at level η| ≤ Y_η(t)`. -/
theorem ofReal_defect_η_le (hBc : ∀ ω, Continuous (B · ω)) (ha : 0 < a) {ω : Ω}
    (hω : Good a m e x B ω) {η : ℝ} (hη0 : 0 < η) (hη : η ≤ π / 2) (t : ℝ≥0) :
    ENNReal.ofReal |gLim a m e x B t ω - x - B t ω * e -
        ∫ r in (0 : ℝ)..t, qη a m η (gLim a m e x B r.toNNReal ω)|
      ≤ Yv a m e x B η t ω := by
  have hT : Tendsto (fun n => ENNReal.ofReal |U a m e x B n t ω - x - B t ω * e -
      ∫ r in (0 : ℝ)..t, qη a m η (U a m e x B n r.toNNReal ω)|) atTop
      (𝓝 (ENNReal.ofReal |gLim a m e x B t ω - x - B t ω * e -
        ∫ r in (0 : ℝ)..t, qη a m η (gLim a m e x B r.toNNReal ω)|)) :=
    (ENNReal.continuous_ofReal.tendsto _).comp ((((tendsto_U hBc ha hω t).sub_const _).sub_const
      _).sub (tendsto_integral_qη hBc ha hω hη0 hη t)).abs
  rw [← hT.liminf_eq, Yv]
  refine liminf_le_liminf ?_
  have hev : ∀ᶠ n in atTop, eps a m e n ≤ η :=
    (tendsto_eps ha).eventually (ge_mem_nhds hη0)
  filter_upwards [hev] with n hn
  exact ENNReal.ofReal_le_ofReal (abs_defect_n_le hBc ha hn hη t ω)

theorem tendsto_integral_qη_eps (hBc : ∀ ω, Continuous (B · ω)) (ha : 0 < a) {ω : Ω}
    (hω : Fin0 a m e x B ω) (t : ℝ≥0) :
    Tendsto (fun k => ∫ r in (0 : ℝ)..t, qη a m (eps a m e k) (gLim a m e x B r.toNNReal ω))
      atTop (𝓝 (∫ r in (0 : ℝ)..t, (a * Real.cot (gLim a m e x B r.toNNReal ω / 2) - m))) := by
  have hpi := pi_gt_two
  have hc := continuous_gLim_real hBc ha hω.1
  obtain ⟨N, hN⟩ := exists_nat_gt (t : ℝ)
  have hsub : Ioc 0 (t : ℝ) ⊆ Ioc 0 (N : ℝ) := Ioc_subset_Ioc_right hN.le
  have hae : ∀ᵐ r ∂volume, r ∈ Ι (0 : ℝ) t → gLim a m e x B r.toNNReal ω ∈ Ioo 0 (2 * π) := by
    have h := ae_restrict_of_ae_restrict_of_subset hsub (ae_mem_Ioo hBc ha hω N)
    rw [ae_restrict_iff' measurableSet_Ioc] at h
    filter_upwards [h] with r hr hrI
    rw [uIoc_of_le t.coe_nonneg] at hrI
    exact hr hrI
  have hbI : IntervalIntegrable (fun r : ℝ => |a * Real.cot (gLim a m e x B r.toNNReal ω / 2) - m|)
      volume 0 t := by
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le t.coe_nonneg]
    have hI : IntegrableOn (fun r : ℝ => |a * Real.cot (gLim a m e x B r.toNNReal ω / 2) - m|)
        (Ioc 0 (N : ℝ)) :=
      (((integrableOn_cot hBc ha hω N).const_mul a).sub (integrableOn_const (by simp))).abs
    exact hI.mono_set hsub
  refine intervalIntegral.tendsto_integral_filter_of_dominated_convergence _
    (Eventually.of_forall fun k => ?_) (Eventually.of_forall fun k => ?_) hbI ?_
  · exact ((continuous_qη ha.le (eps_pos ha k) (by linarith [eps_le_pi (m := m) (e := e) ha k])).comp
      hc).aestronglyMeasurable
  · filter_upwards [hae] with r hr hrI
    rw [Real.norm_eq_abs]
    exact abs_qη_le (eps_pos ha k) (by linarith [eps_le_pi (m := m) (e := e) ha k]) (hr hrI)
  · filter_upwards [hae] with r hr hrI
    exact tendsto_qη ha (hr hrI)

/-- **The pathwise defect bound.** -/
theorem ofReal_abs_defect_le (hBc : ∀ ω, Continuous (B · ω)) (ha : 0 < a) {ω : Ω}
    (hω : Fin0 a m e x B ω) (t : ℝ≥0) :
    ENNReal.ofReal |gLim a m e x B t ω - x - B t ω * e -
        ∫ r in (0 : ℝ)..t, (a * Real.cot (gLim a m e x B r.toNNReal ω / 2) - m)|
      ≤ liminf (fun k => Yv a m e x B (eps a m e k) t ω) atTop := by
  have hpi := pi_gt_two
  have hT : Tendsto (fun k => ENNReal.ofReal |gLim a m e x B t ω - x - B t ω * e -
      ∫ r in (0 : ℝ)..t, qη a m (eps a m e k) (gLim a m e x B r.toNNReal ω)|) atTop
      (𝓝 (ENNReal.ofReal |gLim a m e x B t ω - x - B t ω * e -
        ∫ r in (0 : ℝ)..t, (a * Real.cot (gLim a m e x B r.toNNReal ω / 2) - m)|)) :=
    (ENNReal.continuous_ofReal.tendsto _).comp
      (tendsto_const_nhds.sub (tendsto_integral_qη_eps hBc ha hω t)).abs
  rw [← hT.liminf_eq]
  exact liminf_le_liminf (Eventually.of_forall fun k => ofReal_defect_η_le hBc ha hω.1
    (eps_pos ha k) (by linarith [eps_le_pi (m := m) (e := e) ha k]) t)

end Pathwise

end IGBlueprint.Lib.GapEqn
