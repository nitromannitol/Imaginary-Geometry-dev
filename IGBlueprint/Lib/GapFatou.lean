import IGBlueprint.Lib.GapLimit

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real

/-! # The limit of the regularized gap processes: pointwise facts

Deterministic lemmas for the limit path: the regularized drifts along a convergent sequence
converge inside `(0, 2π)` (`tendsto_gDrift_of_mem`) and blow up at the ends
(`tendsto_atTop_of_nonpos`, `tendsto_atTop_of_ge`); with Fatou's lemma in time a finite
`liminf` of the localized drift integrals forces zero occupation of the ends and integrability of
the drift along the limit (`ae_mem_Ioo_of_lt_top`, `lintegral_lt_top_of_lt_top`). -/

namespace IGBlueprint.Lib.GapFatou

open InteractingSLE.Bessel IGBlueprint.Lib.GapPath IGBlueprint.Lib.GapTest
  IGBlueprint.Lib.GapEst IGBlueprint.Lib.GapLimit

variable {a m : ℝ}

theorem continuousAt_cot_half {y : ℝ} (hy : y ∈ Ioo 0 (2 * π)) :
    ContinuousAt (fun z => Real.cot (z / 2)) y := by
  have hs : Real.sin (y / 2) ≠ 0 :=
    (Real.sin_pos_of_pos_of_lt_pi (by linarith [hy.1]) (by linarith [hy.2])).ne'
  have : (fun z => Real.cot (z / 2)) = fun z => Real.cos (z / 2) / Real.sin (z / 2) :=
    funext fun z => Real.cot_eq_cos_div_sin _
  rw [this]
  exact ((Real.continuous_cos.comp (continuous_id.div_const 2)).continuousAt).div
    ((Real.continuous_sin.comp (continuous_id.div_const 2)).continuousAt) hs

theorem tendsto_clampE {y : ℝ} (hy : y ∈ Ioo 0 (2 * π)) {yn εn : ℕ → ℝ}
    (hyn : Tendsto yn atTop (𝓝 y)) (hε : Tendsto εn atTop (𝓝 0)) :
    Tendsto (fun n => clampE (εn n) (yn n)) atTop (𝓝 y) := by
  have h := hε.max (hyn.min ((tendsto_const_nhds (x := 2 * π)).sub hε))
  rw [sub_zero, min_eq_left hy.2.le, max_eq_right hy.1.le] at h
  exact h

theorem tendsto_gDrift_of_mem {y : ℝ} (hy : y ∈ Ioo 0 (2 * π)) {yn εn : ℕ → ℝ}
    (hyn : Tendsto yn atTop (𝓝 y)) (hε : Tendsto εn atTop (𝓝 0)) :
    Tendsto (fun n => gDrift a m (εn n) (yn n)) atTop (𝓝 (a * Real.cot (y / 2) - m)) :=
  (((continuousAt_cot_half hy).tendsto.comp (tendsto_clampE hy hyn hε)).const_mul a).sub_const m

theorem tendsto_atTop_of_nonpos (ha : 0 < a) {y η : ℝ} (hy : y ≤ 0) (hη : 0 < η)
    {yn εn : ℕ → ℝ} (hyn : Tendsto yn atTop (𝓝 y)) (hε : Tendsto εn atTop (𝓝 0))
    (hεpos : ∀ n, 0 < εn n) :
    Tendsto (fun n => cut2 η (yn n) * |gDrift a m (εn n) (yn n)|) atTop atTop := by
  have hpi := pi_gt_two
  set M : ℕ → ℝ := fun n => max (yn n) (εn n)
  have hM : Tendsto M atTop (𝓝 0) := by
    have := hyn.max hε
    rwa [max_eq_right hy] at this
  have hMpos : ∀ n, 0 < M n := fun n => (hεpos n).trans_le (le_max_right _ _)
  have hM' : Tendsto M atTop (𝓝[>] 0) :=
    tendsto_nhdsWithin_iff.2 ⟨hM, Eventually.of_forall hMpos⟩
  have hinv : Tendsto (fun n => a * (M n)⁻¹ - |m|) atTop atTop :=
    tendsto_atTop_add_const_right _ _ ((tendsto_inv_nhdsGT_zero.comp hM').const_mul_atTop ha)
  refine tendsto_atTop_mono' _ ?_ hinv
  have e1 : ∀ᶠ n in atTop, yn n < η := hyn.eventually (gt_mem_nhds (hy.trans_lt hη))
  have e2 : ∀ᶠ n in atTop, M n < π / 2 := hM.eventually (gt_mem_nhds (by linarith))
  have e3 : ∀ᶠ n in atTop, εn n < π := hε.eventually (gt_mem_nhds (by linarith))
  have e4 : ∀ᶠ n in atTop, yn n < π := hyn.eventually (gt_mem_nhds (by linarith))
  filter_upwards [e1, e2, e3, e4] with n h1 h2 h3 h4
  have hyπ : yn n ≤ π := h4.le
  have hb : gDrift a m (εn n) (yn n) = a * Real.cot (M n / 2) - m := by
    rw [gDrift, clampE_of_le_pi h3.le hyπ]
  have hk := inv_le_cot_half (hMpos n) h2.le
  have hc : 1 ≤ cut2 η (yn n) := by
    unfold cut2; rw [cut_eq_one hη h1.le]; linarith [cut_nonneg η (2 * π - yn n)]
  have h4 : a * (M n)⁻¹ ≤ a * Real.cot (M n / 2) := by
    rw [← one_div]; exact mul_le_mul_of_nonneg_left hk ha.le
  have h5 : a * Real.cot (M n / 2) - m ≤ |gDrift a m (εn n) (yn n)| := by
    rw [hb]; exact le_abs_self _
  have h6 : 0 ≤ |gDrift a m (εn n) (yn n)| := abs_nonneg _
  have := mul_le_mul_of_nonneg_right hc h6
  linarith [le_abs_self m]

theorem cut2_reflect (η y : ℝ) : cut2 η (2 * π - y) = cut2 η y := by
  unfold cut2; rw [show 2 * π - (2 * π - y) = y by ring, add_comm]

theorem tendsto_atTop_of_ge (ha : 0 < a) {y η : ℝ} (hy : 2 * π ≤ y) (hη : 0 < η)
    {yn εn : ℕ → ℝ} (hyn : Tendsto yn atTop (𝓝 y)) (hε : Tendsto εn atTop (𝓝 0))
    (hεpos : ∀ n, 0 < εn n) :
    Tendsto (fun n => cut2 η (yn n) * |gDrift a m (εn n) (yn n)|) atTop atTop := by
  have hpi := pi_gt_two
  have h := tendsto_atTop_of_nonpos (m := -m) ha (y := 2 * π - y) (by linarith) hη
    (tendsto_const_nhds.sub hyn) hε hεpos
  refine h.congr' ?_
  have e3 : ∀ᶠ n in atTop, εn n < π := hε.eventually (gt_mem_nhds (by linarith))
  filter_upwards [e3] with n hn
  rw [cut2_reflect, gDrift_reflect hn.le, neg_neg, abs_neg]

/-! ### Consequences of a finite `liminf` -/

theorem liminf_eq_top_of_tendsto {u : ℕ → ℝ} (h : Tendsto u atTop atTop) :
    liminf (fun n => ENNReal.ofReal (u n)) atTop = ∞ :=
  (ENNReal.tendsto_ofReal_atTop.comp h).liminf_eq

/-- The integrand of the localized drift integral along `U_n`. -/
def gI (a m e x : ℝ) {Ω : Type*} (B : ℝ≥0 → Ω → ℝ) (η : ℝ) (n : ℕ) (ω : Ω) (r : ℝ) : ℝ :=
  cut2 η (U a m e x B n r.toNNReal ω) * |gDrift a m (eps a m e n) (U a m e x B n r.toNNReal ω)|

/-- The `liminf` of the localized drift integrals. -/
def Yv (a m e x : ℝ) {Ω : Type*} (B : ℝ≥0 → Ω → ℝ) (η : ℝ) (t : ℝ≥0) (ω : Ω) : ℝ≥0∞ :=
  liminf (fun n => ENNReal.ofReal (gJ a m (eps a m e n) e x η B t ω)) atTop

section Pathwise

variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {B : ℝ≥0 → Ω → ℝ} {e x : ℝ}

theorem continuous_gI (hBc : ∀ ω, Continuous (B · ω)) (ha : 0 < a) (η : ℝ) (n : ℕ) (ω : Ω) :
    Continuous (gI a m e x B η n ω) := by
  have hpi := pi_gt_two
  exact continuous_cut2_gProc hBc ha.le (eps_pos ha n)
    (by linarith [eps_le_pi (m := m) (e := e) ha n]) η ω

theorem gI_nonneg (η : ℝ) (n : ℕ) (ω : Ω) (r : ℝ) : 0 ≤ gI a m e x B η n ω r :=
  mul_nonneg (cut2_nonneg _ _) (abs_nonneg _)

theorem lintegral_gI (hBc : ∀ ω, Continuous (B · ω)) (ha : 0 < a) (η : ℝ) (n : ℕ) (ω : Ω)
    (t : ℝ≥0) :
    ∫⁻ r in Ioc 0 (t : ℝ), ENNReal.ofReal (gI a m e x B η n ω r)
      = ENNReal.ofReal (gJ a m (eps a m e n) e x η B t ω) := by
  have hc := continuous_gI (m := m) (e := e) (x := x) hBc ha η n ω
  have h1 : gJ a m (eps a m e n) e x η B t ω = ∫ r in Ioc 0 (t : ℝ), gI a m e x B η n ω r := by
    rw [gJ, intervalIntegral.integral_of_le t.coe_nonneg]; rfl
  rw [h1, ofReal_integral_eq_lintegral_ofReal ((hc.integrableOn_Icc).mono_set Ioc_subset_Icc_self)
      (ae_of_all _ fun r => gI_nonneg η n ω r)]

/-- **Fatou in time.** -/
theorem lintegral_liminf_gI_le (hBc : ∀ ω, Continuous (B · ω)) (ha : 0 < a) (η : ℝ) (ω : Ω)
    (t : ℝ≥0) :
    ∫⁻ r in Ioc 0 (t : ℝ), liminf (fun n => ENNReal.ofReal (gI a m e x B η n ω r)) atTop
      ≤ Yv a m e x B η t ω := by
  refine (lintegral_liminf_le fun n => (continuous_gI hBc ha η n ω).measurable.ennreal_ofReal
    ).trans (le_of_eq ?_)
  unfold Yv
  congr 1
  funext n
  exact lintegral_gI hBc ha η n ω t

theorem measurable_liminf_gI (hBc : ∀ ω, Continuous (B · ω)) (ha : 0 < a) (η : ℝ) (ω : Ω) :
    Measurable fun r => liminf (fun n => ENNReal.ofReal (gI a m e x B η n ω r)) atTop :=
  Measurable.liminf fun n => (continuous_gI hBc ha η n ω).measurable.ennreal_ofReal

theorem tendsto_gI_of_mem (hBc : ∀ ω, Continuous (B · ω)) (ha : 0 < a) {ω : Ω}
    (hω : Good a m e x B ω) (η : ℝ) {r : ℝ}
    (hr : gLim a m e x B r.toNNReal ω ∈ Ioo 0 (2 * π)) :
    Tendsto (fun n => gI a m e x B η n ω r) atTop
      (𝓝 (cut2 η (gLim a m e x B r.toNNReal ω) *
        |a * Real.cot (gLim a m e x B r.toNNReal ω / 2) - m|)) := by
  have hU := tendsto_U hBc ha hω r.toNNReal
  exact (((continuous_cut2 η).tendsto _).comp hU).mul
    ((tendsto_gDrift_of_mem hr hU (tendsto_eps ha)).abs)

theorem liminf_gI_eq_top (hBc : ∀ ω, Continuous (B · ω)) (ha : 0 < a) {ω : Ω}
    (hω : Good a m e x B ω) {η : ℝ} (hη : 0 < η) {r : ℝ}
    (hr : gLim a m e x B r.toNNReal ω ∉ Ioo 0 (2 * π)) :
    liminf (fun n => ENNReal.ofReal (gI a m e x B η n ω r)) atTop = ∞ := by
  have hU := tendsto_U hBc ha hω r.toNNReal
  rw [mem_Ioo, not_and_or, not_lt, not_lt] at hr
  rcases hr with h | h
  · exact liminf_eq_top_of_tendsto
      (tendsto_atTop_of_nonpos ha h hη hU (tendsto_eps ha) (eps_pos ha))
  · exact liminf_eq_top_of_tendsto
      (tendsto_atTop_of_ge ha h hη hU (tendsto_eps ha) (eps_pos ha))

theorem liminf_gI_eq (hBc : ∀ ω, Continuous (B · ω)) (ha : 0 < a) {ω : Ω}
    (hω : Good a m e x B ω) (η : ℝ) {r : ℝ}
    (hr : gLim a m e x B r.toNNReal ω ∈ Ioo 0 (2 * π)) :
    liminf (fun n => ENNReal.ofReal (gI a m e x B η n ω r)) atTop
      = ENNReal.ofReal (cut2 η (gLim a m e x B r.toNNReal ω) *
        |a * Real.cot (gLim a m e x B r.toNNReal ω / 2) - m|) :=
  ((ENNReal.continuous_ofReal.tendsto _).comp (tendsto_gI_of_mem hBc ha hω η hr)).liminf_eq

/-- A finite `liminf` forces zero occupation of the ends. -/
theorem ae_mem_Ioo_of_lt_top (hBc : ∀ ω, Continuous (B · ω)) (ha : 0 < a) {ω : Ω}
    (hω : Good a m e x B ω) {η : ℝ} (hη : 0 < η) {t : ℝ≥0} (hY : Yv a m e x B η t ω < ∞) :
    ∀ᵐ r ∂volume.restrict (Ioc 0 (t : ℝ)), gLim a m e x B r.toNNReal ω ∈ Ioo 0 (2 * π) := by
  have hfin := (lintegral_liminf_gI_le (m := m) (e := e) (x := x) hBc ha η ω t).trans_lt hY
  have hae := ae_lt_top (measurable_liminf_gI hBc ha η ω) hfin.ne
  filter_upwards [hae] with r hr
  by_contra h
  rw [liminf_gI_eq_top hBc ha hω hη h] at hr
  exact lt_irrefl _ hr

theorem lintegral_lt_top_of_lt_top (hBc : ∀ ω, Continuous (B · ω)) (ha : 0 < a) {ω : Ω}
    (hω : Good a m e x B ω) {η : ℝ} (hη : 0 < η) {t : ℝ≥0} (hY : Yv a m e x B η t ω < ∞) :
    ∫⁻ r in Ioc 0 (t : ℝ), ENNReal.ofReal (cut2 η (gLim a m e x B r.toNNReal ω) *
        |a * Real.cot (gLim a m e x B r.toNNReal ω / 2) - m|) < ∞ := by
  have hfin := (lintegral_liminf_gI_le (m := m) (e := e) (x := x) hBc ha η ω t).trans_lt hY
  refine lt_of_eq_of_lt (lintegral_congr_ae ?_) hfin
  filter_upwards [ae_mem_Ioo_of_lt_top hBc ha hω hη hY] with r hr
  exact (liminf_gI_eq hBc ha hω η hr).symm

end Pathwise

end IGBlueprint.Lib.GapFatou
