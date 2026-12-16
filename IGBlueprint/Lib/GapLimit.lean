import IGBlueprint.Lib.GapEst

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real

/-! # Convergence of the regularized radial gap processes

With `ε_n = gLvl / 2ⁿ` and `U_n = gProc a m ε_n e x B`, the antitone drift gives
`|U_n - U_{n+1}| ≤ J_{ε_n}(U_{n+1})` pathwise (`abs_gProc_sub_le`), and the occupation estimate
makes these bounds summable in expectation, hence almost surely (`ae_summable`). On that event
`U_n` converges locally uniformly to the continuous path `gLim` (`tendsto_gLim`,
`continuous_gLim`). -/

namespace IGBlueprint.Lib.GapLimit

open InteractingSLE.Bessel IGBlueprint.Lib.GapPath IGBlueprint.Lib.GapTest
  IGBlueprint.Lib.GapEst

variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω} {B : ℝ≥0 → Ω → ℝ}
variable {a m e x : ℝ}

/-! ### The drift difference -/

theorem gDrift_clampE {ε ε' : ℝ} (hε' : ε' ≤ ε) (hεπ : ε ≤ π) (y : ℝ) :
    gDrift a m ε y = gDrift a m ε' (clampE ε y) := by
  have hm := clampE_mem hεπ y
  rw [gDrift, gDrift, clampE_of_mem (show clampE ε y ∈ Icc ε' (2 * π - ε') from
    ⟨hε'.trans hm.1, by linarith [hm.2]⟩)]

theorem abs_m_le {p ε : ℝ} (ha : 0 < a) (hε : 0 < ε) (hεL : ε ≤ lvl a m p) :
    |m| ≤ a * Real.cot (ε / 2) := by
  have h1 := two_abs_lt (p := p) ha hε hεL
  have h2 := inv_le_cot_half hε (hεL.trans (lvl_le_pi_div_two a m p))
  have h3 : a / ε ≤ a * Real.cot (ε / 2) := by
    rw [div_eq_mul_one_div]; exact mul_le_mul_of_nonneg_left h2 ha.le
  linarith [abs_nonneg m]

theorem abs_gDrift_sub_le (ha : 0 < a) {ε ε' : ℝ} (hε' : 0 < ε') (hεε : ε' ≤ ε)
    (hεπ : ε ≤ π / 2) (hm : |m| ≤ a * Real.cot (ε / 2)) (y : ℝ) :
    |gDrift a m ε y - gDrift a m ε' y| ≤ cut2 ε y * |gDrift a m ε' y| := by
  have hε0 : 0 < ε := hε'.trans_le hεε
  have hpi := pi_gt_two
  have hanti := antitone_gDrift (m := m) ha.le hε' (by linarith : ε' ≤ π)
  have hc := gDrift_clampE (a := a) (m := m) hεε (by linarith) y
  have hcut0 := cut2_nonneg ε y
  by_cases h1 : y < ε
  · have hcl : clampE ε y = ε := by
      unfold clampE; rw [max_eq_left]; exact (min_le_left _ _).trans h1.le
    have hb : gDrift a m ε' ε = a * Real.cot (ε / 2) - m := gDrift_of_mem ⟨hεε, by linarith⟩
    have hmon : gDrift a m ε' ε ≤ gDrift a m ε' y := hanti h1.le
    have hpos : 0 ≤ gDrift a m ε' ε := by rw [hb]; linarith [le_abs_self m]
    have hcut : 1 ≤ cut2 ε y := by
      unfold cut2; rw [cut_eq_one hε0 h1.le]; linarith [cut_nonneg ε (2 * π - y)]
    rw [hc, hcl, abs_sub_comm, abs_of_nonneg (by linarith), abs_of_nonneg (by linarith)]
    have := mul_le_mul_of_nonneg_right hcut (by linarith : 0 ≤ gDrift a m ε' y)
    linarith
  · by_cases h2 : 2 * π - ε < y
    · have hcl : clampE ε y = 2 * π - ε := by
        unfold clampE; rw [min_eq_right h2.le, max_eq_right (by linarith)]
      have hb : gDrift a m ε' (2 * π - ε) = -(a * Real.cot (ε / 2)) - m := by
        rw [gDrift_of_mem ⟨by linarith, by linarith⟩, cot_half_two_pi_sub]; ring
      have hmon : gDrift a m ε' y ≤ gDrift a m ε' (2 * π - ε) := hanti h2.le
      have hneg : gDrift a m ε' (2 * π - ε) ≤ 0 := by rw [hb]; linarith [neg_abs_le m]
      have hcut : 1 ≤ cut2 ε y := by
        unfold cut2; rw [cut_eq_one hε0 (by linarith : 2 * π - y ≤ ε)]
        linarith [cut_nonneg ε y]
      rw [hc, hcl, abs_of_nonneg (by linarith), abs_of_nonpos (by linarith)]
      have := mul_le_mul_of_nonneg_right hcut (by linarith : 0 ≤ -gDrift a m ε' y)
      linarith
    · push_neg at h1 h2
      rw [hc, clampE_of_mem ⟨h1, h2⟩, sub_self, abs_zero]
      exact mul_nonneg hcut0 (abs_nonneg _)

/-! ### The pathwise difference bound -/

theorem abs_gProc_sub_le (hBc : ∀ ω, Continuous (B · ω)) (ha : 0 < a) {ε ε' : ℝ}
    (hε' : 0 < ε') (hεε : ε' ≤ ε) (hεπ : ε ≤ π / 2) (hm : |m| ≤ a * Real.cot (ε / 2))
    (t : ℝ≥0) (ω : Ω) :
    |gProc a m ε e x B t ω - gProc a m ε' e x B t ω| ≤ gJ a m ε' e x ε B t ω := by
  have hε0 : 0 < ε := hε'.trans_le hεε
  have hpi := pi_gt_two
  have hw : Continuous (fun s => e * realPath B ω s) :=
    continuous_const.mul (continuous_realPath hBc ω)
  have hb1 := admissible_gDrift (m := m) ha.le hε0 (by linarith : ε < π)
  have hb2 := admissible_gDrift (m := m) ha.le hε' (by linarith : ε' < π)
  have hc2 := continuousOn_pathSol (x := x) hb2 hw t.coe_nonneg
  have key := abs_sub_le_of_antitone (x := x) (w := fun s => e * realPath B ω s)
    (antitone_gDrift ha.le hε0 (by linarith)) (continuous_gDrift ha.le hε0 (by linarith))
    (continuous_gDrift ha.le hε' (by linarith)) (T := t)
    (continuousOn_pathSol hb1 hw t.coe_nonneg) hc2
    (fun s hs => pathSol_eq hb1 hw hs.1) (fun s hs => pathSol_eq hb2 hw hs.1) t
    ⟨t.coe_nonneg, le_rfl⟩
  refine key.trans ?_
  rw [gJ]
  refine intervalIntegral.integral_mono_on t.coe_nonneg ?_ ?_ fun s hs => ?_
  · exact ((((continuous_gDrift (m := m) ha.le hε0 (by linarith)).comp_continuousOn hc2).sub
      ((continuous_gDrift (m := m) ha.le hε' (by linarith)).comp_continuousOn hc2)).abs
      ).intervalIntegrable_of_Icc t.coe_nonneg
  · exact (continuous_cut2_gProc hBc ha.le hε' (by linarith) ε ω).intervalIntegrable 0 t
  · rw [gProc_eq_pathSol ω s hs.1]
    exact abs_gDrift_sub_le ha hε' hεε hεπ hm _

theorem gJ_mono (hBc : ∀ ω, Continuous (B · ω)) (ha : 0 ≤ a) {ε : ℝ} (hε : 0 < ε)
    (hεπ : ε < π) (η : ℝ) {s t : ℝ≥0} (hst : s ≤ t) (ω : Ω) :
    gJ a m ε e x η B s ω ≤ gJ a m ε e x η B t ω :=
  intervalIntegral.integral_mono_interval le_rfl s.coe_nonneg hst
    (ae_of_all _ fun r => by
      simp only [Pi.zero_apply]; exact mul_nonneg (cut2_nonneg _ _) (abs_nonneg _))
    ((continuous_cut2_gProc hBc ha hε hεπ η ω).intervalIntegrable 0 t)

/-! ### The sequence of levels -/

/-- `ε_n = gLvl / 2ⁿ`. -/
def eps (a m e : ℝ) (n : ℕ) : ℝ := gLvl a m e / 2 ^ n

theorem eps_pos (ha : 0 < a) (n : ℕ) : 0 < eps a m e n := by
  have := gLvl_pos (m := m) (e := e) ha; unfold eps; positivity

theorem eps_le (ha : 0 < a) (n : ℕ) : eps a m e n ≤ gLvl a m e := by
  have := gLvl_pos (m := m) (e := e) ha
  unfold eps
  exact div_le_self this.le (one_le_pow₀ (by norm_num))

theorem eps_succ (n : ℕ) : eps a m e (n + 1) = eps a m e n / 2 := by
  unfold eps; rw [pow_succ]; ring

theorem eps_succ_le (ha : 0 < a) (n : ℕ) : eps a m e (n + 1) ≤ eps a m e n := by
  rw [eps_succ]; linarith [eps_pos (m := m) (e := e) ha n]

theorem eps_anti (ha : 0 < a) : Antitone (eps a m e) :=
  antitone_nat_of_succ_le (eps_succ_le ha)

theorem eps_le_pi (ha : 0 < a) (n : ℕ) : eps a m e n ≤ π / 4 :=
  (eps_le ha n).trans (gLvl_le_pi a m e)

theorem tendsto_eps (ha : 0 < a) : Tendsto (eps a m e) atTop (𝓝 0) := by
  unfold eps
  have h := (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 2)
    (by norm_num : (1 / 2 : ℝ) < 1)).const_mul (gLvl a m e)
  rw [mul_zero] at h
  refine h.congr fun n => ?_
  rw [one_div_pow]; ring

theorem abs_m_le_eps (ha : 0 < a) (n : ℕ) : |m| ≤ a * Real.cot (eps a m e n / 2) :=
  abs_m_le (p := gExp a e) ha (eps_pos ha n)
    ((eps_le ha n).trans (by linarith [two_gLvl_le a m e, gLvl_pos (m := m) (e := e) ha]))

/-- The processes `U_n`. -/
def U (a m e x : ℝ) (B : ℝ≥0 → Ω → ℝ) (n : ℕ) : ℝ≥0 → Ω → ℝ := gProc a m (eps a m e n) e x B

/-- The bound `J_n = J_{ε_n}(U_{n+1})` of `|U_n - U_{n+1}|`. -/
def Jd (a m e x : ℝ) (B : ℝ≥0 → Ω → ℝ) (n : ℕ) (t : ℝ≥0) (ω : Ω) : ℝ :=
  gJ a m (eps a m e (n + 1)) e x (eps a m e n) B t ω

theorem abs_U_sub_le (hBc : ∀ ω, Continuous (B · ω)) (ha : 0 < a) (n : ℕ) {s t : ℝ≥0}
    (hst : s ≤ t) (ω : Ω) :
    |U a m e x B (n + 1) s ω - U a m e x B n s ω| ≤ Jd a m e x B n t ω := by
  have hpi := pi_gt_two
  rw [abs_sub_comm]
  refine (abs_gProc_sub_le hBc ha (eps_pos ha (n + 1)) (eps_succ_le ha n)
    (by linarith [eps_le_pi (m := m) (e := e) ha n]) (abs_m_le_eps ha n) s ω).trans ?_
  exact gJ_mono hBc ha.le (eps_pos ha (n + 1)) (by linarith [eps_le_pi (m := m) (e := e) ha (n + 1)])
    _ hst ω

/-! ### Almost sure summability -/

theorem summable_bound (ha : 0 < a) :
    Summable fun n => (2 * eps a m e n) ^ (1 - gExp a e) := by
  set p := gExp a e
  have hp1 := gExp_lt_one (e := e) ha
  have hL := gLvl_pos (m := m) (e := e) ha
  set r : ℝ := (1 / 2 : ℝ) ^ (1 - p) with hr
  have hr0 : 0 ≤ r := Real.rpow_nonneg (by norm_num) _
  have hr1 : r < 1 := Real.rpow_lt_one (by norm_num) (by norm_num) (by linarith)
  have heq : ∀ n : ℕ, (2 * eps a m e n) ^ (1 - p) = (2 * gLvl a m e) ^ (1 - p) * r ^ n := by
    intro n
    have h1 : 2 * eps a m e n = (2 * gLvl a m e) * (1 / 2) ^ n := by
      unfold eps; rw [one_div_pow]; ring
    rw [h1, Real.mul_rpow (by positivity) (by positivity), hr, ← Real.rpow_natCast,
      ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num), ← Real.rpow_mul (by norm_num),
      mul_comm (n : ℝ)]
  simp_rw [heq]
  exact (summable_geometric_of_lt_one hr0 hr1).mul_left _

theorem integral_Jd_le (hB : IsPreBrownianReal B P) (hBc : ∀ ω, Continuous (B · ω))
    (hBm : ∀ r, Measurable (B r)) (ha : 0 < a) (hx : x ∈ Icc 0 (2 * π)) (n : ℕ) (t : ℝ≥0) :
    ∫ ω, Jd a m e x B n t ω ∂P
      ≤ 48 / gExp a e * (2 * eps a m e n) ^ (1 - gExp a e) * gR P B a m e x t :=
  integral_gJ_le hB hBc hBm ha hx (eps_pos ha (n + 1)) (eps_succ_le ha n) (eps_le ha n) t

theorem Jd_nonneg (n : ℕ) (t : ℝ≥0) (ω : Ω) : 0 ≤ Jd a m e x B n t ω := gJ_nonneg _ t ω

theorem Jd_measurable (hBm : ∀ r, Measurable (B r)) (hBc : ∀ ω, Continuous (B · ω))
    (ha : 0 < a) (n : ℕ) (t : ℝ≥0) : Measurable (Jd a m e x B n t) := by
  have hpi := pi_gt_two
  exact gJ_measurable hBm hBc ha.le (eps_pos ha (n + 1))
    (by linarith [eps_le_pi (m := m) (e := e) ha (n + 1)]) _ t

/-- Nonnegative functions with summable expectations are almost surely summable. -/
theorem ae_summable_of_integral {f : ℕ → Ω → ℝ} [IsFiniteMeasure P]
    (hm : ∀ n, Measurable (f n)) (h0 : ∀ n ω, 0 ≤ f n ω) {c : ℕ → ℝ} (hc : Summable c)
    (hle : ∀ n, ∫ ω, f n ω ∂P ≤ c n) (hint : ∀ n, Integrable (f n) P) :
    ∀ᵐ ω ∂P, Summable fun n => f n ω := by
  have hc0 : ∀ n, 0 ≤ c n := fun n => (integral_nonneg (h0 n)).trans (hle n)
  have hlin : ∫⁻ ω, ∑' n, ENNReal.ofReal (f n ω) ∂P ≠ ∞ := by
    rw [lintegral_tsum fun n => (hm n).ennreal_ofReal.aemeasurable]
    refine ne_top_of_le_ne_top (ENNReal.ofReal_ne_top (r := ∑' n, c n)) ?_
    rw [ENNReal.ofReal_tsum_of_nonneg hc0 hc]
    refine ENNReal.tsum_le_tsum fun n => ?_
    rw [← ofReal_integral_eq_lintegral_ofReal (hint n) (ae_of_all _ (h0 n))]
    exact ENNReal.ofReal_le_ofReal (hle n)
  have hae := ae_lt_top (Measurable.ennreal_tsum fun n => (hm n).ennreal_ofReal) hlin
  filter_upwards [hae] with ω hω
  have h1 : (∑' n, ((f n ω).toNNReal : ℝ≥0∞)) ≠ ∞ := hω.ne
  have h2 := ENNReal.tsum_coe_ne_top_iff_summable.1 h1
  have h3 := NNReal.summable_coe.2 h2
  refine h3.congr fun n => ?_
  exact Real.coe_toNNReal _ (h0 n ω)

theorem ae_summable (hB : IsPreBrownianReal B P) (hBc : ∀ ω, Continuous (B · ω))
    (hBm : ∀ r, Measurable (B r)) (ha : 0 < a) (hx : x ∈ Icc 0 (2 * π)) :
    ∀ᵐ ω ∂P, ∀ N : ℕ, Summable fun n => Jd a m e x B n (N : ℝ≥0) ω := by
  have : IsProbabilityMeasure P := hB.isGaussianProcess.isProbabilityMeasure
  have hpi := pi_gt_two
  rw [ae_all_iff]
  intro N
  refine ae_summable_of_integral (fun n => Jd_measurable hBm hBc ha n _)
    (fun n ω => Jd_nonneg n _ ω) ((summable_bound (m := m) ha).mul_left (48 / gExp a e) |>.mul_right
      (gR P B a m e x N)) (fun n => integral_Jd_le hB hBc hBm ha hx n _) (fun n => ?_)
  exact integrable_gJ hBm hBc ha.le (eps_pos ha (n + 1))
    (by linarith [eps_le_pi (m := m) (e := e) ha (n + 1)]) _ _

/-! ### The limit path -/

/-- The limit `X = limsup U_n`. -/
def gLim (a m e x : ℝ) (B : ℝ≥0 → Ω → ℝ) (t : ℝ≥0) (ω : Ω) : ℝ :=
  limsup (fun n => U a m e x B n t ω) atTop

/-- The good event: summability of the bounds on every `[0, N]`. -/
def Good (a m e x : ℝ) (B : ℝ≥0 → Ω → ℝ) (ω : Ω) : Prop :=
  ∀ N : ℕ, Summable fun n => Jd a m e x B n (N : ℝ≥0) ω

theorem exists_nat_gt' (t : ℝ≥0) : ∃ N : ℕ, t < (N : ℝ≥0) := exists_nat_gt t

theorem summable_diff (hBc : ∀ ω, Continuous (B · ω)) (ha : 0 < a) {ω : Ω}
    (hω : Good a m e x B ω) {N : ℕ} {t : ℝ≥0} (ht : t ≤ N) :
    Summable fun n => U a m e x B (n + 1) t ω - U a m e x B n t ω :=
  Summable.of_norm_bounded (hω N) fun n => by
    rw [Real.norm_eq_abs]; exact abs_U_sub_le hBc ha n ht ω

theorem tendsto_U (hBc : ∀ ω, Continuous (B · ω)) (ha : 0 < a) {ω : Ω}
    (hω : Good a m e x B ω) (t : ℝ≥0) :
    Tendsto (fun n => U a m e x B n t ω) atTop (𝓝 (gLim a m e x B t ω)) := by
  obtain ⟨N, hN⟩ := exists_nat_gt' t
  have hs := summable_diff hBc ha hω hN.le
  have h1 := hs.hasSum.tendsto_sum_nat
  have h2 : Tendsto (fun n => U a m e x B n t ω) atTop
      (𝓝 (U a m e x B 0 t ω + ∑' n, (U a m e x B (n + 1) t ω - U a m e x B n t ω))) := by
    refine (tendsto_const_nhds.add h1).congr fun n => ?_
    rw [Finset.sum_range_sub (fun k => U a m e x B k t ω)]
    ring
  rw [gLim, h2.limsup_eq]
  exact h2

theorem continuous_gLim (hBc : ∀ ω, Continuous (B · ω)) (ha : 0 < a) {ω : Ω}
    (hω : Good a m e x B ω) : Continuous (gLim a m e x B · ω) := by
  have hpi := pi_gt_two
  have hUc : ∀ n, Continuous (U a m e x B n · ω) := fun n =>
    continuous_gProc hBc ha.le (eps_pos ha n) (by linarith [eps_le_pi (m := m) (e := e) ha n]) ω
  rw [continuous_iff_continuousAt]
  intro s
  obtain ⟨N, hN⟩ := exists_nat_gt' s
  set F : ℝ≥0 → ℝ := fun r => U a m e x B 0 (min r N) ω +
    ∑' n, (U a m e x B (n + 1) (min r N) ω - U a m e x B n (min r N) ω)
  have hF : Continuous F := by
    refine ((hUc 0).comp (continuous_id.min continuous_const)).add ?_
    refine continuous_tsum (fun n => ((hUc (n + 1)).comp (continuous_id.min continuous_const)).sub
      ((hUc n).comp (continuous_id.min continuous_const))) (hω N) fun n r => ?_
    rw [Real.norm_eq_abs]
    exact abs_U_sub_le hBc ha n (min_le_right _ _) ω
  have hEq : ∀ r : ℝ≥0, r ≤ N → gLim a m e x B r ω = F r := by
    intro r hr
    have h := tendsto_U hBc ha hω r
    have hs := summable_diff hBc ha hω hr
    have h2 : Tendsto (fun n => U a m e x B n r ω) atTop (𝓝 (F r)) := by
      simp only [F, min_eq_left hr]
      refine (tendsto_const_nhds.add hs.hasSum.tendsto_sum_nat).congr fun n => ?_
      rw [Finset.sum_range_sub (fun k => U a m e x B k r ω)]
      ring
    exact tendsto_nhds_unique h h2
  have hev : (gLim a m e x B · ω) =ᶠ[𝓝 s] F :=
    (eventually_lt_nhds hN).mono fun r hr => hEq r hr.le
  exact (hF.continuousAt).congr hev.symm

theorem gLim_measurable (𝓕 : Filtration ℝ≥0 mΩ) (hBad : ∀ t, Measurable[𝓕 t] (B t))
    (hBc : ∀ ω, Continuous (B · ω)) (ha : 0 < a) (t : ℝ≥0) :
    Measurable[𝓕 t] (gLim a m e x B t) := by
  have hpi := pi_gt_two
  exact Measurable.limsup fun n => gProc_measurable 𝓕 hBad hBc ha.le (eps_pos ha n)
    (by linarith [eps_le_pi (m := m) (e := e) ha n]) t

end IGBlueprint.Lib.GapLimit
