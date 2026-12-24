import IGBlueprint.Lib.N78_MsaLog
import IGBlueprint.Lib.N80_1GreenDisk
import InteractingSLE.Foundations.Harmonic.HarmonicMeasure

/-!
# Node 78.1, the Markov step: a harmonic function near a point outside an attached set

`trap_fun`: in the part of a ball around `p ∉ U` which is in the attached set `U` there is a harmonic function with values in `[0, 1]`, which tends to `1` at
the points of the circle in `U` and is at most `2 / log (ρ / |w - p|)`. It is the harmonic measure of a set `E` of the real line at `i (log ρ - l w)`, `l` the
logarithm of `w - p`; two points of `E` do not differ by whole turns, so the length of `E` is at most `2 π`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology Metric
open scoped Real ENNReal

namespace IGBlueprint.Lib.N78_Mse

open IGBlueprint IGBlueprint.E3 IGBlueprint.Lib
open InteractingSLE InteractingSLE.PrimeEnd

/-- A set with no two points a whole turn apart has length at most `2 π`. -/
theorem turn_length {E : Set ℝ} (hE : MeasurableSet E) (h : ∀ t ∈ E, ∀ k : ℤ, t + k * (2 * π) ∈ E → k = 0) : volume E ≤ ENNReal.ofReal (2 * π) := by
  have hT : (0 : ℝ) < 2 * π := by positivity
  have hf := isAddFundamentalDomain_Ioc hT 0
  refine (hf.measure_le_of_pairwise_disjoint hE.nullMeasurableSet ?_).trans (by rw [zero_add, Real.volume_Ioc, sub_zero])
  intro a b hab
  refine Disjoint.aedisjoint (disjoint_left.2 ?_)
  rintro x ⟨hx, -⟩ ⟨hx', -⟩
  obtain ⟨m, hm⟩ := AddSubgroup.mem_zmultiples_iff.1 a.2
  obtain ⟨n, hn⟩ := AddSubgroup.mem_zmultiples_iff.1 b.2
  obtain ⟨s, hs, e1⟩ := hx
  obtain ⟨t, ht, e2⟩ := hx'
  have e1' : (a : ℝ) + s = x := e1
  have e2' : (b : ℝ) + t = x := e2
  rw [zsmul_eq_mul] at hm hn
  have h3 := h s hs (m - n) (by
    have : s + ((m - n : ℤ) : ℝ) * (2 * π) = t := by push_cast; linarith
    rw [this]; exact ht)
  exact hab (Subtype.ext (by rw [← hm, ← hn, sub_eq_zero.1 h3]))

/-- Harmonic measure of a set of bounded length. -/
theorem meas_le {E : Set ℝ} (hE : MeasurableSet E) (h : volume E ≤ ENNReal.ofReal (2 * π)) {z : ℂ} (hz : 0 < z.im) : (harmonicMeasureH z E).toReal ≤ 2 / z.im := by
  refine ENNReal.toReal_le_of_le_ofReal (by positivity) ?_
  have h1 : harmonicMeasureH z E ≤ ENNReal.ofReal (1 / (π * z.im)) * volume E := by
    have h2 : ∀ x : ℝ, poissonKernelH z x ≤ 1 / (π * z.im) := fun x => by
      have h3 : z.im ^ 2 ≤ ‖z - x‖ ^ 2 := by
        have h4 := Complex.abs_im_le_norm (z - x)
        rw [Complex.sub_im, Complex.ofReal_im, sub_zero, abs_of_pos hz] at h4
        exact pow_le_pow_left₀ hz.le h4 2
      have h5 : 0 < ‖z - x‖ ^ 2 := lt_of_lt_of_le (by positivity) h3
      unfold poissonKernelH
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      nlinarith [Real.pi_pos]
    unfold harmonicMeasureH
    rw [withDensity_apply _ hE]
    refine (lintegral_mono fun x => ENNReal.ofReal_le_ofReal (h2 x)).trans (le_of_eq ?_)
    rw [lintegral_const, Measure.restrict_apply_univ]
  refine h1.trans ((mul_le_mul_right h _).trans ?_)
  rw [← ENNReal.ofReal_mul (by positivity)]
  refine ENNReal.ofReal_le_ofReal (le_of_eq ?_)
  have := Real.pi_pos
  field_simp

/-- **The harmonic function near `p`.** -/
theorem trap_fun {U : Set ℂ} (ho : IsOpen U) (ha : Att U) {p : ℂ} (hp : p ∉ U) {ρ : ℝ} (hρ : 0 < ρ) :
    ∃ f : ℂ → ℝ, InnerProductSpace.HarmonicOnNhd f (U ∩ ball p ρ) ∧ (∀ w ∈ U ∩ ball p ρ, 0 ≤ f w ∧ f w ≤ 2 / Real.log (ρ / ‖w - p‖)) ∧
      ∀ y ∈ U, ‖y - p‖ = ρ → Tendsto f (𝓝[U ∩ ball p ρ] y) (𝓝 1) := by
  obtain ⟨l, la, le⟩ := attached_log ho ha hp
  have hre : ∀ w ∈ U, (l w).re = Real.log ‖w - p‖ := fun w hw => by
    rw [← le w hw, Complex.norm_exp, Real.log_exp]
  let ξ : ℂ → ℂ := fun w => Complex.I * ((Real.log ρ : ℝ) : ℂ) - Complex.I * l w
  have ξre : ∀ w, (ξ w).re = (l w).im := fun w => by simp [ξ]
  have ξim : ∀ w, (ξ w).im = Real.log ρ - (l w).re := fun w => by simp [ξ]
  have ξa : ∀ w ∈ U, AnalyticAt ℂ ξ w := fun w hw => analyticAt_const.sub (analyticAt_const.mul (la w hw))
  have hn0 : ∀ w ∈ U, 0 < ‖w - p‖ := fun w hw => norm_pos_iff.2 (sub_ne_zero.2 fun e => hp (e ▸ hw))
  have ξlog : ∀ w ∈ U, (ξ w).im = Real.log (ρ / ‖w - p‖) := fun w hw => by
    rw [ξim, hre w hw, Real.log_div hρ.ne' (hn0 w hw).ne']
  have ξpos : ∀ w ∈ U ∩ ball p ρ, 0 < (ξ w).im := fun w hw => by
    rw [ξlog w hw.1]
    refine Real.log_pos ((one_lt_div (hn0 w hw.1)).2 ?_)
    rw [← dist_eq_norm]; exact hw.2
  let c : ℝ → ℂ := fun t => p + ρ * Complex.exp (t * Complex.I)
  have cc : Continuous c := by fun_prop
  let E : Set ℝ := {t | c t ∈ U ∧ (l (c t)).im = t}
  -- the logarithm at a point of the circle
  have lc : ∀ t, c t ∈ U → ∃ k : ℤ, (l (c t)).im = t + k * (2 * π) := fun t ht => by
    have h1 : Complex.exp (l (c t)) = Complex.exp ((Real.log ρ : ℝ) + t * Complex.I) := by
      rw [le _ ht, Complex.exp_add, ← Complex.ofReal_exp, Real.exp_log hρ]
      simp [c]
    obtain ⟨k, hk⟩ := Complex.exp_eq_exp_iff_exists_int.1 h1
    refine ⟨k, ?_⟩
    have h2 := congrArg Complex.im hk
    simpa using h2
  have hEo : IsOpen E := by
    refine isOpen_iff_mem_nhds.2 fun t ⟨h1, h2⟩ => ?_
    have c1 : ContinuousAt (fun s => (l (c s)).im - s) t :=
      (Complex.continuous_im.continuousAt.comp (ContinuousAt.comp (la _ h1).continuousAt cc.continuousAt)).sub continuousAt_id
    have c2 : ∀ᶠ s in 𝓝 t, |(l (c s)).im - s| < 1 := by
      have := c1.abs.eventually_lt_const (u := 1) (by show |(l (c t)).im - t| < 1; rw [h2, sub_self, abs_zero]; exact one_pos)
      exact this
    filter_upwards [c2, cc.continuousAt.eventually_mem (ho.mem_nhds h1)] with s h3 h4
    obtain ⟨k, hk⟩ := lc s h4
    refine ⟨h4, ?_⟩
    have h5 : k = 0 := by
      by_contra hne
      have h6 : (1 : ℝ) ≤ |(k : ℝ)| := by exact_mod_cast Int.one_le_abs hne
      rw [hk, add_sub_cancel_left, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2 * π)] at h3
      nlinarith [Real.pi_gt_three]
    rw [hk, h5]; simp
  have hEl : volume E ≤ ENNReal.ofReal (2 * π) := by
    refine turn_length hEo.measurableSet fun t ht k hk => ?_
    have e : c (t + k * (2 * π)) = c t := by
      show p + ρ * Complex.exp (((t + k * (2 * π) : ℝ) : ℂ) * Complex.I) = p + ρ * Complex.exp (t * Complex.I)
      have : ((t + k * (2 * π) : ℝ) : ℂ) * Complex.I = t * Complex.I + k * (2 * π * Complex.I) := by push_cast; ring
      rw [this, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]
    have h1 : (l (c (t + k * (2 * π)))).im = t + k * (2 * π) := hk.2
    rw [e, ht.2] at h1
    have h2 : (k : ℝ) * (2 * π) = 0 := by linarith
    have h3 := (mul_eq_zero.1 h2).resolve_right (by positivity)
    exact_mod_cast h3
  refine ⟨fun w => (harmonicMeasureH (ξ w) E).toReal, fun w hw => ?_, fun w hw => ⟨ENNReal.toReal_nonneg, ?_⟩, fun y hy hyρ => ?_⟩
  · exact N80GreenDisk.harmonicAt_comp (u := fun z => (harmonicMeasureH z E).toReal) (harmonicOnNhd_harmonicMeasureH hEo.measurableSet _ (ξpos w hw))
      (ξa w hw.1)
  · have := meas_le hEo.measurableSet hEl (ξpos w hw)
    rwa [ξlog w hw.1] at this
  · set t := (l y).im with ht
    have hct : c t = y := by
      show p + ρ * Complex.exp (t * Complex.I) = y
      have h1 : (l y) = (Real.log ρ : ℝ) + t * Complex.I := by
        apply Complex.ext
        · rw [hre y hy, hyρ]; simp
        · simp [ht]
      have h2 := le y hy
      rw [h1, Complex.exp_add, ← Complex.ofReal_exp, Real.exp_log hρ] at h2
      rw [h2]; ring
    have htE : t ∈ E := ⟨by rw [hct]; exact hy, by rw [hct]⟩
    have hyξ : ξ y = (t : ℂ) := by
      apply Complex.ext
      · rw [ξre]; simp [ht]
      · rw [ξlog y hy, hyρ, div_self hρ.ne', Real.log_one]; simp
    let S' : Set (OnePoint ℝ) := (((↑) : ℝ → OnePoint ℝ) '' E)ᶜ
    have hS' : IsClosed S' := (OnePoint.isOpenEmbedding_coe.isOpenMap E hEo).isClosed_compl
    have hpre : ((↑) : ℝ → OnePoint ℝ) ⁻¹' S' = Eᶜ := by
      show (((↑) : ℝ → OnePoint ℝ) ⁻¹' (((↑) : ℝ → OnePoint ℝ) '' E))ᶜ = Eᶜ
      rw [preimage_image_eq _ OnePoint.coe_injective]
    have hlim := tendsto_harmonicMeasureH_approachH hS' (t := ((t : ℝ) : OnePoint ℝ)) fun h => h ⟨t, htE, rfl⟩
    rw [hpre, approachH_coe] at hlim
    have hξ : Tendsto ξ (𝓝[U ∩ ball p ρ] y) (𝓝[H] (t : ℂ)) := by
      refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
      · rw [← hyξ]; exact (ξa y hy).continuousAt.continuousWithinAt
      · filter_upwards [self_mem_nhdsWithin] with w hw using ξpos w hw
    have h3 := (hlim.comp hξ).const_sub 1
    rw [sub_zero] at h3
    refine h3.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with w hw
    have hP := isProbabilityMeasure_harmonicMeasureH (z := ξ w) (ξpos w hw)
    show 1 - (harmonicMeasureH (ξ w) Eᶜ).toReal = _
    have h4 := prob_compl_eq_one_sub (μ := harmonicMeasureH (ξ w)) hEo.measurableSet
    rw [h4, ENNReal.toReal_sub_of_le prob_le_one ENNReal.one_ne_top, ENNReal.toReal_one]
    ring

end IGBlueprint.Lib.N78_Mse
