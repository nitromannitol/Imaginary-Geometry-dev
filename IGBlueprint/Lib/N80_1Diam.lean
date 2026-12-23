import Mathlib

/-!
80.1, the diameter bound. A continuum of diameter `d` in the unit disk carries a probability measure whose
Green energy for the disk is at most `log (8/d)`: lift the arcsine measure along a diameter. So a continuum
whose least Green energy is `s` has diameter at most `8 * exp (-s)`.
-/

set_option autoImplicit false

open MeasureTheory Set Real Filter
open scoped ENNReal ComplexConjugate Topology

namespace IGBlueprint.Lib.N80Diam

/-- Green energy of a measure for the unit disk, the diagonal counted as infinite. -/
noncomputable def diskEnergy (ν : Measure ℂ) : ℝ≥0∞ :=
  ∫⁻ z, ∫⁻ w, if z = w then ⊤ else
    ENNReal.ofReal (Real.log (‖1 - z * conj w‖ / ‖z - w‖)) ∂ν ∂ν

theorem log_sin_periodic : Function.Periodic (fun t => Real.log (Real.sin t)) π := fun t => by
  simp [Real.sin_add_pi, Real.log_neg_eq_log]

theorem integrable_log_sin_half (φ a b : ℝ) :
    IntervalIntegrable (fun θ => Real.log (Real.sin ((θ + φ) / 2))) volume a b := by
  have h : AnalyticOnNhd ℝ (fun θ => Real.sin ((θ + φ) / 2)) (uIcc a b) := fun x _ => by
    have h1 : AnalyticAt ℝ (fun θ : ℝ => (θ + φ) / 2) x := by
      simp only [div_eq_mul_inv]
      fun_prop
    exact AnalyticAt.comp (g := Real.sin) (f := fun θ => (θ + φ) / 2) (analyticOnNhd_sin _ (mem_univ _)) h1
  exact h.meromorphicOn.intervalIntegrable_log

/-- The integral of the two logarithms over a half turn does not depend on the other angle. -/
theorem integral_two_log_sin (φ : ℝ) :
    ∫ θ in (0 : ℝ)..π, (Real.log (Real.sin ((θ + φ) / 2)) + Real.log (Real.sin ((θ - φ) / 2)))
      = -(2 * π * Real.log 2) := by
  set L : ℝ → ℝ := fun t => Real.log (Real.sin t) with hL
  have hint : ∀ a b : ℝ, IntervalIntegrable L volume a b := fun a b => intervalIntegrable_log_sin
  have h1 : ∫ θ in (0 : ℝ)..π, L ((θ + φ) / 2) = 2 * ∫ t in (φ / 2)..((π + φ) / 2), L t := by
    have := intervalIntegral.integral_comp_add_div (a := 0) (b := π) L two_ne_zero (φ / 2)
    rw [smul_eq_mul, zero_div, add_zero, show φ / 2 + π / 2 = (π + φ) / 2 by ring] at this
    rw [← this]
    exact intervalIntegral.integral_congr fun θ _ => by ring_nf
  have h2 : ∫ θ in (0 : ℝ)..π, L ((θ - φ) / 2) = 2 * ∫ t in ((φ - π) / 2)..(φ / 2), L t := by
    have := intervalIntegral.integral_comp_add_div (a := 0) (b := π) L two_ne_zero (-(φ / 2))
    rw [smul_eq_mul, zero_div, add_zero] at this
    have h3 : ∫ θ in (0 : ℝ)..π, L ((θ - φ) / 2) = 2 * ∫ t in (-(φ / 2))..((π - φ) / 2), L t := by
      rw [show (π - φ) / 2 = -(φ / 2) + π / 2 by ring, ← this]
      exact intervalIntegral.integral_congr fun θ _ => by ring_nf
    have heven : ∀ t, L (-t) = L t := fun t => by simp [hL, Real.sin_neg, Real.log_neg_eq_log]
    have h4 := intervalIntegral.integral_comp_neg (a := (φ - π) / 2) (b := φ / 2) L
    rw [show -((φ - π) / 2) = (π - φ) / 2 by ring] at h4
    rw [h3, ← h4]
    exact congrArg (2 * ·) (intervalIntegral.integral_congr fun t _ => heven t)
  have i1 : IntervalIntegrable (fun θ => L ((θ + φ) / 2)) volume 0 π := integrable_log_sin_half φ 0 π
  have i2 : IntervalIntegrable (fun θ => L ((θ - φ) / 2)) volume 0 π := by
    simpa only [hL, ← sub_eq_add_neg] using integrable_log_sin_half (-φ) 0 π
  rw [intervalIntegral.integral_add i1 i2, h1, h2, ← mul_add, add_comm (∫ t in (φ / 2)..((π + φ) / 2), L t),
    intervalIntegral.integral_add_adjacent_intervals (hint _ _) (hint _ _)]
  have h5 := log_sin_periodic.intervalIntegral_add_eq ((φ - π) / 2) 0
  rw [show (φ - π) / 2 + π = (π + φ) / 2 by ring, zero_add] at h5
  rw [h5, integral_log_sin_zero_pi]
  ring

set_option maxHeartbeats 1000000 in
/-- A continuum in the disk carries a probability measure of small energy. -/
theorem exists_small_energy {K : Set ℂ} (hK : IsCompact K) (hc : IsPreconnected K)
    (hD : K ⊆ Metric.ball 0 1) (hd : 0 < Metric.diam K) :
    ∃ ν : Measure ℂ, IsProbabilityMeasure ν ∧ ν Kᶜ = 0 ∧
      diskEnergy ν ≤ ENNReal.ofReal (Real.log (8 / Metric.diam K)) := by
  set d := Metric.diam K with hdd
  have hne : K.Nonempty := by
    by_contra h
    rw [not_nonempty_iff_eq_empty] at h
    rw [hdd, h, Metric.diam_empty] at hd
    exact lt_irrefl 0 hd
  have hd2 : d ≤ 2 := by
    have := Metric.diam_mono hD Metric.isBounded_ball
    exact this.trans (Metric.diam_ball zero_le_one |>.trans_eq (mul_one 2))
  -- two points at the diameter
  obtain ⟨⟨a, b⟩, ⟨ha, hb⟩, hmax⟩ := (hK.prod hK).exists_isMaxOn (hne.prod hne)
    (continuous_dist.continuousOn (s := K ×ˢ K))
  have hab : dist a b = d := by
    refine le_antisymm (Metric.dist_le_diam_of_mem hK.isBounded ha hb) ?_
    refine Metric.diam_le_of_forall_dist_le dist_nonneg fun x hx y hy => ?_
    exact hmax (show (x, y) ∈ K ×ˢ K from ⟨hx, hy⟩)
  have hnab : ‖b - a‖ = d := by rw [← hab, dist_comm, dist_eq_norm]
  set u : ℂ := (b - a) / d with hu
  have hdC : (d : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hd.ne'
  have hun : ‖u‖ = 1 := by
    rw [hu, norm_div, hnab, Complex.norm_real, Real.norm_of_nonneg hd.le, div_self hd.ne']
  have hu0 : u ≠ 0 := norm_ne_zero_iff.1 (by rw [hun]; exact one_ne_zero)
  set C : ℂ → ℂ := fun z => (z - a) / u with hC
  have hCc : Continuous C := (continuous_id.sub continuous_const).div_const u
  have hfK : Icc 0 d ⊆ (fun z => (C z).re) '' K := by
    have h0 : (C a).re = 0 := by simp [hC]
    have h1 : (C b).re = d := by
      have : C b = d := by
        simp only [hC, hu]
        have : b - a ≠ 0 := norm_ne_zero_iff.1 (by rw [hnab]; exact hd.ne')
        field_simp
      rw [this, Complex.ofReal_re]
    have := hc.intermediate_value ha hb (f := fun z => (C z).re)
      (Complex.continuous_re.comp hCc).continuousOn
    rwa [h0, h1] at this
  -- the least height over each point of the diameter
  set m : ℝ → ℝ := fun x => sInf ((fun z => (C z).im) '' (K ∩ {z | (C z).re = x})) with hm
  have hfib : ∀ x, IsCompact (K ∩ {z | (C z).re = x}) := fun x =>
    hK.inter_right (isClosed_eq (Complex.continuous_re.comp hCc) continuous_const)
  have hattain : ∀ x ∈ Icc 0 d, ∃ z ∈ K, (C z).re = x ∧ (C z).im = m x := by
    intro x hx
    obtain ⟨z, hz, hzx⟩ := hfK hx
    have hcpt := (hfib x).image (Complex.continuous_im.comp hCc)
    obtain ⟨w, hw, hwm⟩ := hcpt.sInf_mem ⟨_, z, ⟨hz, hzx⟩, rfl⟩
    exact ⟨w, hw.1, hw.2, hwm⟩
  set g : ℝ → ℂ := fun x => a + u * ((x : ℂ) + (m x : ℂ) * Complex.I) with hg
  have hgK : ∀ x ∈ Icc 0 d, g x ∈ K ∧ (C (g x)).re = x := by
    intro x hx
    obtain ⟨z, hz, h1, h2⟩ := hattain x hx
    have e : g x = z := by
      have : (x : ℂ) + (m x : ℂ) * Complex.I = C z := by
        rw [← h2, ← h1, Complex.re_add_im]
      simp only [hg, this, hC]
      field_simp
      ring
    rw [e]
    exact ⟨hz, h1⟩
  -- the parameter
  set xp : ℝ → ℝ := fun θ => d * (1 - Real.cos θ) / 2 with hxp
  have hxpc : Continuous xp := by rw [hxp]; fun_prop
  have hxI : ∀ θ, xp θ ∈ Icc 0 d := by
    intro θ
    have h1 := Real.neg_one_le_cos θ
    have h2 := Real.cos_le_one θ
    refine ⟨?_, ?_⟩ <;> simp only [hxp] <;> nlinarith
  -- `m` cut to the diameter is lower semicontinuous
  have hmI : Measurable fun x : Icc (0 : ℝ) d => m x := by
    refine LowerSemicontinuous.measurable (lowerSemicontinuous_iff_isClosed_preimage.2 fun c => ?_)
    have e : (fun x : Icc (0 : ℝ) d => m x) ⁻¹' Iic c =
        ((↑) : Icc (0 : ℝ) d → ℝ) ⁻¹' ((fun z => (C z).re) '' (K ∩ {z | (C z).im ≤ c})) := by
      ext ⟨x, hx⟩
      constructor
      · intro h
        obtain ⟨z, hz, h1, h2⟩ := hattain x hx
        exact ⟨z, ⟨hz, h2.trans_le h⟩, h1⟩
      · rintro ⟨z, ⟨hz, hzc⟩, hzx⟩
        have hbdd : BddBelow ((fun z => (C z).im) '' (K ∩ {z | (C z).re = x})) :=
          ((hfib x).image (Complex.continuous_im.comp hCc)).bddBelow
        exact (csInf_le hbdd ⟨z, ⟨hz, hzx⟩, rfl⟩).trans hzc
    rw [e]
    refine IsClosed.preimage continuous_subtype_val (IsCompact.isClosed ?_)
    exact (hK.inter_right (isClosed_le (Complex.continuous_im.comp hCc) continuous_const)).image
      (Complex.continuous_re.comp hCc)
  clear_value m xp g
  have hgm : Measurable fun θ => g (xp θ) := by
    have h0 : Measurable fun θ => (⟨xp θ, hxI θ⟩ : Icc (0 : ℝ) d) := hxpc.measurable.subtype_mk
    have h1 : Measurable fun θ => m (xp θ) := hmI.comp h0
    simp only [hg]
    exact measurable_const.add (measurable_const.mul
      ((Complex.measurable_ofReal.comp hxpc.measurable).add
        ((Complex.measurable_ofReal.comp h1).mul_const _)))
  set μ : Measure ℝ := (ENNReal.ofReal π)⁻¹ • volume.restrict (Ioc 0 π) with hμ
  have hμp : IsProbabilityMeasure μ := by
    refine ⟨?_⟩
    rw [hμ, Measure.smul_apply, Measure.restrict_apply_univ, Real.volume_Ioc, sub_zero, smul_eq_mul,
      ENNReal.inv_mul_cancel (ENNReal.ofReal_pos.2 pi_pos).ne' ENNReal.ofReal_ne_top]
  refine ⟨μ.map fun θ => g (xp θ), inferInstance, ?_, ?_⟩
  · rw [Measure.map_apply hgm hK.isClosed.measurableSet.compl]
    have : (fun θ => g (xp θ)) ⁻¹' Kᶜ = ∅ :=
      eq_empty_of_forall_notMem fun θ h => h (hgK _ (hxI θ)).1
    rw [this, measure_empty]
  set F : ℝ → ℝ → ℝ := fun θ φ => Real.log 2 - Real.log d -
    (Real.log (Real.sin ((θ + φ) / 2)) + Real.log (Real.sin ((θ - φ) / 2))) with hF
  have hlog : ∀ t, Real.log (Real.sin t) ≤ 0 := fun t => by
    rw [← Real.log_abs]
    exact Real.log_nonpos (abs_nonneg _) (abs_sin_le_one t)
  have hF0 : ∀ θ φ, 0 ≤ F θ φ := fun θ φ => by
    have h1 : Real.log d ≤ Real.log 2 := Real.log_le_log hd hd2
    simp only [hF]
    linarith [hlog ((θ + φ) / 2), hlog ((θ - φ) / 2)]
  have hFi : ∀ φ, IntervalIntegrable (fun θ => F θ φ) volume 0 π := by
    intro φ
    have h1 := integrable_log_sin_half φ 0 π
    have h2 : IntervalIntegrable (fun θ => Real.log (Real.sin ((θ - φ) / 2))) volume 0 π := by
      simpa only [← sub_eq_add_neg] using integrable_log_sin_half (-φ) 0 π
    exact intervalIntegrable_const.sub (h1.add h2)
  have hFint : ∀ φ, ∫⁻ θ in Ioc 0 π, ENNReal.ofReal (F θ φ) =
      ENNReal.ofReal (π * Real.log (8 / d)) := by
    intro φ
    rw [← ofReal_integral_eq_lintegral_ofReal ((intervalIntegrable_iff_integrableOn_Ioc_of_le pi_pos.le).1 (hFi φ))
      (Eventually.of_forall fun θ => hF0 θ φ), ← intervalIntegral.integral_of_le pi_pos.le]
    congr 1
    have h1 : IntervalIntegrable (fun θ => Real.log (Real.sin ((θ + φ) / 2)) +
        Real.log (Real.sin ((θ - φ) / 2))) volume 0 π := by
      have := (intervalIntegrable_const (c := Real.log 2 - Real.log d)).sub (hFi φ)
      refine this.congr fun θ _ => ?_
      simp only [hF, Pi.sub_apply]
      ring
    simp only [hF]
    rw [intervalIntegral.integral_sub intervalIntegrable_const h1, integral_two_log_sin,
      intervalIntegral.integral_const, smul_eq_mul, sub_zero,
      show (8 : ℝ) = 2 * 2 * 2 by norm_num, Real.log_div (by norm_num) hd.ne',
      Real.log_mul (by norm_num) (by norm_num), Real.log_mul (by norm_num) (by norm_num)]
    ring
  -- the kernel along the parameter
  have hker : ∀ θ ∈ Ioc 0 π, ∀ φ ∈ Ioc 0 π, θ ≠ φ →
      (if g (xp θ) = g (xp φ) then (⊤ : ℝ≥0∞) else
        ENNReal.ofReal (Real.log (‖1 - g (xp θ) * conj (g (xp φ))‖ / ‖g (xp θ) - g (xp φ)‖)))
        ≤ ENNReal.ofReal (F θ φ) := by
    intro θ hθ φ hφ hne'
    have hcos : Real.cos θ ≠ Real.cos φ := fun h =>
      hne' (Real.injOn_cos (Ioc_subset_Icc_self hθ) (Ioc_subset_Icc_self hφ) h)
    have hxne : xp θ ≠ xp φ := by
      intro h
      apply hcos
      simp only [hxp] at h
      have h' : d * (1 - Real.cos θ) = d * (1 - Real.cos φ) := by linarith
      have := mul_left_cancel₀ hd.ne' h'
      linarith
    have hfg : ∀ ψ, (C (g (xp ψ))).re = xp ψ := fun ψ => (hgK _ (hxI ψ)).2
    have hzw : g (xp θ) ≠ g (xp φ) := fun h => hxne (by rw [← hfg θ, ← hfg φ, h])
    rw [if_neg hzw]
    refine ENNReal.ofReal_le_ofReal ?_
    have hsin : xp θ - xp φ = d * (Real.sin ((θ + φ) / 2) * Real.sin ((θ - φ) / 2)) := by
      have := Real.cos_sub_cos θ φ
      simp only [hxp]
      linear_combination (-d / 2) * this
    have hs1 : Real.sin ((θ + φ) / 2) ≠ 0 := fun h => hxne (by
      rw [← sub_eq_zero, hsin, h, zero_mul, mul_zero])
    have hs2 : Real.sin ((θ - φ) / 2) ≠ 0 := fun h => hxne (by
      rw [← sub_eq_zero, hsin, h, mul_zero, mul_zero])
    have hproj : |xp θ - xp φ| ≤ ‖g (xp θ) - g (xp φ)‖ := by
      have h1 := Complex.abs_re_le_norm (C (g (xp θ)) - C (g (xp φ)))
      rw [Complex.sub_re, hfg, hfg] at h1
      refine h1.trans_eq ?_
      simp only [hC]
      rw [div_sub_div_same, sub_sub_sub_cancel_right, norm_div, hun, div_one]
    have hzB : ‖g (xp θ)‖ < 1 := by simpa using hD (hgK _ (hxI θ)).1
    have hwB : ‖g (xp φ)‖ < 1 := by simpa using hD (hgK _ (hxI φ)).1
    have hprod : ‖g (xp θ) * conj (g (xp φ))‖ < 1 := by
      rw [norm_mul, RCLike.norm_conj]
      exact mul_lt_one_of_nonneg_of_lt_one_left (norm_nonneg _) hzB hwB.le
    have hnum0 : 0 < ‖1 - g (xp θ) * conj (g (xp φ))‖ := by
      have := norm_sub_norm_le (1 : ℂ) (g (xp θ) * conj (g (xp φ)))
      rw [norm_one] at this
      linarith
    have hnum2 : ‖1 - g (xp θ) * conj (g (xp φ))‖ ≤ 2 := by
      have := norm_sub_le (1 : ℂ) (g (xp θ) * conj (g (xp φ)))
      rw [norm_one] at this
      linarith
    have hx0 : 0 < |xp θ - xp φ| := abs_pos.2 (sub_ne_zero.2 hxne)
    have hden : 0 < ‖g (xp θ) - g (xp φ)‖ := hx0.trans_le hproj
    rw [Real.log_div hnum0.ne' hden.ne']
    have h1 := Real.log_le_log hnum0 hnum2
    have h2 := Real.log_le_log hx0 hproj
    rw [Real.log_abs, hsin, Real.log_mul hd.ne' (mul_ne_zero hs1 hs2), Real.log_mul hs1 hs2] at h2
    simp only [hF]
    linarith
  -- integrate
  have hstep : diskEnergy (μ.map fun θ => g (xp θ)) ≤
      ∫⁻ θ, ∫⁻ φ, (if g (xp θ) = g (xp φ) then (⊤ : ℝ≥0∞) else
        ENNReal.ofReal (Real.log (‖1 - g (xp θ) * conj (g (xp φ))‖ / ‖g (xp θ) - g (xp φ)‖))) ∂μ ∂μ := by
    have hk : Measurable fun q : ℂ × ℂ => if q.1 = q.2 then (⊤ : ℝ≥0∞) else
        ENNReal.ofReal (Real.log (‖1 - q.1 * conj q.2‖ / ‖q.1 - q.2‖)) := by
      refine Measurable.ite (isClosed_eq continuous_fst continuous_snd).measurableSet measurable_const ?_
      refine ENNReal.measurable_ofReal.comp (Real.measurable_log.comp ?_)
      exact (continuous_const.sub (continuous_fst.mul (Complex.continuous_conj.comp continuous_snd))).norm.measurable.div
        (continuous_fst.sub continuous_snd).norm.measurable
    unfold diskEnergy
    rw [lintegral_map hk.lintegral_prod_right' hgm]
    exact lintegral_mono fun θ => (lintegral_map (hk.comp measurable_prodMk_left) hgm).le
  refine hstep.trans ?_
  have hae : ∀ᵐ θ ∂μ, θ ∈ Ioc 0 π :=
    Measure.ae_smul_measure (ae_restrict_mem measurableSet_Ioc) _
  have hatom : ∀ θ : ℝ, ∀ᵐ φ ∂μ, θ ≠ φ := fun θ => by
    refine Measure.ae_smul_measure (ae_restrict_of_ae ?_) _
    filter_upwards [volume.ae_ne θ] with φ h using Ne.symm h
  have hbound : ∀ᵐ θ ∂μ, (∫⁻ φ, (if g (xp θ) = g (xp φ) then (⊤ : ℝ≥0∞) else
      ENNReal.ofReal (Real.log (‖1 - g (xp θ) * conj (g (xp φ))‖ / ‖g (xp θ) - g (xp φ)‖))) ∂μ)
        ≤ ENNReal.ofReal (Real.log (8 / d)) := by
    filter_upwards [hae] with θ hθ
    have h1 : ∀ᵐ φ ∂μ, (if g (xp θ) = g (xp φ) then (⊤ : ℝ≥0∞) else
        ENNReal.ofReal (Real.log (‖1 - g (xp θ) * conj (g (xp φ))‖ / ‖g (xp θ) - g (xp φ)‖)))
          ≤ ENNReal.ofReal (F φ θ) := by
      filter_upwards [hae, hatom θ] with φ hφ hne'
      refine (hker θ hθ φ hφ hne').trans_eq (congrArg _ ?_)
      simp only [hF]
      have e : Real.log (Real.sin ((θ - φ) / 2)) = Real.log (Real.sin ((φ - θ) / 2)) := by
        rw [show (θ - φ) / 2 = -((φ - θ) / 2) by ring, Real.sin_neg, Real.log_neg_eq_log]
      rw [e, add_comm θ φ]
    refine (lintegral_mono_ae h1).trans_eq ?_
    rw [hμ, lintegral_smul_measure, hFint θ, smul_eq_mul, ENNReal.ofReal_mul pi_pos.le, ← mul_assoc,
      ENNReal.inv_mul_cancel (ENNReal.ofReal_pos.2 pi_pos).ne' ENNReal.ofReal_ne_top, one_mul]
  refine (lintegral_mono_ae hbound).trans_eq ?_
  rw [lintegral_const, measure_univ, mul_one]

/-- A continuum of the disk every probability measure on which has energy at least `s` has diameter at most
`8 * exp (-s)`. -/
theorem diam_le_of_energy {K : Set ℂ} (hK : IsCompact K) (hc : IsPreconnected K) (hD : K ⊆ Metric.ball 0 1)
    {s : ℝ} (h : ∀ ν : Measure ℂ, IsProbabilityMeasure ν → ν Kᶜ = 0 → ENNReal.ofReal s ≤ diskEnergy ν) :
    Metric.diam K ≤ 8 * Real.exp (-s) := by
  set d := Metric.diam K with hdd
  have hd0 : 0 ≤ d := Metric.diam_nonneg
  rcases hd0.eq_or_lt with h0 | hd
  · rw [← h0]; positivity
  have hd2 : d ≤ 2 := by
    have := Metric.diam_mono hD Metric.isBounded_ball
    exact this.trans (Metric.diam_ball zero_le_one |>.trans_eq (mul_one 2))
  have hlog : 0 ≤ Real.log (8 / d) := Real.log_nonneg (by rw [le_div_iff₀ hd]; linarith)
  obtain ⟨ν, hν, h1, h2⟩ := exists_small_energy hK hc hD hd
  have h3 : s ≤ Real.log (8 / d) := (ENNReal.ofReal_le_ofReal_iff hlog).1 ((h ν hν h1).trans h2)
  have h4 : Real.exp s ≤ 8 / d := by
    have := Real.exp_le_exp.2 h3
    rwa [Real.exp_log (by positivity)] at this
  rw [Real.exp_neg, ← div_eq_mul_inv, le_div_iff₀ (Real.exp_pos s), mul_comm]
  exact (le_div_iff₀ hd).1 h4

#print axioms diam_le_of_energy

end IGBlueprint.Lib.N80Diam
