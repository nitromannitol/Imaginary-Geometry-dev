import IGBlueprint.Lib.PrintedR4AEndPoint

/-!
# The added angle moves little along one path
-/

set_option autoImplicit false

noncomputable section

open MeasureTheory Set Filter Topology Real
open scoped Classical

namespace IGBlueprint.PrintedIV.EndSigma

open IGBlueprint.PrintedIV.EndPoint IGBlueprint.PrintedIV.DriveLaw

/-- The added angle moves by little more than the noise free part does. -/
theorem angle_bound {x y cc e : ℝ} (hxy : x ≤ y) (hcc : 0 < cc) (he : e = 1 ∨ e = -1)
    {ξ : ℝ → ℂ} {U : ℝ → ℝ} (hξ : Continuous ξ) (hU : Continuous U) (him : ∀ r, 0 < (ξ r).im)
    (hUp : ∀ r ∈ Icc x y, 0 < U r)
    (hdiff : ∀ s ∈ Icc x y, ξ s - ((e * U s : ℝ) : ℂ) = ξ x - ((e * U x : ℝ) : ℂ)
      + ∫ r in x..s, ((2 : ℂ) / ξ r - ((2 / (e * U r) : ℝ) : ℂ)))
    (hcot : ∀ r ∈ Icc x y, |cos (gam e (ξ r) (U r) / 2) / sin (gam e (ξ r) (U r) / 2)| ≤ 1)
    {dH : ℝ}
    (hθ : 2 * (ξ y).arg - 2 * (ξ x).arg = dH - cc * ∫ r in x..y,
      cos (ξ r).arg / sin (ξ r).arg * (4 * ((ξ r)⁻¹).im ^ 2))
    (hdH : |dH| ≤ cc / (8 * (3 * cc + 2)))
    (hdθ : |2 * (ξ y).arg - 2 * (ξ x).arg| ≤ cc / (8 * (3 * cc + 2)))
    (hclk : ∫ r in x..y, 4 * ((ξ r)⁻¹).im ^ 2 ≤ 1 / 8) :
    |gam e (ξ y) (U y) - gam e (ξ x) (U x)| ≤ 1 / 4 := by
  have h0 : ∀ r, ξ r ≠ 0 := fun r h => (him r).ne' (by rw [h]; rfl)
  have heU : ∀ r ∈ Icc x y, e * U r ≠ 0 := fun r hr => by
    have := (hUp r hr).ne'
    rcases he with h | h <;> rw [h] <;> simpa using this
  set k : ℝ → ℝ := fun r => 4 * ((ξ r)⁻¹).im ^ 2 with hk
  set c0 : ℝ → ℝ := fun r => cos (ξ r).arg / sin (ξ r).arg with hc0
  set c1 : ℝ → ℝ := fun r => cos (gam e (ξ r) (U r) / 2) / sin (gam e (ξ r) (U r) / 2) with hc1
  have harg : Continuous fun r => (ξ r).arg := continuous_iff_continuousAt.2 fun r =>
    (Complex.continuousAt_arg (Or.inr (him r).ne')).comp hξ.continuousAt
  have hkc : Continuous k := continuous_const.mul
    ((Complex.continuous_im.comp (hξ.inv₀ h0)).pow 2)
  have hs0 : ∀ r, sin (ξ r).arg ≠ 0 := fun r => by
    rw [Complex.sin_arg]
    exact div_ne_zero (him r).ne' (norm_ne_zero_iff.2 (h0 r))
  have hc0c : Continuous c0 := (continuous_cos.comp harg).div (continuous_sin.comp harg) hs0
  -- the derivative of the angle of the difference
  set f : ℝ → ℂ := fun s => ξ x - ((e * U x : ℝ) : ℂ)
    + ∫ r in x..s, ((2 : ℂ) / ξ r - ((2 / (e * U r) : ℝ) : ℂ)) with hf
  have hfe : ∀ s ∈ Icc x y, f s = ξ s - ((e * U s : ℝ) : ℂ) := fun s hs => (hdiff s hs).symm
  set d : ℝ → ℂ := fun r => (2 : ℂ) / ξ r - ((2 / (e * U r) : ℝ) : ℂ) with hd
  have hdc : ContinuousOn d (Icc x y) := by
    refine (continuous_const.div hξ h0).continuousOn.sub
      (Complex.continuous_ofReal.comp_continuousOn ?_)
    exact continuousOn_const.div (continuousOn_const.mul hU.continuousOn) heU
  have hdi : IntervalIntegrable d volume x y :=
    hdc.intervalIntegrable_of_Icc hxy
  have hfc : ContinuousOn f (Icc x y) := by
    have h := intervalIntegral.continuousOn_primitive_interval' hdi (left_mem_uIcc (a := x))
    rw [uIcc_of_le hxy] at h
    exact continuousOn_const.add h
  have hfim : ∀ s ∈ Icc x y, 0 < (f s).im := fun s hs => by
    rw [hfe s hs]
    simpa using him s
  have hfd : ∀ r ∈ Ioo x y, HasDerivAt f (d r) r := fun r hr => by
    have hcat : ContinuousAt d r := hdc.continuousAt (Icc_mem_nhds hr.1 hr.2)
    have hm : StronglyMeasurableAtFilter d (𝓝 r) volume :=
      (hdc.mono Ioo_subset_Icc_self).stronglyMeasurableAtFilter isOpen_Ioo r hr
    exact (intervalIntegral.integral_hasDerivAt_right
      (hdi.mono_set (uIcc_subset_uIcc_left (by
        rw [uIcc_of_le hxy]; exact Ioo_subset_Icc_self hr))) hm hcat).const_add _
  set φ' : ℝ → ℝ := fun r => (c0 r - c1 r) * k r with hφ'
  have hrate : ∀ r ∈ Icc x y, (d r / f r).im * 2 = φ' r := fun r hr => by
    have hne := heU r hr
    have hz : ξ r - ((e * U r : ℝ) : ℂ) ≠ 0 := fun h => by
      have := congrArg Complex.im h
      simp only [Complex.sub_im, Complex.ofReal_im, sub_zero, Complex.zero_im] at this
      exact (him r).ne' this
    have hq : d r / f r = -2 * (ξ r)⁻¹ / ((e * U r : ℝ) : ℂ) := by
      have hc : ((e * U r : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hne
      have hx0 := h0 r
      rw [hfe r hr, div_eq_iff hz, hd]
      simp only [Complex.ofReal_div, Complex.ofReal_ofNat]
      field_simp
      ring
    have hdr := drift_eq 1 0 he (him r) (hUp r hr).ne'
    have hcr : c0 r = -(((ξ r)⁻¹).re / ((ξ r)⁻¹).im) := by
      have hn : ‖ξ r‖ ≠ 0 := norm_ne_zero_iff.2 (h0 r)
      have hq0 : Complex.normSq (ξ r) ≠ 0 := (Complex.normSq_pos.2 (h0 r)).ne'
      have hi := (him r).ne'
      rw [hc0]
      dsimp only
      rw [Complex.cos_arg (h0 r), Complex.sin_arg, div_div_div_cancel_right₀ hn,
        Complex.inv_re, Complex.inv_im]
      field_simp
    have hi : ((ξ r)⁻¹).im ≠ 0 := by
      rw [Complex.inv_im]
      exact div_ne_zero (neg_ne_zero.2 (him r).ne') (Complex.normSq_pos.2 (h0 r)).ne'
    have hc1' : c1 r * ((ξ r)⁻¹).im = 1 / (e * U r) - ((ξ r)⁻¹).re := by
      simp only [thf, mul_one] at hdr
      rw [hc1]
      dsimp only
      have h2 : (2 : ℝ) / (e * U r) = 2 * (1 / (e * U r)) := by ring
      rw [h2] at hdr
      linear_combination (-1 / 2 : ℝ) * hdr
    have e2 : φ' r = -4 * ((ξ r)⁻¹).im / (e * U r) := by
      have h3 : (c0 r - c1 r) * ((ξ r)⁻¹).im = -(1 / (e * U r)) := by
        rw [sub_mul, hc1', hcr, neg_mul, div_mul_cancel₀ _ hi]
        ring
      calc φ' r = 4 * ((c0 r - c1 r) * ((ξ r)⁻¹).im) * ((ξ r)⁻¹).im := by
            simp only [hφ', hk]; ring
        _ = _ := by rw [h3]; ring
    rw [hq, e2, Complex.div_ofReal_im]
    have h4 : (-2 * (ξ r)⁻¹).im = -2 * ((ξ r)⁻¹).im := by
      simp [Complex.mul_im]
    rw [h4]
    ring
  -- integrate
  have hmem : ∀ s ∈ Icc x y, f s ∈ Complex.slitPlane := fun s hs => Or.inr (hfim s hs).ne'
  have hlc : ContinuousOn (fun s => (Complex.log (f s)).im * 2) (Icc x y) :=
    (Complex.continuous_im.comp_continuousOn (hfc.clog hmem)).mul continuousOn_const
  have hld : ∀ r ∈ Ioo x y,
      HasDerivAt (fun s => (Complex.log (f s)).im * 2) ((d r / f r).im * 2) r := fun r hr => by
    have h := (hfd r hr).clog_real (hmem r (Ioo_subset_Icc_self hr))
    exact (Complex.imCLM.hasFDerivAt.comp_hasDerivAt r h).mul_const 2
  have hri : IntervalIntegrable (fun r => (d r / f r).im * 2) volume x y := by
    refine ContinuousOn.intervalIntegrable_of_Icc hxy ?_
    exact (Complex.continuous_im.comp_continuousOn (hdc.div hfc fun s hs h => by
      have := hfim s hs
      rw [h] at this
      exact lt_irrefl _ this)).mul continuousOn_const
  have hφ := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hxy hlc hld hri
  have hx' : x ∈ Icc x y := left_mem_Icc.2 hxy
  have hy' : y ∈ Icc x y := right_mem_Icc.2 hxy
  have hIφ : ∫ r in x..y, (d r / f r).im * 2 = ∫ r in x..y, φ' r := by
    refine intervalIntegral.integral_congr fun r hr => ?_
    rw [uIcc_of_le hxy] at hr
    exact hrate r hr
  rw [hIφ, Complex.log_im, Complex.log_im, hfe x hx', hfe y hy'] at hφ
  -- the integrals
  have hc1c : ContinuousOn c1 (Icc x y) := by
    have hgc : ContinuousOn (fun r => gam e (ξ r) (U r)) (Icc x y) := by
      have h2 : ContinuousOn (fun r => (ξ r - ((e * U r : ℝ) : ℂ)).arg) (Icc x y) := by
        intro r _
        refine ((Complex.continuousAt_arg (Or.inr ?_)).comp
          (hξ.sub (Complex.continuous_ofReal.comp (continuous_const.mul hU))).continuousAt
          ).continuousWithinAt
        simpa using (him r).ne'
      unfold gam
      exact (continuousOn_const.mul (harg.continuousOn.sub h2)).add continuousOn_const
    have hhalf := hgc.div_const 2
    refine (continuous_cos.comp_continuousOn hhalf).div
      (continuous_sin.comp_continuousOn hhalf) fun r hr h => ?_
    have hs := sines (him r) (e * U r)
    have hne : sin ((ξ r - ((e * U r : ℝ) : ℂ)).arg - (ξ r).arg) ≠ 0 := fun h' => by
      rw [h', mul_zero] at hs
      have a2 := arg_mem (show 0 < (ξ r - ((e * U r : ℝ) : ℂ)).im by simpa using him r)
      exact mul_ne_zero (heU r hr)
        (mul_ne_zero (hs0 r) (sin_pos_of_pos_of_lt_pi a2.1 a2.2).ne') hs
    have hsin : sin (gam e (ξ r) (U r) / 2) = 0 := h
    apply hne
    rcases he with h' | h'
    · have e4 : gam e (ξ r) (U r) / 2
          = π - ((ξ r - ((e * U r : ℝ) : ℂ)).arg - (ξ r).arg) := by
        unfold gam; rw [h']; ring
      rwa [e4, sin_pi_sub] at hsin
    · have e4 : gam e (ξ r) (U r) / 2
          = -((ξ r - ((e * U r : ℝ) : ℂ)).arg - (ξ r).arg) := by
        unfold gam; rw [h']; ring
      rwa [e4, sin_neg, neg_eq_zero] at hsin
  have I0 : IntervalIntegrable (fun r => c0 r * k r) volume x y :=
    (hc0c.mul hkc).intervalIntegrable _ _
  have I1 : IntervalIntegrable (fun r => c1 r * k r) volume x y :=
    (hc1c.mul hkc.continuousOn).intervalIntegrable_of_Icc hxy
  have hsplit : ∫ r in x..y, φ' r
      = (∫ r in x..y, c0 r * k r) - ∫ r in x..y, c1 r * k r := by
    rw [← intervalIntegral.integral_sub I0 I1]
    exact intervalIntegral.integral_congr fun r _ => by simp only [hφ']; ring
  set G := ∫ r in x..y, c0 r * k r with hG
  set J := ∫ r in x..y, c1 r * k r with hJ
  have hθ' : 2 * (ξ y).arg - 2 * (ξ x).arg = dH - cc * G := hθ
  have hJb : |J| ≤ 1 / 8 := by
    rw [hJ, ← Real.norm_eq_abs]
    refine le_trans (intervalIntegral.norm_integral_le_of_norm_le hxy (ae_of_all _ fun r hr => ?_)
      (hkc.intervalIntegrable _ _)) hclk
    have hk0 : 0 ≤ k r := by simp only [hk]; positivity
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg hk0]
    exact mul_le_of_le_one_left hk0 (hcot r (Ioc_subset_Icc_self hr))
  have hgam : gam e (ξ y) (U y) - gam e (ξ x) (U x) = dH - (cc + 1) * G + J := by
    have e3 : gam e (ξ y) (U y) - gam e (ξ x) (U x)
        = (2 * (ξ y).arg - 2 * (ξ x).arg) - ∫ r in x..y, φ' r := by
      rw [hφ]
      unfold gam
      ring
    rw [e3, hsplit, hθ']
    ring
  set ε := cc / (8 * (3 * cc + 2)) with hε
  have hε0 : 0 < ε := div_pos hcc (by positivity)
  have hGb : cc * |G| ≤ 2 * ε := by
    have : cc * G = dH - (2 * (ξ y).arg - 2 * (ξ x).arg) := by rw [hθ']; ring
    rw [← abs_of_pos hcc, ← abs_mul, this]
    exact (abs_sub _ _).trans (by linarith)
  have hsum : ε * (3 * cc + 2) = cc / 8 := by
    rw [hε]
    have : 3 * cc + 2 ≠ 0 := by positivity
    field_simp
  have hG2 : (cc + 1) * |G| ≤ 2 * ε * (cc + 1) / cc := by
    rw [le_div_iff₀ hcc]
    nlinarith [hGb, abs_nonneg G]
  have hfin : ε + 2 * ε * (cc + 1) / cc = 1 / 8 := by
    have hc := hcc.ne'
    rw [eq_div_iff (by norm_num : (8 : ℝ) ≠ 0)]
    field_simp
    linear_combination 8 * hsum
  rw [hgam]
  have h5 : |dH - (cc + 1) * G| ≤ ε + (cc + 1) * |G| := by
    refine (abs_sub _ _).trans (add_le_add hdH ?_)
    rw [abs_mul, abs_of_pos (by linarith : (0 : ℝ) < cc + 1)]
  exact (abs_add_le _ _).trans (by linarith)

end IGBlueprint.PrintedIV.EndSigma
