import IGBlueprint.Lib.N39_2FinAklFlow

/-!
# The state of a surviving mark

`flow_state`: for a mark `w = e^{2i(x + iy)}` which survives up to time `t` there is a continuous path `V` of states
`(X, Y, L, s)` which solves the tamed equation on `[0, t]` for every small taming, stays off the pole and off the circle, and has
`e^{L_t}` equal to the relative conformal radius at time `t`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology
open scoped NNReal

namespace IGBlueprint.Lib.N39_2Fin

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.ExtAlbertsKozdronLawler
open IGBlueprint.Lib.N21_3 (radialMap_toNNReal solOn_of_diskSol norm_cis_mul_lt)
open IGBlueprint.Lib.N21_1Pair (radialDerivFactor radialImageFactor radialMap_deriv_exp_integral
  continuousOn_radialDerivFactor)

/-- The constant extension of a path on `[0, t]`. -/
theorem exists_ext {E : Type*} [TopologicalSpace E] {f : ℝ → E} {t : ℝ} (ht : 0 ≤ t) (hf : ContinuousOn f (Icc 0 t)) :
    ∃ g : ℝ → E, Continuous g ∧ EqOn g f (Icc 0 t) ∧ ∀ s, ∃ r ∈ Icc 0 t, g s = f r :=
  ⟨fun s => f (projIcc 0 t ht s), (continuousOn_iff_continuous_domRestrict.1 hf).comp continuous_projIcc,
    fun s hs => by simp only [projIcc_of_mem ht hs], fun s => ⟨_, (projIcc 0 t ht s).2, rfl⟩⟩

/-- A function on `[0, t]` with vanishing derivative. -/
theorem eq_of_deriv_zero {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {f : ℝ → E} {t : ℝ}
    (h : ∀ s ∈ Icc (0 : ℝ) t, HasDerivWithinAt f 0 (Icc 0 t) s) {s : ℝ} (hs : s ∈ Icc (0 : ℝ) t) : f s = f 0 :=
  constant_of_has_deriv_right_zero (fun r hr => (h r hr).continuousWithinAt)
    (fun r hr => deriv_Ici (h r (Ico_subset_Icc_self hr)) hr) s hs

theorem flow_state {W : Angle} (hW : Continuous W) {β : ℝ≥0 → ℝ} (hβ : ∀ t, W t = Real.sqrt 2 * β t)
    {u : St} {w : ℂ} (hw : w = Complex.exp (2 * Complex.I * (u.1 + u.2.1 * Complex.I)))
    (h1 : u.2.1 ≤ 1) (hL : u.2.2.1 = 0) (ht0 : u.2.2.2 = 0) {t : ℝ≥0} (hwt : w ∈ radialDomain W t) :
    ∃ m : ℝ, 0 < m ∧ ∃ V : ℝ → St, Continuous V ∧
      (∀ δ, 0 < δ → δ ≤ m → ∀ s ∈ Icc (0 : ℝ) t,
        V s = u + (∫ r in (0 : ℝ)..s, drift δ (V r)) + β s.toNNReal • noise) ∧
      (∀ s ∈ Icc (0 : ℝ) t, m ≤ Dt (V s) ∧ 0 < (V s).2.1) ∧
      (1 - ‖radialMap W t w‖ ^ 2) / ‖deriv (radialMap W t) w‖ = Real.exp (V t).2.2.1 * (1 - ‖w‖ ^ 2) := by
  obtain ⟨y, hy⟩ := hwt
  have htt : (0 : ℝ) ≤ t := t.coe_nonneg
  have hWc : ContinuousOn (fun r : ℝ => W r.toNNReal) (Icc 0 (t : ℝ)) :=
    (hW.comp continuous_real_toNNReal).continuousOn
  have hcis : Continuous cis := by unfold cis; fun_prop
  have hyc : ContinuousOn y (Icc 0 (t : ℝ)) := diskSol_continuousOn hy
  -- the image seen from the driver, extended
  obtain ⟨φ, hφc, hφe, hφr⟩ := exists_ext htt (f := fun s : ℝ => y s * cis (-W s.toNNReal))
    (hyc.mul (hcis.comp (hW.comp continuous_real_toNNReal).neg).continuousOn)
  have hφD : ∀ s, ‖φ s‖ < 1 := fun s => by
    obtain ⟨r, hr, hs⟩ := hφr s
    rw [hs]
    exact norm_cis_mul_lt (hy.2.1 hr) r
  have hφ1 : ∀ s, φ s ≠ 1 := fun s h => by
    have := hφD s
    rw [h, norm_one] at this
    exact lt_irrefl _ this
  set q : ℝ → ℂ := fun s => radQ (φ s) with hq
  have hqc : Continuous q := by
    show Continuous fun s => (1 + φ s) / (1 - φ s)
    exact (continuous_const.add hφc).div (continuous_const.sub hφc) fun s => sub_ne_zero.2 (hφ1 s).symm
  set κ : ℝ → ℝ := fun s => (radialDerivFactor (φ s)).re with hκ
  have hdc : Continuous fun s => radialDerivFactor (φ s) := by
    unfold radialDerivFactor
    exact (continuous_const.div ((continuous_const.sub hφc).pow 2) fun s =>
      pow_ne_zero 2 (sub_ne_zero.2 (hφ1 s).symm)).sub continuous_const
  have hκc : Continuous κ := Complex.continuous_re.comp hdc
  have hrec : Continuous fun s => (q s).re := Complex.continuous_re.comp hqc
  have himc : Continuous fun s => (q s).im := Complex.continuous_im.comp hqc
  have hint : ∀ {f : ℝ → ℝ}, Continuous f → ∀ s, HasDerivAt (fun s => ∫ r in (0 : ℝ)..s, f r) (f s) s :=
    fun hf s => (hf.integral_hasStrictDerivAt 0 s).hasDerivAt
  set a : ℝ → ℝ := fun s => ∫ r in (0 : ℝ)..s, (q r).re with ha
  set b : ℝ → ℝ := fun s => ∫ r in (0 : ℝ)..s, (q r).im with hb
  set l : ℝ → ℝ := fun s => ∫ r in (0 : ℝ)..s, (q r).re ^ 2 with hl
  have hac : Continuous a := continuous_iff_continuousAt.2 fun s => (hint hrec s).continuousAt
  have hbc : Continuous b := continuous_iff_continuousAt.2 fun s => (hint himc s).continuousAt
  have hlc : Continuous l := continuous_iff_continuousAt.2 fun s => (hint (hrec.pow 2) s).continuousAt
  -- the image as an exponential
  have hyder : ∀ s ∈ Icc (0 : ℝ) t, HasDerivWithinAt y (y s * q s) (Icc 0 (t : ℝ)) s := fun s hs => by
    have h2 := hy.2.2 s hs
    rwa [show radQ (y s * cis (-W s.toNNReal)) = q s by rw [hq]; simp only [hφe hs]] at h2
  have hyexp : ∀ s ∈ Icc (0 : ℝ) t, y s = w * Complex.exp (a s + b s * Complex.I) := by
    intro s hs
    have h2 : ∀ r ∈ Icc (0 : ℝ) t, HasDerivWithinAt
        (fun r => y r * Complex.exp (-(a r + b r * Complex.I))) 0 (Icc 0 (t : ℝ)) r := fun r hr => by
      have h3 := (((hint hrec r).ofReal_comp).add (((hint himc r).ofReal_comp).mul_const Complex.I)).neg.cexp
      refine ((hyder r hr).mul h3.hasDerivWithinAt).congr_deriv ?_
      have h4 : (((q r).re : ℂ) + (q r).im * Complex.I) = q r := Complex.re_add_im _
      rw [h4]
      ring
    have h3 := eq_of_deriv_zero h2 hs
    simp only [ha, hb, intervalIntegral.integral_same, Complex.ofReal_zero, zero_mul, add_zero, neg_zero,
      Complex.exp_zero, mul_one, hy.1] at h3
    rw [← h3, mul_assoc, ← Complex.exp_add]
    simp [ha, hb]
  -- the state
  set X : ℝ → ℝ := fun s => u.1 + b s / 2 - W s.toNNReal / 2 with hX
  set Y : ℝ → ℝ := fun s => u.2.1 - a s / 2 with hY
  have hφZ : ∀ s ∈ Icc (0 : ℝ) t, φ s = Complex.exp (2 * Complex.I * (X s + Y s * Complex.I)) := by
    intro s hs
    rw [hφe hs]
    simp only
    rw [hyexp s hs, hw]
    unfold cis
    rw [← Complex.exp_add, ← Complex.exp_add]
    congr 1
    simp only [hX, hY]
    push_cast
    linear_combination (a s : ℂ) * Complex.I_mul_I
  have hnZ : ∀ s ∈ Icc (0 : ℝ) t, ‖φ s‖ = Real.exp (-(2 * Y s)) := fun s hs => by
    rw [hφZ s hs, Complex.norm_exp]
    simp
  have hY0 : ∀ s ∈ Icc (0 : ℝ) t, 0 < Y s := fun s hs => by
    have h2 := hφD s
    rw [hnZ s hs, ← Real.exp_zero, Real.exp_lt_exp] at h2
    linarith
  have hre0 : ∀ s, 0 ≤ (q s).re := fun s => by
    rw [hq]
    simp only [(radQ_parts (hφ1 s)).1]
    have h2 := hφD s
    have h3 := norm_nonneg (φ s)
    exact div_nonneg (by nlinarith) (sq_nonneg _)
  have hY1 : ∀ s ∈ Icc (0 : ℝ) t, Y s ≤ 1 := fun s hs => by
    have h2 : 0 ≤ a s := intervalIntegral.integral_nonneg hs.1 fun r _ => hre0 r
    simp only [hY]; linarith
  set V : ℝ → St := fun s => (X s, Y s, -l s, s) with hV
  have hVc : Continuous V := by
    have h2 : Continuous fun s : ℝ => W s.toNNReal := hW.comp continuous_real_toNNReal
    exact ((continuous_const.add (hbc.div_const 2)).sub (h2.div_const 2)).prodMk
      ((continuous_const.sub (hac.div_const 2)).prodMk (hlc.neg.prodMk continuous_id))
  have hfield : ∀ s ∈ Icc (0 : ℝ) t, 0 < Dt (V s) ∧ (q s).re = Real.sinh (2 * Y s) / Dt (V s) ∧
      (q s).im = Real.sin (2 * X s) / Dt (V s) := fun s hs => radQ_exp (hY0 s hs) (hφZ s hs)
  obtain ⟨s₀, hs₀, hmin⟩ := isCompact_Icc.exists_isMinOn (nonempty_Icc.2 htt)
    ((contDiff_Dt.continuous.comp hVc).continuousOn (s := Icc (0 : ℝ) t))
  refine ⟨Dt (V s₀), (hfield s₀ hs₀).1, V, hVc, fun δ hδ hδm s hs => ?_, fun s hs => ⟨hmin hs, hY0 s hs⟩, ?_⟩
  · -- the integral equation
    have h2 : ∀ r ∈ uIcc (0 : ℝ) s, drift δ (V r) = ((q r).im / 2, -(q r).re / 2, -(q r).re ^ 2, 1) := by
      intro r hr
      rw [uIcc_of_le hs.1] at hr
      have hr' : r ∈ Icc (0 : ℝ) t := ⟨hr.1, hr.2.trans hs.2⟩
      obtain ⟨hD, e1, e2⟩ := hfield r hr'
      rw [drift_eq (by have := hY0 r hr'; simp only [hV]; linarith) (hY1 r hr') (hδm.trans (hmin hr')), e1, e2]
      refine Prod.ext ?_ (Prod.ext ?_ rfl)
      · simp only [hV]; rw [div_div, mul_comm (Dt _)]
      · simp only [hV]; rw [neg_div, neg_div, div_div, mul_comm (Dt _)]
    have h3 : ∀ r ∈ uIcc (0 : ℝ) s, HasDerivAt (fun r => ((b r / 2, -(a r) / 2, -(l r), r) : St))
        ((q r).im / 2, -(q r).re / 2, -(q r).re ^ 2, 1) r := fun r _ =>
      ((hint himc r).div_const 2).prodMk (((hint hrec r).neg.div_const 2).prodMk
        ((hint (hrec.pow 2) r).neg.prodMk (hasDerivAt_id r)))
    rw [intervalIntegral.integral_congr h2, intervalIntegral.integral_eq_sub_of_hasDerivAt h3
      (Continuous.intervalIntegrable ((himc.div_const 2).prodMk ((hrec.neg.div_const 2).prodMk
        ((hrec.pow 2).neg.prodMk continuous_const))) _ _)]
    simp only [ha, hb, hl, intervalIntegral.integral_same, hV, hX, hY, noise, hβ]
    refine Prod.ext ?_ (Prod.ext ?_ (Prod.ext ?_ ?_))
    · simp; ring
    · simp; ring
    · simp [hL]
    · simp [ht0]
  · -- the conformal radius
    have h2 : ∀ r ∈ Icc (0 : ℝ) t, HasDerivWithinAt
        (fun r => (1 - ‖y r‖ ^ 2) * Real.exp (l r - ∫ s in (0 : ℝ)..r, κ s)) 0 (Icc 0 (t : ℝ)) r := by
      intro r hr
      have h3 := ((hyder r hr).norm_sq.const_sub 1).mul ((hint (hrec.pow 2) r).sub (hint hκc r)).exp.hasDerivWithinAt
      refine h3.congr_deriv ?_
      have h4 : inner ℝ (y r) (y r * q r) = ‖y r‖ ^ 2 * (q r).re := by
        rw [Complex.inner]
        have : (y r * q r * starRingEnd ℂ (y r)).re = ‖y r‖ ^ 2 * (q r).re := by
          rw [mul_comm (y r) (q r), mul_assoc, Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.re_mul_ofReal]
          ring
        simpa using this
      have h5 : ‖φ r‖ = ‖y r‖ := by
        rw [hφe hr]; simp only [norm_mul, norm_cis, mul_one]
      have h6 := crad_rate (hφ1 r)
      rw [h5] at h6
      rw [h4]
      simp only [Pi.sub_apply, Pi.pow_apply]
      linear_combination Real.exp (l r - ∫ s in (0 : ℝ)..r, κ s) * h6
    have h3 := eq_of_deriv_zero h2 ⟨htt, le_rfl⟩
    simp only [hl, intervalIntegral.integral_same, sub_zero, Real.exp_zero, mul_one, hy.1] at h3
    have h4 : ‖deriv (radialMap W t) w‖ = Real.exp (∫ s in (0 : ℝ)..t, κ s) := by
      rw [radialMap_deriv_exp_integral hWc ⟨y, hy⟩, Complex.norm_exp]
      congr 1
      have h5 : ∫ s in (0 : ℝ)..t, radialDerivFactor (radialImageFactor W s w) =
          ∫ s in (0 : ℝ)..t, radialDerivFactor (φ s) := by
        refine intervalIntegral.integral_congr fun s hs => ?_
        rw [uIcc_of_le htt] at hs
        simp only [radialImageFactor, radialMap_toNNReal hy hs, hφe hs]
      rw [h5]
      exact (Complex.reCLM.intervalIntegral_comp_comm (hdc.intervalIntegrable _ _)).symm
    rw [h4, radialMap_eq hy, div_eq_iff (Real.exp_pos _).ne', ← h3]
    simp only [hV, hl]
    rw [mul_comm (Real.exp _) (_ * _), mul_assoc, mul_assoc, ← Real.exp_add, ← Real.exp_add]
    simp

end IGBlueprint.Lib.N39_2Fin
