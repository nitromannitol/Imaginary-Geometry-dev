import InteractingSLE.Spec.Sec4.Aux25Scale

set_option autoImplicit false
noncomputable section

open Set MeasureTheory
open scoped ContDiff

namespace IGBlueprint.Lib.N2_4

open InteractingSLE.Aux25

/-- The integrand that compensates the loss of the difference between the passive and force gaps. -/
def exposureSource (α β y : ℝ) : ℝ := y ^ (α - 1) * (1 - y) ^ (-β - 2)

theorem intervalIntegrable_exposureSource {α β r : ℝ} (hα : 0 < α) (hr : r ∈ Ioo 0 1) :
    IntervalIntegrable (exposureSource α β) volume 0 r := by
  have hp : IntervalIntegrable (fun y : ℝ => y ^ (α - 1)) volume 0 r :=
    intervalIntegral.intervalIntegrable_rpow' (by linarith)
  have hc : ContinuousOn (fun y : ℝ => (1 - y) ^ (-β - 2)) (uIcc 0 r) := by
    rw [uIcc_of_le hr.1.le]
    exact (continuousOn_const.sub continuousOn_id).rpow_const fun y hy =>
      Or.inl (sub_pos.2 (hy.2.trans_lt hr.2)).ne'
  exact hp.mul_continuousOn hc

theorem continuousOn_exposureSource (α β : ℝ) :
    ContinuousOn (exposureSource α β) (Ioo 0 1) := fun r hr => by
  refine ContinuousAt.continuousWithinAt ?_
  exact (Real.continuousAt_rpow_const _ _ (Or.inl hr.1.ne')).mul
    ((Real.continuousAt_rpow_const _ _ (Or.inl (sub_pos.2 hr.2).ne')).comp
      (continuous_const.sub continuous_id).continuousAt)

theorem source_between {α β u v : ℝ} (hu : u ∈ Ioo 0 1) (hv : v ∈ Ioo 0 1) :
    IntervalIntegrable (exposureSource α β) volume u v :=
  ((continuousOn_exposureSource α β).mono fun _ h => by
    rw [uIcc] at h
    exact ⟨(lt_min hu.1 hv.1).trans_le h.1,h.2.trans_lt (max_lt hu.2 hv.2)⟩).intervalIntegrable

/-- The derivative of the corrector as a function of the ratio of the two gaps. -/
def exposureSlope (q α β a r : ℝ) : ℝ :=
  -(4 / q) * (scaleDens α β r * ∫ y in a..r, exposureSource α β y)

theorem hasDerivAt_exposureSlope {q α β a r : ℝ} (ha : a ∈ Ioo 0 1) (hr : r ∈ Ioo 0 1) :
    HasDerivAt (exposureSlope q α β a)
      (exposureSlope q α β a r * (-α / r - β / (1 - r)) -
        4 / (q * r * (1 - r) ^ 2)) r := by
  have h₁ : 0 < 1 - r := sub_pos.2 hr.2
  have hc := (continuousOn_exposureSource α β).continuousAt (isOpen_Ioo.mem_nhds hr)
  have hi := intervalIntegral.integral_hasDerivAt_right
    (source_between (α := α) (β := β) ha hr)
    ((continuousOn_exposureSource α β).stronglyMeasurableAtFilter isOpen_Ioo r hr) hc
  have hs := hasDerivAt_scaleDens (α := α) (β := β) hr
  refine ((hs.mul hi).const_mul (-(4 / q))).congr_deriv ?_
  have hprod : scaleDens α β r * exposureSource α β r = (r * (1 - r) ^ 2)⁻¹ := by
    unfold scaleDens exposureSource
    calc
      _ = (r ^ (-α) * r ^ (α - 1)) * ((1 - r) ^ β * (1 - r) ^ (-β - 2)) := by ring
      _ = r ^ (-1 : ℝ) * (1 - r) ^ (-2 : ℝ) := by
        rw [← Real.rpow_add hr.1, ← Real.rpow_add h₁]
        congr 2 <;> ring
      _ = _ := by rw [Real.rpow_neg hr.1.le, Real.rpow_neg h₁.le, Real.rpow_one,
        Real.rpow_two, mul_inv]
  simp only [exposureSlope, hprod, div_eq_mul_inv, mul_inv]
  ring

/-- The corrected logarithm of the distance between the force and passive points has zero
drift. The generator is written in units of the squared passive gap. -/
theorem exposureSlope_generator {q ρ a r : ℝ} (hq : 0 < q) (ha : a ∈ Ioo 0 1) (hr : r ∈ Ioo 0 1) :
    let α := 2 * (2 + ρ) / q
    let β := 2 * (4 + ρ - q) / q
    let p := exposureSlope q α β a
    (q / 2) * (1 - r) ^ 2 * deriv p r +
      ((2 + ρ) / r - ρ - q + (q - 2) * r) * p r + 2 / r = 0 := by
  dsimp only
  rw [(hasDerivAt_exposureSlope (q := q) ha hr).deriv]
  have h₁ : 1 - r ≠ 0 := (sub_pos.2 hr.2).ne'
  field_simp [hq.ne', hr.1.ne', h₁]
  ring

/-- Integrating the source from the interior also works for a nonpositive
force exponent. The singularity of the resulting slope is integrable. -/
theorem exposureSlope_bounded {q α β a : ℝ} (hq : 0 < q) (hα : α < 1)
    (ha : a ∈ Ioo 0 1) :
    ∃ p C : ℝ, p < 1 ∧ 0 ≤ C ∧
      ∀ r ∈ Ioc 0 a, |exposureSlope q α β a r| ≤ C * r ^ (-p) := by
  obtain ⟨p,hp,hp1⟩ := exists_between (max_lt hα zero_lt_one)
  have hp0 : 0 < p := (le_max_right _ _).trans_lt hp
  have hpa : α < p := (le_max_left _ _).trans_lt hp
  let K := ∫ s in (0 : ℝ)..a, exposureSource p β s
  have hK : 0 ≤ K := intervalIntegral.integral_nonneg ha.1.le fun s hs =>
    mul_nonneg (Real.rpow_nonneg hs.1 _) (Real.rpow_nonneg (sub_nonneg.2 (hs.2.trans ha.2.le)) _)
  have hc : ContinuousOn (fun y : ℝ => (1 - y) ^ β) (Icc 0 a) :=
    (continuousOn_const.sub continuousOn_id).rpow_const fun y hy =>
      Or.inl (sub_pos.2 (hy.2.trans_lt ha.2)).ne'
  obtain ⟨w, hw, hV⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.2 ha.1.le) hc
  let V := (1 - w) ^ β
  have hV0 : 0 ≤ V := Real.rpow_nonneg (sub_nonneg.2 (hw.2.trans ha.2.le)) _
  refine ⟨p,4 / q * V * K,hp1,by positivity,fun r hr => ?_⟩
  have hr' : r ∈ Ioo 0 1 := ⟨hr.1,hr.2.trans_lt ha.2⟩
  have hsrc (s : ℝ) (hs : s ∈ Icc 0 a) : 0 ≤ exposureSource p β s :=
    mul_nonneg (Real.rpow_nonneg hs.1 _) (Real.rpow_nonneg (sub_nonneg.2 (hs.2.trans ha.2.le)) _)
  have hle : (∫ s in r..a, exposureSource p β s) ≤ K := by
    unfold K
    rw [← intervalIntegral.integral_add_adjacent_intervals
      (intervalIntegrable_exposureSource (β := β) hp0 hr') (source_between hr' ha)]
    exact le_add_of_nonneg_left (intervalIntegral.integral_nonneg hr.1.le fun s hs =>
      hsrc s ⟨hs.1,hs.2.trans hr.2⟩)
  have hi : (∫ s in r..a, exposureSource α β s) ≤ r ^ (α-p) * K := by
    refine le_trans ?_ (mul_le_mul_of_nonneg_left hle (Real.rpow_nonneg hr.1.le (α-p)))
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_mono_on hr.2 (source_between hr' ha)
      ((source_between hr' ha).const_mul _) ?_
    intro s hs
    have hs0 := hr.1.trans_le hs.1
    calc
      _ = s ^ (α-p) * exposureSource p β s := by
        rw [exposureSource, exposureSource, ← mul_assoc, ← Real.rpow_add hs0]
        congr 2 <;> ring
      _ ≤ _ := mul_le_mul_of_nonneg_right
        (Real.rpow_le_rpow_of_nonpos hr.1 hs.1 (sub_nonpos.2 hpa.le))
        (hsrc s ⟨hs0.le,hs.2⟩)
  have hi0 : 0 ≤ ∫ s in r..a, exposureSource α β s :=
    intervalIntegral.integral_nonneg hr.2 fun s hs => mul_nonneg
      (Real.rpow_nonneg (hr.1.le.trans hs.1) _)
      (Real.rpow_nonneg (sub_nonneg.2 (hs.2.trans ha.2.le)) _)
  have hs : scaleDens α β r ≤ r ^ (-α) * V :=
    mul_le_mul_of_nonneg_left (hV ⟨hr.1.le,hr.2⟩) (Real.rpow_nonneg hr.1.le _)
  rw [exposureSlope,intervalIntegral.integral_symm, mul_neg, neg_mul_neg,
    abs_of_nonneg (mul_nonneg (by positivity)
      (mul_nonneg (scaleDens_nonneg ⟨hr.1.le,hr'.2.le⟩) hi0))]
  calc
    _ ≤ 4 / q * ((r ^ (-α) * V) * (r ^ (α-p) * K)) :=
      mul_le_mul_of_nonneg_left (mul_le_mul hs hi hi0
        (mul_nonneg (Real.rpow_nonneg hr.1.le _) hV0)) (by positivity)
    _ = 4 / q * V * K * (r ^ (-α) * r ^ (α-p)) := by ring
    _ = _ := by rw [← Real.rpow_add hr.1,show -α+(α-p) = -p by ring]

/-- The corrector based at an interior ratio `a`. -/
def exposureCorrector (q α β a r : ℝ) : ℝ := ∫ y in a..r, exposureSlope q α β a y

theorem continuousOn_exposureSlope {q α β a : ℝ} (ha : a ∈ Ioo 0 1) :
    ContinuousOn (exposureSlope q α β a) (Ioo 0 1) :=
  fun _ hr => (hasDerivAt_exposureSlope ha hr).continuousAt.continuousWithinAt

theorem intervalIntegrable_exposureSlope {q α β b a r : ℝ} (hb : b ∈ Ioo 0 1) (ha : a ∈ Ioo 0 1)
    (hr : r ∈ Ioo 0 1) : IntervalIntegrable (exposureSlope q α β b) volume a r :=
  ((continuousOn_exposureSlope hb).mono fun y hy => by
    rw [uIcc] at hy
    exact ⟨(lt_min ha.1 hr.1).trans_le hy.1, hy.2.trans_lt (max_lt ha.2 hr.2)⟩).intervalIntegrable

theorem hasDerivAt_exposureCorrector {q α β a r : ℝ}
    (ha : a ∈ Ioo 0 1) (hr : r ∈ Ioo 0 1) :
    HasDerivAt (exposureCorrector q α β a) (exposureSlope q α β a r) r :=
  intervalIntegral.integral_hasDerivAt_right (intervalIntegrable_exposureSlope ha ha hr)
    ((continuousOn_exposureSlope ha).stronglyMeasurableAtFilter isOpen_Ioo r hr)
    ((hasDerivAt_exposureSlope ha hr).continuousAt)

theorem contDiffOn_exposureCorrector {q α β a : ℝ} (hq : q ≠ 0) (ha : a ∈ Ioo 0 1) :
    ContDiffOn ℝ 3 (exposureCorrector q α β a) (Ioo 0 1) := by
  have hStep {n : ℕ∞ω} (hn : n ≠ ω) (hSlope : ContDiffOn ℝ n (exposureSlope q α β a) (Ioo 0 1)) :
      ContDiffOn ℝ (n + 1) (exposureSlope q α β a) (Ioo 0 1) := by
    rw [contDiffOn_succ_iff_deriv_of_isOpen isOpen_Ioo]
    refine ⟨fun r hr => (hasDerivAt_exposureSlope ha hr).differentiableAt.differentiableWithinAt,
      fun heq => (hn heq).elim, ?_⟩
    refine ContDiffOn.congr ?_ (fun r hr => (hasDerivAt_exposureSlope ha hr).deriv)
    have h₁ : ContDiffOn ℝ n (fun r : ℝ => 1 - r) (Ioo 0 1) := by fun_prop
    have hd₁ : ∀ r ∈ Ioo (0 : ℝ) 1, 1 - r ≠ 0 := fun r hr => (sub_pos.2 hr.2).ne'
    have hd₂ : ∀ r ∈ Ioo (0 : ℝ) 1, r ≠ 0 := fun r hr => hr.1.ne'
    exact (hSlope.mul
      ((contDiffOn_const.div contDiffOn_id hd₂).sub (contDiffOn_const.div h₁ hd₁))).sub
      (contDiffOn_const.div ((contDiffOn_const.mul contDiffOn_id).mul (h₁.pow 2))
        (fun r hr => mul_ne_zero (mul_ne_zero hq (hd₂ r hr)) (pow_ne_zero 2 (hd₁ r hr))))
  have hSlope₁ : ContDiffOn ℝ 1 (exposureSlope q α β a) (Ioo 0 1) := by
    rw [show (1 : ℕ∞ω) = 0 + 1 by norm_num]
    exact hStep (by simp) (contDiffOn_zero.2 (continuousOn_exposureSlope ha))
  have hSlope₂ : ContDiffOn ℝ 2 (exposureSlope q α β a) (Ioo 0 1) := by
    rw [show (2 : ℕ∞ω) = 1 + 1 by norm_num]
    exact hStep (by simp) hSlope₁
  rw [show (3 : ℕ∞ω) = 2 + 1 by norm_num, contDiffOn_succ_iff_deriv_of_isOpen isOpen_Ioo]
  exact ⟨fun r hr => (hasDerivAt_exposureCorrector ha hr).differentiableAt.differentiableWithinAt,
    by simp, hSlope₂.congr (fun r hr => (hasDerivAt_exposureCorrector ha hr).deriv)⟩

/-- Below a fixed barrier strictly below one, the corrector stays bounded even when the
force gap vanishes. -/
theorem exposureCorrector_bounded {q α β a : ℝ} (hq : 0 < q) (hα : α < 1) (ha : a ∈ Ioo 0 1) :
    ∃ C : ℝ, ∀ r ∈ Ioc 0 a, |exposureCorrector q α β a r| ≤ C := by
  obtain ⟨p,C,hp,hC,hbound⟩ := exposureSlope_bounded (β := β) hq hα ha
  refine ⟨∫ s in (0 : ℝ)..a, C * s ^ (-p), fun r hr => ?_⟩
  have hri : r ∈ Ioo 0 1 := ⟨hr.1, hr.2.trans_lt ha.2⟩
  have hint (u v : ℝ) : IntervalIntegrable (fun s => C * s ^ (-p)) volume u v :=
    (intervalIntegral.intervalIntegrable_rpow' (by linarith)).const_mul C
  rw [exposureCorrector, intervalIntegral.integral_symm, abs_neg]
  calc
    _ ≤ ∫ y in r..a, |exposureSlope q α β a y| := by
      simpa only [Real.norm_eq_abs] using
        intervalIntegral.norm_integral_le_integral_norm (f := exposureSlope q α β a) hr.2
    _ ≤ ∫ s in r..a, C * s ^ (-p) :=
      intervalIntegral.integral_mono_on hr.2 (intervalIntegrable_exposureSlope ha hri ha).abs
        (hint r a) fun s hs => hbound s ⟨hr.1.trans_le hs.1,hs.2⟩
    _ ≤ _ := by
      rw [← intervalIntegral.integral_add_adjacent_intervals (hint 0 r) (hint r a)]
      exact le_add_of_nonneg_left (intervalIntegral.integral_nonneg hr.1.le fun s hs =>
        mul_nonneg hC (Real.rpow_nonneg hs.1 _))

/-- The chordal scale function is unbounded at one when the force weight is at or below
the exact-landing threshold. The logarithmic comparison includes the critical case. -/
theorem exists_le_scaleFn {α β : ℝ} (hβ : β ≤ -1) (M : ℝ) :
    ∃ r ∈ Ioo (0 : ℝ) 1, M ≤ scaleFn α β r := by
  let D := (1/2 : ℝ) ^ |α|
  have hD : 0 < D := by unfold D; positivity
  let m := max (M / D) 0
  let r : ℝ := 1 - Real.exp (-m) / 2
  have hepos := Real.exp_pos (-m)
  have he1 : Real.exp (-m) ≤ 1 := by
    rw [← Real.exp_zero, Real.exp_le_exp]
    exact neg_nonpos.2 (le_max_right (M/D) 0)
  have hr0 : 1 / 2 ≤ r := by dsimp [r]; linarith
  have hr1 : r < 1 := by dsimp [r]; linarith
  have hr : r ∈ Ioo (0 : ℝ) 1 := ⟨by linarith, hr1⟩
  refine ⟨r, hr, ?_⟩
  have hsmall : ∀ y ∈ Icc (1 / 2 : ℝ) r, 0 < 1 - y := fun y hy =>
    sub_pos.2 (hy.2.trans_lt hr1)
  have hint : IntervalIntegrable (fun y : ℝ => (1 - y)⁻¹) volume (1 / 2) r :=
    ((continuousOn_const.sub continuousOn_id).inv₀ fun y hy =>
      (hsmall y (by rwa [uIcc_of_le hr0] at hy)).ne').intervalIntegrable
  have hlower : D * (∫ y in (1 / 2 : ℝ)..r, (1 - y)⁻¹) ≤ scaleFn α β r := by
    rw [← intervalIntegral.integral_const_mul]
    unfold scaleFn
    apply intervalIntegral.integral_mono_on hr0 (hint.const_mul D)
      (intervalIntegrable_scaleDens ⟨by norm_num, by norm_num⟩ hr)
    intro y hy
    have hy0 : 0 < y := by linarith [hy.1]
    have hy1 : y ≤ 1 := (hy.2.trans_lt hr1).le
    have hyα : D ≤ y ^ (-α) :=
      (Real.rpow_le_rpow (by norm_num) hy.1 (abs_nonneg α)).trans
        (Real.rpow_le_rpow_of_exponent_ge hy0 hy1 (neg_le_abs α))
    have hyβ : (1 - y)⁻¹ ≤ (1 - y) ^ β := by
      simpa only [Real.rpow_neg (hsmall y hy).le, Real.rpow_one] using
        Real.rpow_le_rpow_of_exponent_ge (hsmall y hy) (by linarith) hβ
    unfold scaleDens
    exact mul_le_mul hyα hyβ (inv_nonneg.2 (hsmall y hy).le) (Real.rpow_nonneg hy0.le _)
  refine le_trans ?_ hlower
  rw [intervalIntegral.integral_comp_sub_left (f := fun y : ℝ => y⁻¹) 1,
    integral_inv_of_pos (sub_pos.2 hr1) (by norm_num : (0 : ℝ) < 1 - 1 / 2)]
  have heq : (1 - 1 / 2 : ℝ) / (1 - r) = Real.exp m := by
    rw [show (1 - r : ℝ) = Real.exp (-m) / 2 by dsimp [r]; ring, Real.exp_neg]
    field_simp
    <;> ring
  rw [heq, Real.log_exp,mul_comm]
  exact (div_le_iff₀ hD).1 (le_max_left _ _)

/-- Fixing the additive constant at zero gives a nonnegative scale on the whole gap interval. -/
def scaleFromZero (α β r : ℝ) : ℝ := ∫ y in (0 : ℝ)..r, scaleDens α β y

theorem intervalIntegrable_scaleDens_zero {α β r : ℝ} (hα : α < 1) (hr : r ∈ Ioo 0 1) :
    IntervalIntegrable (scaleDens α β) volume 0 r := by
  have hp : IntervalIntegrable (fun y : ℝ => y ^ (-α)) volume 0 r :=
    intervalIntegral.intervalIntegrable_rpow' (by linarith)
  have hc : ContinuousOn (fun y : ℝ => (1 - y) ^ β) (uIcc 0 r) := by
    rw [uIcc_of_le hr.1.le]
    exact (continuousOn_const.sub continuousOn_id).rpow_const fun y hy =>
      Or.inl (sub_pos.2 (hy.2.trans_lt hr.2)).ne'
  exact hp.mul_continuousOn hc

theorem scaleFromZero_eq {α β r : ℝ} (hα : α < 1) (hr : r ∈ Ioo 0 1) :
    scaleFromZero α β r = scaleFromZero α β (1 / 2) + scaleFn α β r := by
  exact (intervalIntegral.integral_add_adjacent_intervals
    (intervalIntegrable_scaleDens_zero hα ⟨by norm_num, by norm_num⟩)
    (intervalIntegrable_scaleDens ⟨by norm_num, by norm_num⟩ hr)).symm

theorem scaleFromZero_nonneg {α β r : ℝ} (hr : r ∈ Icc 0 1) : 0 ≤ scaleFromZero α β r :=
  intervalIntegral.integral_nonneg hr.1 fun y hy => scaleDens_nonneg ⟨hy.1, hy.2.trans hr.2⟩

theorem exists_le_scaleFromZero {α β : ℝ} (hα : α < 1) (hβ : β ≤ -1) (M : ℝ) :
    ∃ r ∈ Ioo (0 : ℝ) 1, M ≤ scaleFromZero α β r := by
  obtain ⟨r, hr, hM⟩ := exists_le_scaleFn (α := α) hβ (M - scaleFromZero α β (1 / 2))
  exact ⟨r, hr, by rw [scaleFromZero_eq hα hr]; linarith⟩

end IGBlueprint.Lib.N2_4
