import IGBlueprint.Geometry

/-! The Möbius map from the half plane to the disk with the two starts at `0` and `1`
and the pole at infinity. -/

namespace IGBlueprint.Lib.N27_3

open Set Metric Filter Topology Complex
open scoped ComplexConjugate

/-- The cotangent of half the angle of a point of the circle. -/
noncomputable def circleCot (w : ℂ) : ℝ := ((1 + w) / (1 - w)).im

noncomputable def startTau (x y c : ℂ) : ℂ :=
  if circleCot (y / c) < circleCot (x / c) then
    ⟨circleCot (x / c) / (circleCot (x / c) - circleCot (y / c)),
      1 / (circleCot (x / c) - circleCot (y / c))⟩
  else I

noncomputable def startMob (c τ z : ℂ) : ℂ := c * (z - τ) / (z - conj τ)

theorem startTau_im_pos (x y c : ℂ) : 0 < (startTau x y c).im := by
  unfold startTau
  split_ifs with h
  · exact div_pos one_pos (sub_pos.2 h)
  · simp

theorem measurable_circleCot : Measurable circleCot := by
  unfold circleCot
  exact Complex.measurable_im.comp
    ((measurable_const.add measurable_id).div (measurable_const.sub measurable_id))

theorem measurable_startTau {Ω : Type*} [MeasurableSpace Ω] {x y : Ω → ℂ}
    (hx : Measurable x) (hy : Measurable y) (c : ℂ) :
    Measurable fun r => startTau (x r) (y r) c := by
  have h1 : Measurable fun r => circleCot (x r / c) :=
    measurable_circleCot.comp (hx.div_const c)
  have h2 : Measurable fun r => circleCot (y r / c) :=
    measurable_circleCot.comp (hy.div_const c)
  unfold startTau
  refine Measurable.ite (measurableSet_lt h2 h1) ?_ measurable_const
  exact measurableEquivRealProd.symm.measurable.comp
    ((h1.div (h1.sub h2)).prodMk (measurable_const.div (h1.sub h2)))

theorem circleCot_spec {w : ℂ} (hw : ‖w‖ = 1) (h1 : w ≠ 1) :
    (1 + w) / (1 - w) = (circleCot w : ℂ) * I := by
  have h0 : 1 - w ≠ 0 := sub_ne_zero.2 (Ne.symm h1)
  have hre : ((1 + w) / (1 - w)).re = 0 := by
    have hn : w.re * w.re + w.im * w.im = 1 := by
      rw [← normSq_apply, normSq_eq_norm_sq, hw, one_pow]
    rw [div_re, ← add_div]
    simp only [add_re, sub_re, one_re, add_im, sub_im, one_im, zero_add, zero_sub]
    rw [show (1 + w.re) * (1 - w.re) + w.im * -w.im = 0 by linear_combination -hn, zero_div]
  exact Complex.ext (by simp [hre]) (by simp [circleCot])

theorem circleCot_injOn {w w' : ℂ} (hw : ‖w‖ = 1) (h1 : w ≠ 1) (hw' : ‖w'‖ = 1)
    (h1' : w' ≠ 1) (h : circleCot w = circleCot w') : w = w' := by
  have h0 : 1 - w ≠ 0 := sub_ne_zero.2 (Ne.symm h1)
  have h0' : 1 - w' ≠ 0 := sub_ne_zero.2 (Ne.symm h1')
  have he : (1 + w) / (1 - w) = (1 + w') / (1 - w') := by
    rw [circleCot_spec hw h1, circleCot_spec hw' h1', h]
  rw [div_eq_div_iff h0 h0'] at he
  linear_combination he / 2

theorem sub_conj_ne_zero {τ z : ℂ} (hτ : 0 < τ.im) (hz : 0 ≤ z.im) : z - conj τ ≠ 0 := by
  intro h
  have := congrArg Complex.im (sub_eq_zero.1 h)
  rw [conj_im] at this
  linarith

theorem continuousOn_startMob {c τ : ℂ} (hτ : 0 < τ.im) :
    ContinuousOn (startMob c τ) {z | 0 ≤ z.im} :=
  (continuous_const.mul (continuous_id.sub continuous_const)).continuousOn.div
    (continuous_id.sub continuous_const).continuousOn fun _ hz => sub_conj_ne_zero hτ hz

theorem differentiableOn_startMob {c τ : ℂ} (hτ : 0 < τ.im) :
    DifferentiableOn ℂ (startMob c τ) H := fun _ hz =>
  (((differentiableAt_id.sub_const τ).const_mul c).div
    (differentiableAt_id.sub_const (conj τ))
    (sub_conj_ne_zero hτ (le_of_lt hz))).differentiableWithinAt

theorem bijOn_startMob {c τ : ℂ} (hc : ‖c‖ = 1) (hτ : 0 < τ.im) :
    BijOn (startMob c τ) H D := by
  have hc0 : c ≠ 0 := norm_ne_zero_iff.1 (by rw [hc]; exact one_ne_zero)
  have hH : ∀ z, z ∈ H ↔ 0 < z.im := fun z => Iff.rfl
  have hD : ∀ v, v ∈ D ↔ ‖v‖ < 1 := fun v => mem_ball_zero_iff
  have hτ2 : τ - conj τ ≠ 0 := sub_conj_ne_zero hτ hτ.le
  refine ⟨fun z hz => ?_, fun z hz z' hz' h => ?_, fun v hv => ?_⟩
  · have hz0 := (hH z).1 hz
    have hne := sub_conj_ne_zero (z := z) hτ hz0.le
    rw [hD, startMob, norm_div, norm_mul, hc, one_mul, div_lt_one (norm_pos_iff.2 hne),
      ← sq_lt_sq₀ (norm_nonneg _) (norm_nonneg _), ← normSq_eq_norm_sq, ← normSq_eq_norm_sq]
    simp only [normSq_apply, sub_re, sub_im, conj_re, conj_im]
    nlinarith [mul_pos hz0 hτ]
  · have hne := sub_conj_ne_zero (z := z) hτ (le_of_lt hz)
    have hne' := sub_conj_ne_zero (z := z') hτ (le_of_lt hz')
    rw [startMob, startMob, div_eq_div_iff hne hne'] at h
    have h' : c * ((τ - conj τ) * (z - z')) = 0 := by linear_combination h
    exact sub_eq_zero.1 ((mul_eq_zero.1 ((mul_eq_zero.1 h').resolve_left hc0)).resolve_left hτ2)
  · have hv1 := (hD v).1 hv
    have hcv : c - v ≠ 0 := fun h => by
      rw [← sub_eq_zero.1 h, hc] at hv1
      exact lt_irrefl _ hv1
    set z := (c * τ - v * conj τ) / (c - v) with hz
    have hzc : z * (c - v) = c * τ - v * conj τ := div_mul_cancel₀ _ hcv
    have him : 0 < z.im := by
      have hns : 0 < normSq (c - v) := normSq_pos.2 hcv
      have hnum : z.im * normSq (c - v) = τ.im * (normSq c - normSq v) := by
        have : z * (normSq (c - v) : ℂ) = (c * τ - v * conj τ) * conj (c - v) := by
          rw [← mul_conj, ← hzc, mul_assoc]
        have := congrArg Complex.im this
        rw [im_mul_ofReal] at this
        rw [this]
        simp only [normSq_apply, map_sub, mul_im, mul_re, sub_re, sub_im, conj_re, conj_im]
        ring
      have hc1 : normSq c = 1 := by rw [normSq_eq_norm_sq, hc, one_pow]
      have hv2 : normSq v < 1 := by
        rw [normSq_eq_norm_sq]
        nlinarith [norm_nonneg v]
      exact pos_of_mul_pos_left (hnum ▸ mul_pos hτ (by linarith)) hns.le
    refine ⟨z, him, ?_⟩
    rw [startMob, div_eq_iff (sub_conj_ne_zero hτ him.le)]
    linear_combination hzc

/-- The two boundary points are the values at `0` and `1`. -/
theorem startMob_values {x y c : ℂ} (hx : ‖x‖ = 1) (hy : ‖y‖ = 1) (hc : ‖c‖ = 1)
    (hxc : x ≠ c) (hyc : y ≠ c) (h : circleCot (y / c) < circleCot (x / c)) :
    startMob c (startTau x y c) 0 = x ∧ startMob c (startTau x y c) 1 = y := by
  have hc0 : c ≠ 0 := norm_ne_zero_iff.1 (by rw [hc]; exact one_ne_zero)
  set τ := startTau x y c with hτ
  have hτp : 0 < τ.im := startTau_im_pos x y c
  set a := circleCot (x / c) with ha
  set b := circleCot (y / c) with hb
  have hab : (a : ℂ) - b ≠ 0 := by
    rw [← ofReal_sub]
    exact ofReal_ne_zero.2 (sub_pos.2 h).ne'
  have hτv : τ = ((a : ℂ) + I) / (a - b) := by
    rw [hτ, startTau, if_pos h, ← ha, ← hb]
    apply Complex.ext
    · rw [← ofReal_sub, div_ofReal_re]
      simp
    · rw [← ofReal_sub, div_ofReal_im]
      simp
  have hτc : conj τ = ((a : ℂ) - I) / (a - b) := by
    simp only [hτv, map_div₀, map_add, map_sub, conj_ofReal, conj_I, ← sub_eq_add_neg]
  have spec : ∀ w : ℂ, ‖w‖ = 1 → w ≠ c →
      c + w = (circleCot (w / c) : ℂ) * I * (c - w) := by
    intro w hw hwc
    have h1 : w / c ≠ 1 := fun e => hwc ((div_eq_one_iff_eq hc0).1 e)
    have h0 : 1 - w / c ≠ 0 := sub_ne_zero.2 (Ne.symm h1)
    have e := circleCot_spec (by rw [norm_div, hw, hc, div_one]) h1
    rw [div_eq_iff h0] at e
    have e' := congrArg (fun t => c * t) e
    have hcw : c * (w / c) = w := mul_div_cancel₀ _ hc0
    linear_combination e' - ((circleCot (w / c) : ℂ) * I + 1) * hcw
  have sx := spec x hx hxc
  have sy := spec y hy hyc
  rw [← ha] at sx
  rw [← hb] at sy
  have ex : c * ((a : ℂ) + I) = x * ((a : ℂ) - I) := by
    linear_combination (I : ℂ) * sx + ((a : ℂ) * (c - x)) * I_sq
  have ey : c * ((b : ℂ) + I) = y * ((b : ℂ) - I) := by
    linear_combination (I : ℂ) * sy + ((b : ℂ) * (c - y)) * I_sq
  have h1 : (1 : ℂ) - ((a : ℂ) + I) / (a - b) = -((b : ℂ) + I) / (a - b) := by
    rw [eq_div_iff hab, sub_mul, div_mul_cancel₀ _ hab]
    ring
  have h2 : (1 : ℂ) - ((a : ℂ) - I) / (a - b) = -((b : ℂ) - I) / (a - b) := by
    rw [eq_div_iff hab, sub_mul, div_mul_cancel₀ _ hab]
    ring
  constructor
  · rw [startMob, div_eq_iff (sub_conj_ne_zero hτp (by simp)), hτc, hτv, zero_sub,
      zero_sub, mul_neg, mul_neg, neg_inj, ← mul_div_assoc, ← mul_div_assoc, ex]
  · rw [startMob, div_eq_iff (sub_conj_ne_zero hτp (by simp)), hτc, hτv, h1, h2,
      ← mul_div_assoc, ← mul_div_assoc, mul_neg, mul_neg, ey]

end IGBlueprint.Lib.N27_3
