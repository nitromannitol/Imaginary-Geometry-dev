import IGBlueprint.Lib.N1_1ItoCpt

/-! Smooth cutoffs for the martingale problem at a vanishing gap, IG.tex 320–335. -/
set_option autoImplicit false
noncomputable section
open MeasureTheory Filter Set Topology

namespace IGBlueprint.Lib.N1_1.GapCutoff

def profile (x : ℝ) : ℝ := x * Real.smoothTransition (x - 1)
def test (n : ℕ) (x : ℝ) : ℝ := profile ((n + 1 : ℝ) * x) / (n + 1 : ℝ)
def drift (b σ z : ℝ) : ℝ :=
  b * deriv profile z + σ^2 / 2 * z * deriv (deriv profile) z
def bracket (σ z : ℝ) : ℝ := σ^2 * (deriv profile z)^2

theorem smooth : ContDiff ℝ 3 profile := by
  unfold profile
  exact contDiff_id.mul (Real.smoothTransition.contDiff.comp (contDiff_id.sub contDiff_const))

theorem smooth_test (n : ℕ) : ContDiff ℝ 3 (test n) :=
  (smooth.comp (contDiff_const.mul contDiff_id)).div_const _

theorem first (n : ℕ) : deriv (test n) = fun x => deriv profile ((n + 1 : ℝ) * x) := by
  funext x
  have h := ((smooth.differentiable (by decide) _).hasDerivAt.comp x
    ((hasDerivAt_id' x).const_mul (n + 1 : ℝ))).div_const (n + 1 : ℝ)
  exact h.deriv.trans (by simp [show (n : ℝ) + 1 ≠ 0 by positivity])

theorem generator (n : ℕ) (b σ x : ℝ) :
    σ^2 / 2 * deriv (deriv (test n)) x + b * deriv (test n) x / x =
      drift b σ ((n + 1 : ℝ) * x) / x ∧
    σ^2 * (deriv (test n) x)^2 = bracket σ ((n + 1 : ℝ) * x) := by
  rw [first]
  refine ⟨?_,rfl⟩
  have hd : ContDiff ℝ 2 (deriv profile) := smooth.deriv'
  have h := (hd.differentiable (by decide) _).hasDerivAt.comp x
    ((hasDerivAt_id' x).const_mul (n + 1 : ℝ))
  rw [show deriv (fun y => deriv profile ((n + 1 : ℝ) * y)) x = _ from h.deriv]
  unfold drift
  by_cases hx : x = 0
  · subst x
    have he : profile =ᶠ[𝓝 0] fun _ => (0 : ℝ) := by
      filter_upwards [gt_mem_nhds zero_lt_one] with z hz
      simp [profile,Real.smoothTransition.zero_of_nonpos (sub_nonpos.mpr hz.le)]
    simp [he.deriv.deriv_eq]
  · field_simp
    ring

theorem above {z : ℝ} (hz : 2 < z) (b σ : ℝ) :
    profile z = z ∧ drift b σ z = b ∧ bracket σ z = σ^2 := by
  have he : profile =ᶠ[𝓝 z] (fun x => x) := by
    filter_upwards [lt_mem_nhds hz] with x hx
    simp [profile,Real.smoothTransition.one_of_one_le (show 1 ≤ x - 1 by linarith)]
  exact ⟨he.eq_of_nhds, by simp [drift,bracket,he.deriv_eq,he.deriv.deriv_eq]⟩

theorem below {z : ℝ} (hz : z < 1) (b σ : ℝ) :
    profile z = 0 ∧ drift b σ z = 0 ∧ bracket σ z = 0 := by
  have he : profile =ᶠ[𝓝 z] fun _ => (0 : ℝ) := by
    filter_upwards [gt_mem_nhds hz] with x hx
    simp [profile,Real.smoothTransition.zero_of_nonpos (sub_nonpos.mpr hx.le)]
  exact ⟨he.eq_of_nhds, by simp [drift,bracket,he.deriv_eq,he.deriv.deriv_eq]⟩

theorem continuous_coefficients (b σ : ℝ) : Continuous (drift b σ) ∧ Continuous (bracket σ) := by
  have hd : ContDiff ℝ 2 (deriv profile) := smooth.deriv'
  have hdd := hd.continuous_deriv (by decide)
  exact ⟨(continuous_const.mul hd.continuous).add
    ((continuous_const.mul continuous_id').mul hdd),continuous_const.mul (hd.continuous.pow 2)⟩

theorem bounds {g : ℝ → ℝ} {a : ℝ} (hg : Continuous g) (ha : ∀ z, 2 < z → g z = a) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ z, 0 ≤ z → ‖g z‖ ≤ C := by
  obtain ⟨K,hK⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := 2)).exists_bound_of_continuousOn
    hg.continuousOn
  refine ⟨max K ‖a‖,(norm_nonneg _).trans (le_max_right _ _),fun z hz => ?_⟩
  rcases le_or_gt z 2 with h | h
  · exact (hK _ ⟨hz,h⟩).trans (le_max_left _ _)
  · rw [ha _ h]
    exact le_max_right _ _

theorem eventually_above {x : ℝ} (hx : 0 < x) :
    ∀ᶠ n : ℕ in atTop, 2 < (n + 1 : ℝ) * x :=
  ((tendsto_atTop_add_const_right _ 1 tendsto_natCast_atTop_atTop).atTop_mul_const hx).eventually
    (eventually_gt_atTop 2)

theorem tendsto_test {x : ℝ} (hx : 0 ≤ x) :
    Tendsto (fun n => test n x) atTop (𝓝 x) := by
  refine tendsto_const_nhds.congr' ?_
  rcases hx.eq_or_lt with rfl | hp
  · exact Eventually.of_forall fun n => by simp [test,profile]
  filter_upwards [eventually_above hp] with n hn
  rw [test,(above hn 0 0).1,mul_div_cancel_left₀ _ (by positivity)]

theorem test_bound (n : ℕ) (x : ℝ) : |test n x| ≤ |x| := by
  have he : test n x = x * Real.smoothTransition ((n + 1 : ℝ) * x - 1) := by
    unfold test profile
    field_simp
  rw [he,abs_mul,abs_of_nonneg (Real.smoothTransition.nonneg _)]
  exact mul_le_of_le_one_right (abs_nonneg _) (Real.smoothTransition.le_one _)

variable {X : ℝ → ℝ} {T : ℝ}

theorem tendsto_weighted {g r : ℝ → ℝ} {a : ℝ} (hg : Continuous g)
    (ha : ∀ z, 2 < z → g z = a) (hX : Continuous X) (hn : ∀ s, 0 ≤ X s)
    (hT : 0 ≤ T) (hp : ∀ᵐ s ∂volume, 0 ≤ s → 0 < X s)
    (hr : IntervalIntegrable r volume 0 T) :
    Tendsto (fun n : ℕ => ∫ s in (0 : ℝ)..T, g ((n + 1 : ℝ) * X s) * r s)
      atTop (𝓝 (∫ s in (0 : ℝ)..T, a * r s)) := by
  obtain ⟨C,_,hC⟩ := bounds hg ha
  refine intervalIntegral.tendsto_integral_filter_of_dominated_convergence
    (fun s => C * ‖r s‖) (Eventually.of_forall fun n =>
      (hg.comp (continuous_const.mul hX)).aestronglyMeasurable.mul (by rw [uIoc_of_le hT]; exact hr.aestronglyMeasurable))
    (Eventually.of_forall fun n => Eventually.of_forall fun s _ => ?_) (hr.norm.const_mul C) ?_
  · rw [norm_mul]
    exact mul_le_mul_of_nonneg_right (hC _ (mul_nonneg (by positivity) (hn s))) (norm_nonneg _)
  · filter_upwards [hp] with s hs h
    rw [uIoc_of_le hT] at h
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_above (hs h.1.le)] with n hn'
    rw [ha _ hn']

theorem limits (b σ : ℝ) (hX : Continuous X) (hn : ∀ s, 0 ≤ X s)
    (hT : 0 ≤ T) (hp : ∀ᵐ s ∂volume, 0 ≤ s → 0 < X s)
    (hi : IntervalIntegrable (fun s => (X s)⁻¹) volume 0 T) :
    Tendsto (fun n : ℕ => ∫ s in (0 : ℝ)..T, drift b σ ((n + 1 : ℝ) * X s) / X s)
      atTop (𝓝 (∫ s in (0 : ℝ)..T, b / X s)) ∧
    Tendsto (fun n : ℕ => ∫ s in (0 : ℝ)..T, bracket σ ((n + 1 : ℝ) * X s))
      atTop (𝓝 (σ^2 * T)) := by
  obtain ⟨hd,hq⟩ := continuous_coefficients b σ
  constructor
  · simpa only [div_eq_mul_inv] using tendsto_weighted hd
      (fun _ h => (above h b σ).2.1) hX hn hT hp hi
  · simpa [mul_comm] using tendsto_weighted hq
      (fun _ h => (above h b σ).2.2) hX hn hT hp (r := fun _ => 1) intervalIntegrable_const

/-- Uniform estimates for both compensators, with no inverse lower bound on the gap. -/
theorem compensator_bounds (b σ : ℝ) :
    ∃ D Q : ℝ, 0 ≤ D ∧ 0 ≤ Q ∧ ∀ (X : ℝ → ℝ) (T : ℝ),
    (∀ s, 0 ≤ X s) → 0 ≤ T → IntervalIntegrable (fun s => (X s)⁻¹) volume 0 T →
    ∀ n : ℕ,
    ‖∫ s in (0 : ℝ)..T, drift b σ ((n + 1 : ℝ) * X s) / X s‖ ≤
      D * ∫ s in (0 : ℝ)..T, (X s)⁻¹ ∧
    ‖∫ s in (0 : ℝ)..T, bracket σ ((n + 1 : ℝ) * X s)‖ ≤ Q * T := by
  obtain ⟨hd,hq⟩ := continuous_coefficients b σ
  obtain ⟨D,hD,hDb⟩ := bounds hd (fun _ h => (above h b σ).2.1)
  obtain ⟨Q,hQ,hQb⟩ := bounds hq (fun _ h => (above h b σ).2.2)
  refine ⟨D,Q,hD,hQ,fun X T hn hT hi n => ⟨?_,?_⟩⟩
  · rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.norm_integral_le_of_norm_le hT
      (Eventually.of_forall fun s _ => ?_) (hi.const_mul D)
    rw [div_eq_mul_inv,norm_mul,Real.norm_eq_abs ((X s)⁻¹),abs_of_nonneg (inv_nonneg.mpr (hn s))]
    exact mul_le_mul_of_nonneg_right (hDb _ (mul_nonneg (by positivity) (hn _)))
      (inv_nonneg.mpr (hn _))
  · have hbound := intervalIntegral.norm_integral_le_of_norm_le_const (a := 0) (b := T)
      (f := fun s => bracket σ ((n + 1 : ℝ) * X s))
      (fun s _ => hQb _ (mul_nonneg (by positivity) (hn s)))
    simpa only [sub_zero,abs_of_nonneg hT] using hbound

end IGBlueprint.Lib.N1_1.GapCutoff
