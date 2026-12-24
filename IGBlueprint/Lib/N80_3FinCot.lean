import IGBlueprint.Radial

/-!
# Node 80.3: a path driven by the cotangent spends time away from both ends

`mid_time`: a path `g` in `[0,2π]` whose increments differ from `α ∫ cot (g/2)` by at most 1 spends, before time `τ`, a time at least `κ`
in `[δ, 2π-δ]`; `δ` and `κ` depend on `α`, `τ` only. No stochastic calculus: near an end the cotangent is large, so the path cannot stay there;
after a visit of `π` the path stays near `π` for a time.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology
open scoped NNReal ENNReal Real

namespace IGBlueprint.Lib.N80_3Fin

/-- Paths in `[0,2π]` driven by the cotangent, with noise of oscillation at most 1 up to the time `τ`. -/
structure CotPath (α τ : ℝ) (g : ℝ → ℝ) : Prop where
  cont : Continuous g
  mem : ∀ t, g t ∈ Icc 0 (2 * π)
  int : ∀ s ∈ Icc 0 τ, ∀ t ∈ Icc 0 τ, IntervalIntegrable (fun u => Real.cot (g u / 2)) volume s t
  eq : ∀ s ∈ Icc 0 τ, ∀ t ∈ Icc 0 τ, |g t - g s - α * ∫ u in s..t, Real.cot (g u / 2)| ≤ 1

theorem cot_flip (x : ℝ) : Real.cot ((2 * π - x) / 2) = -Real.cot (x / 2) := by
  rw [show (2 * π - x) / 2 = π - x / 2 by ring, Real.cot_eq_cos_div_sin, Real.cot_eq_cos_div_sin, Real.cos_pi_sub, Real.sin_pi_sub, neg_div]

theorem CotPath.flip {α τ : ℝ} {g : ℝ → ℝ} (h : CotPath α τ g) : CotPath α τ fun t => 2 * π - g t := by
  refine ⟨continuous_const.sub h.cont, fun t => ⟨by linarith [(h.mem t).2], by linarith [(h.mem t).1]⟩, fun s hs t ht => ?_, fun s hs t ht => ?_⟩
  · simp only [cot_flip]; exact (h.int s hs t ht).neg
  · simp only [cot_flip, intervalIntegral.integral_neg]
    have := h.eq s hs t ht
    rw [← abs_neg] at this
    convert this using 2
    ring

theorem cot_nonneg {y : ℝ} (h0 : 0 ≤ y) (h1 : y ≤ π) : 0 ≤ Real.cot (y / 2) := by
  rw [Real.cot_eq_cos_div_sin]
  exact div_nonneg (Real.cos_nonneg_of_mem_Icc ⟨by linarith, by linarith⟩) (Real.sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith))

theorem cot_large {N y : ℝ} (hN : 0 < N) (h0 : 0 < y) (h1 : y < 2 * Real.arctan N⁻¹) : N ≤ Real.cot (y / 2) := by
  have h2 : y / 2 < π / 2 := by linarith [Real.arctan_lt_pi_div_two N⁻¹]
  have h3 : Real.tan (y / 2) < N⁻¹ := by
    have := Real.tan_lt_tan_of_lt_of_lt_pi_div_two (by linarith [Real.pi_pos]) (Real.arctan_lt_pi_div_two N⁻¹) (show y / 2 < Real.arctan N⁻¹ by linarith)
    rwa [Real.tan_arctan] at this
  have h4 : 0 < Real.tan (y / 2) := Real.tan_pos_of_pos_of_lt_pi_div_two (by linarith) h2
  have e : Real.cot (y / 2) = (Real.tan (y / 2))⁻¹ := by rw [Real.cot_eq_cos_div_sin, Real.tan_eq_sin_div_cos, inv_div]
  rw [e]
  exact (le_inv_comm₀ hN h4).2 h3.le

/-- Bound of the cotangent at the distance 2 from `π`. -/
theorem cot_mid : ∃ D : ℝ, 0 < D ∧ ∀ y : ℝ, |y - π| ≤ 2 → |Real.cot (y / 2)| ≤ D := by
  have hc : ContinuousOn (fun y : ℝ => |Real.cot (y / 2)|) (Icc (π - 2) (π + 2)) := by
    simp only [Real.cot_eq_cos_div_sin]
    refine (ContinuousOn.div (by fun_prop) (by fun_prop) fun y hy => ?_).abs
    have := Real.pi_gt_three
    exact (Real.sin_pos_of_pos_of_lt_pi (by linarith [hy.1]) (by linarith [hy.2])).ne'
  obtain ⟨D, hD⟩ := (isCompact_Icc.image_of_continuousOn hc).bddAbove
  refine ⟨max D 1, lt_max_of_lt_right one_pos, fun y hy => (hD ⟨y, ?_, rfl⟩).trans (le_max_left _ _)⟩
  rw [abs_le] at hy
  exact ⟨by linarith [hy.1], by linarith [hy.2]⟩

/-- After a visit of `π` the path stays near `π`. -/
theorem stay {α τ D : ℝ} (hα : 0 < α) (hD : 0 < D) (hc : ∀ y : ℝ, |y - π| ≤ 2 → |Real.cot (y / 2)| ≤ D) {g : ℝ → ℝ} (h : CotPath α τ g)
    {t₀ t : ℝ} (h0 : t₀ ∈ Icc 0 τ) (hg : g t₀ = π) (h1 : t₀ ≤ t) (h2 : t ≤ τ) (h3 : t - t₀ < (α * D)⁻¹) : |g t - π| < 2 := by
  by_contra hh
  rw [not_lt] at hh
  set S := {u | u ∈ Icc t₀ t ∧ 2 ≤ |g u - π|}
  have hS : IsClosed S := isClosed_Icc.inter (isClosed_le continuous_const (h.cont.sub continuous_const).abs)
  have hb : BddBelow S := ⟨t₀, fun u hu => hu.1.1⟩
  have hm : sInf S ∈ S := hS.csInf_mem ⟨t, ⟨h1, le_rfl⟩, hh⟩ hb
  set v := sInf S
  have hv : v ∈ Icc 0 τ := ⟨h0.1.trans hm.1.1, hm.1.2.trans h2⟩
  have h4 : ‖∫ u in t₀..v, Real.cot (g u / 2)‖ ≤ D * |v - t₀| := by
    refine intervalIntegral.norm_integral_le_of_norm_le_const_ae ?_
    have h5 : ∀ᵐ u ∂(volume : Measure ℝ), u ≠ v := by simp [ae_iff, measure_singleton]
    filter_upwards [h5] with u hu hu2
    rw [uIoc_of_le hm.1.1] at hu2
    refine hc _ (not_lt.1 fun h6 => ?_)
    exact absurd (csInf_le hb (show u ∈ S from ⟨⟨hu2.1.le, hu2.2.trans hm.1.2⟩, h6.le⟩)) (not_le.2 (lt_of_le_of_ne hu2.2 hu))
  rw [Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.2 hm.1.1)] at h4
  have h5 := h.eq t₀ h0 v hv
  rw [hg] at h5
  have h6 : |g v - π| ≤ 1 + α * (D * (v - t₀)) := by
    have e : g v - π = (g v - π - α * ∫ u in t₀..v, Real.cot (g u / 2)) + α * ∫ u in t₀..v, Real.cot (g u / 2) := by ring
    rw [e]
    refine (abs_add_le _ _).trans (add_le_add h5 ?_)
    rw [abs_mul, abs_of_pos hα]
    exact mul_le_mul_of_nonneg_left h4 hα.le
  have h7 : α * D * (v - t₀) < 1 := by
    have := mul_lt_mul_of_pos_left (show v - t₀ < (α * D)⁻¹ by linarith [hm.1.2]) (mul_pos hα hD)
    rwa [mul_inv_cancel₀ (mul_pos hα hD).ne'] at this
  linarith [hm.2]

/-- Below `π` the path leaves the neighbourhood of 0. -/
theorem below {α τ N : ℝ} (hα : 0 < α) (hτ : 0 < τ) (hN : 4 * (2 * π + 1) / (α * τ) ≤ N) {g : ℝ → ℝ} (h : CotPath α τ g)
    {δ : ℝ} (hδ : δ ≤ 2 * Real.arctan N⁻¹) (hδ1 : δ ≤ 1) (hae : ∀ᵐ u ∂(volume.restrict (Icc 0 τ)), 0 < g u) (hg : ∀ t ∈ Icc 0 (τ / 2), g t ≤ π) :
    ENNReal.ofReal (τ / 4) ≤ volume {t | t ∈ Ioo 0 τ ∧ g t ∈ Icc δ (2 * π - δ)} := by
  have hpi := Real.pi_gt_three
  have hN0 : 0 < N := lt_of_lt_of_le (by positivity) hN
  have z0 : (0 : ℝ) ∈ Icc 0 τ := ⟨le_rfl, hτ.le⟩
  have z1 : τ / 2 ∈ Icc 0 τ := ⟨by linarith, by linarith⟩
  set f : ℝ → ℝ := fun u => Real.cot (g u / 2)
  have hi : IntegrableOn f (Ioc 0 (τ / 2)) := (intervalIntegrable_iff_integrableOn_Ioc_of_le (by linarith)).1 (h.int 0 z0 _ z1)
  set A : Set ℝ := Ioc 0 (τ / 2) ∩ g ⁻¹' Iio δ
  have hA : MeasurableSet A := measurableSet_Ioc.inter (h.cont.measurable measurableSet_Iio)
  have hAs : A ⊆ Ioc 0 (τ / 2) := inter_subset_left
  have hAf : volume A ≠ ⊤ := ((measure_mono hAs).trans_lt (by simp)).ne
  have h1 : N * volume.real A ≤ ∫ u in Ioc 0 (τ / 2), f u := by
    calc N * volume.real A = ∫ _ in A, N := by simp [mul_comm]
      _ ≤ ∫ u in A, f u := by
          refine setIntegral_mono_ae_restrict (integrableOn_const hAf) (hi.mono_set hAs) ?_
          have h2 := ae_restrict_of_ae_restrict_of_subset (s := A) (show A ⊆ Icc 0 τ from fun u hu => ⟨(hAs hu).1.le, by linarith [(hAs hu).2]⟩) hae
          filter_upwards [h2, ae_restrict_mem hA] with u hu hu2
          exact cot_large hN0 hu (lt_of_lt_of_le hu2.2 hδ)
      _ ≤ _ := setIntegral_mono_set hi (by
          filter_upwards [ae_restrict_mem measurableSet_Ioc] with u hu
          exact cot_nonneg (h.mem u).1 (hg u ⟨hu.1.le, hu.2⟩)) (Eventually.of_forall hAs)
  have h2 : α * ∫ u in Ioc 0 (τ / 2), f u ≤ 2 * π + 1 := by
    have := (abs_le.1 (h.eq 0 z0 _ z1)).1
    rw [intervalIntegral.integral_of_le (by linarith)] at this
    linarith [(h.mem 0).1, (h.mem (τ / 2)).2]
  have h3 : volume.real A ≤ τ / 4 := by
    have h4 : α * N * volume.real A ≤ 2 * π + 1 := by nlinarith
    have h5 : 4 * (2 * π + 1) ≤ α * N * τ := by
      rw [div_le_iff₀ (by positivity)] at hN; linarith
    by_contra h6
    rw [not_le] at h6
    have := mul_lt_mul_of_pos_left h6 (mul_pos hα hN0)
    linarith
  have h4 : Ioo 0 (τ / 2) \ A ⊆ {t | t ∈ Ioo 0 τ ∧ g t ∈ Icc δ (2 * π - δ)} := fun t ht => by
    refine ⟨⟨ht.1.1, by linarith [ht.1.2]⟩, not_lt.1 fun h5 => ht.2 ⟨⟨ht.1.1, ht.1.2.le⟩, h5⟩, ?_⟩
    linarith [hg t ⟨ht.1.1.le, ht.1.2.le⟩]
  refine le_trans ?_ (measure_mono h4)
  refine le_trans ?_ (le_measure_sdiff (μ := volume) (s₁ := Ioo 0 (τ / 2)) (s₂ := A))
  rw [Real.volume_Ioo, ← ENNReal.ofReal_toReal hAf, ← ENNReal.ofReal_sub _ ENNReal.toReal_nonneg]
  refine ENNReal.ofReal_le_ofReal ?_
  change volume.real A ≤ _ at h3
  show τ / 4 ≤ τ / 2 - 0 - volume.real A
  linarith

/-- **Time away from both ends**, with constants depending on `α` and `τ` only. -/
theorem mid_time {α τ : ℝ} (hα : 0 < α) (hτ : 0 < τ) : ∃ δ κ : ℝ, 0 < δ ∧ 0 < κ ∧ ∀ g : ℝ → ℝ, CotPath α τ g →
    (∀ᵐ u ∂(volume.restrict (Icc 0 τ)), g u ∈ Ioo 0 (2 * π)) → ENNReal.ofReal κ ≤ volume {t | t ∈ Ioo 0 τ ∧ g t ∈ Icc δ (2 * π - δ)} := by
  have hpi := Real.pi_gt_three
  obtain ⟨D, hD, hc⟩ := cot_mid
  set N := 4 * (2 * π + 1) / (α * τ)
  have hN : 0 < N := by positivity
  have hκ : 0 < min (τ / 4) (α * D)⁻¹ := lt_min (by positivity) (by positivity)
  refine ⟨min 1 (2 * Real.arctan N⁻¹), min (τ / 4) (α * D)⁻¹, lt_min one_pos (by have := Real.arctan_pos.2 (inv_pos.2 hN); linarith), hκ, fun g h hae => ?_⟩
  set δ := min 1 (2 * Real.arctan N⁻¹)
  have d1 : δ ≤ 1 := min_le_left _ _
  have d2 : δ ≤ 2 * Real.arctan N⁻¹ := min_le_right _ _
  by_cases hh : ∃ t₀ ∈ Icc 0 (τ / 2), g t₀ = π
  · obtain ⟨t₀, h0, hg⟩ := hh
    have h1 : Ioo t₀ (t₀ + min (τ / 4) (α * D)⁻¹) ⊆ {t | t ∈ Ioo 0 τ ∧ g t ∈ Icc δ (2 * π - δ)} := fun t ht => by
      have h2 := min_le_left (τ / 4) (α * D)⁻¹
      have h3 := min_le_right (τ / 4) (α * D)⁻¹
      have h4 := stay hα hD hc h ⟨h0.1, by linarith [h0.2]⟩ hg ht.1.le (by linarith [ht.2, h0.2]) (by linarith [ht.2])
      rw [abs_lt] at h4
      exact ⟨⟨h0.1.trans_lt ht.1, by linarith [ht.2, h0.2]⟩, by linarith [h4.1], by linarith [h4.2]⟩
    refine le_trans (le_of_eq ?_) (measure_mono h1)
    rw [Real.volume_Ioo]; congr 1; ring
  · push Not at hh
    refine (ENNReal.ofReal_le_ofReal (min_le_left _ _)).trans ?_
    have z0 : (0 : ℝ) ∈ Icc 0 (τ / 2) := ⟨le_rfl, by linarith⟩
    rcases le_total (g 0) π with h1 | h1
    · refine below hα hτ le_rfl h d2 d1 (hae.mono fun u hu => hu.1) fun t ht => not_lt.1 fun h2 => ?_
      obtain ⟨u, hu, hu2⟩ := intermediate_value_Icc ht.1 h.cont.continuousOn ⟨h1, h2.le⟩
      exact hh u ⟨hu.1, hu.2.trans ht.2⟩ hu2
    · have h3 := below hα hτ le_rfl h.flip d2 d1 (hae.mono fun u hu => by linarith [hu.2]) fun t ht => not_lt.1 fun h2 => by
        obtain ⟨u, hu, hu2⟩ := intermediate_value_Icc' ht.1 h.cont.continuousOn ⟨by linarith, h1⟩
        exact hh u ⟨hu.1, hu.2.trans ht.2⟩ hu2
      refine h3.trans (measure_mono fun t ht => ⟨ht.1, by linarith [ht.2.2], by linarith [ht.2.1]⟩)

end IGBlueprint.Lib.N80_3Fin
