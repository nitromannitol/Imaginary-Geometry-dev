import MoT.S06O2Q
import MoT.S06O2R

/-!
# 6.O2L, part A: the variance of the truncated vertical mean of the lateral field tends to zero

Prefix `S06P1B`. For `t ≠ t'` the kernel `latH` in the strip has vertical mean zero in the second variable: this is the circle average of
`log|· - a|` (so the cosine series is not needed). With the cutoffs `χ_l → 1` the variance of the pairing with `ψ(x) χ_l(y) / π` tends to the
integral over the whole square, by dominated convergence with the bound of `S06O2.Rough`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped NNReal ENNReal Real Classical

namespace MoT.S06P1B

open S06O2

/-! ## The vertical mean of the kernel -/

/-- The circle average of `log|w - a|` over `|w| = R`, as an integral over the upper and the lower half. -/
theorem integral_two_halves {R : ℝ} (hR : 0 < R) (a : ℂ) :
    IntervalIntegrable (fun θ : ℝ => Real.log ‖circleMap 0 R θ - a‖) volume 0 π ∧
    IntervalIntegrable (fun θ : ℝ => Real.log ‖circleMap 0 R (-θ) - a‖) volume 0 π ∧
    (∫ θ in (0 : ℝ)..π, Real.log ‖circleMap 0 R θ - a‖) + ∫ θ in (0 : ℝ)..π, Real.log ‖circleMap 0 R (-θ) - a‖ =
      2 * π * Real.log (max ‖a‖ R) := by
  have hp := Real.pi_pos
  set g : ℝ → ℝ := fun θ => Real.log ‖circleMap 0 R θ - a‖
  have hi : IntervalIntegrable g volume 0 (2 * π) := circleIntegrable_log_norm_sub_const (a := a) (c := 0) R
  have h1 : IntervalIntegrable g volume 0 π := hi.mono_set (by
    rw [uIcc_of_le hp.le, uIcc_of_le (by linarith)]; exact Icc_subset_Icc le_rfl (by linarith))
  have h2 : IntervalIntegrable g volume π (2 * π) := hi.mono_set (by
    rw [uIcc_of_le (by linarith), uIcc_of_le (by linarith)]; exact Icc_subset_Icc hp.le le_rfl)
  have e : (fun θ : ℝ => Real.log ‖circleMap 0 R (-θ) - a‖) = fun θ => g (2 * π - θ) := by
    funext θ
    have h := periodic_circleMap 0 R (-θ)
    simp only [g]
    rw [show 2 * π - θ = -θ + 2 * π by ring, h]
  have h3 : IntervalIntegrable (fun θ => g (2 * π - θ)) volume 0 π := by
    have h := (h2.comp_sub_left (2 * π)).symm
    simpa [show 2 * π - π = π by ring] using h
  have h4 : ∫ θ in (0 : ℝ)..π, g (2 * π - θ) = ∫ θ in π..(2 * π), g θ := by
    rw [intervalIntegral.integral_comp_sub_left g (2 * π)]
    congr 1 <;> ring
  refine ⟨h1, e ▸ h3, ?_⟩
  rw [e, h4, intervalIntegral.integral_add_adjacent_intervals h1 h2]
  have h5 := circleAverage_log_norm_sub_const_eq_log_radius_add_posLog (a := a) (c := 0) hR.ne'
  rw [Real.circleAverage_def, smul_eq_mul, inv_mul_eq_iff_eq_mul₀ (by positivity)] at h5
  refine h5.trans ?_
  congr 1
  rw [zero_sub, norm_neg, Real.posLog_eq_log_max_one (by positivity), ← Real.log_mul hR.ne' (by positivity)]
  congr 1
  rw [mul_max_of_nonneg _ _ hR.le, mul_one, mul_inv_cancel_left₀ hR.ne', max_comm]

theorem exp_pt2 (t y : ℝ) : Complex.exp (pt2 t y) = circleMap 0 (Real.exp t) y := by
  have : pt2 t y = (t : ℂ) + y * Complex.I := by
    apply Complex.ext <;> simp [pt2]
  rw [this, Complex.exp_add, circleMap, zero_add, Complex.ofReal_exp]

theorem star_circle (R y : ℝ) : star (circleMap 0 R y) = circleMap 0 R (-y) := by
  simp only [circleMap, zero_add, star_mul', Complex.star_def, Complex.conj_ofReal, ← Complex.exp_conj, map_mul, Complex.conj_I,
    Complex.ofReal_neg]
  congr 2; ring

/-- **The kernel of the lateral field has vertical mean zero.** -/
theorem lat_mean (t t' : ℝ) {y : ℝ} (hy : y ∈ Ioo 0 π) :
    ∫ y' in Ioo 0 π, pk Complex.exp latH (pt2 t y) (pt2 t' y') = 0 := by
  have hp := Real.pi_pos
  set a := Complex.exp (pt2 t y)
  set R := Real.exp t'
  have hR : 0 < R := Real.exp_pos t'
  obtain ⟨h1, h2, h3⟩ := integral_two_halves hR a
  have e : ∀ y' ∈ Ioo 0 π, pk Complex.exp latH (pt2 t y) (pt2 t' y') =
      (-Real.log ‖circleMap 0 R y' - a‖ - Real.log ‖circleMap 0 R (-y') - a‖) + 2 * Real.log (max ‖a‖ R) := fun y' hy' => by
    rw [pk_eq (pt2_strip hy) (pt2_strip hy'), latH, exp_pt2 t' y', star_circle, norm_circleMap_zero, abs_of_pos hR,
      norm_sub_rev a, norm_sub_rev a]
  have hn : IntervalIntegrable (fun θ : ℝ => -Real.log ‖circleMap 0 R θ - a‖) volume 0 π := h1.neg
  rw [setIntegral_congr_fun measurableSet_Ioo e, ← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hp.le,
    intervalIntegral.integral_add (hn.sub h2) intervalIntegrable_const, intervalIntegral.integral_sub hn h2,
    intervalIntegral.integral_neg, intervalIntegral.integral_const, smul_eq_mul]
  linarith

/-! ## The variance -/

section
variable {K : ℂ → ℂ → ℝ} {C θ : ℝ}

/-- The variance as one integral over the four variables. -/
theorem pair_eq_four (hK : Rough K C θ) {f q : ℝ → ℝ} (hf : Hor f) (hq : Ver q) (hq1 : Thin q 1) {R : ℝ} (hR : 1 ≤ R)
    (hfR : ∀ t, f t ≠ 0 → |t| ≤ R) :
    S03F1.pair K (prodTest f q) (prodTest f q) = ∫ r, integrand K f q r ∂(volume.prod volume) := by
  have hi := hK.integrable hf hq hq1 hR hfR
  let H : (ℝ × ℝ) × (ℝ × ℝ) → ℝ := fun r =>
    K (pt2 r.1.1 r.1.2) (pt2 r.2.1 r.2.2) * (f r.1.1 * q r.1.2) * (f r.2.1 * q r.2.2)
  let e : (ℝ × ℝ) × (ℝ × ℝ) ≃ (ℝ × ℝ) × (ℝ × ℝ) :=
    ⟨fun r => ((r.2.1, r.1.1), (r.2.2, r.1.2)), fun r => ((r.1.2, r.2.2), (r.1.1, r.2.1)), fun _ => rfl, fun _ => rfl⟩
  have he : MeasurableEmbedding e := (MeasurableEquiv.mk e (by unfold e; dsimp; fun_prop) (by unfold e; dsimp; fun_prop)).measurableEmbedding
  have hH : Integrable H (volume.prod volume) := (mp_comm4.integrable_comp_emb he).1 hi
  have h1 : S03F1.pair K (prodTest f q) (prodTest f q) = ∫ r, H r ∂(volume.prod volume) := by
    rw [integral_prod _ hH]
    unfold S03F1.pair
    rw [integral_complex]
    refine integral_congr_ae (ae_of_all _ fun p => ?_)
    show ∫ w, K (pt2 p.1 p.2) w * prodTest f q (pt2 p.1 p.2) * prodTest f q w = _
    rw [integral_complex]
    refine integral_congr_ae (ae_of_all _ fun p' => ?_)
    simp only [prodTest_apply hf hq]; rfl
  rw [h1, ← mp_comm4.integral_comp he]
  rfl

/-- The common bound of the integrands. -/
def dom4 (C R : ℝ) (f : ℝ → ℝ) (r : (ℝ × ℝ) × (ℝ × ℝ)) : ℝ :=
  Sq.indicator (fun p : ℝ × ℝ => C * R * uu p.1 p.2 ^ (-(1 / 4) : ℝ)) r.1 * (|f r.2.1| * |f r.2.2|)

theorem integrable_dom4 (C R : ℝ) {f : ℝ → ℝ} (hf : Hor f) : Integrable (dom4 C R f) (volume.prod volume) := by
  have hf1 : Integrable f := hf.smooth.continuous.integrable_of_hasCompactSupport hf.cpt
  exact ((integrable_indicator_iff measurableSet_Sq).2 (integrableOn_uu.const_mul _)).mul_prod (hf1.abs.mul_prod hf1.abs)

theorem integrand_le (hK : Rough K C θ) {f q : ℝ → ℝ} (hq : ∀ y ∉ Ioo 0 π, q y = 0) (hq1 : Thin q 1) {R : ℝ} (hR : 1 ≤ R)
    (hfR : ∀ t, f t ≠ 0 → |t| ≤ R) : ∀ᵐ r ∂((volume : Measure (ℝ × ℝ)).prod (volume : Measure (ℝ × ℝ))),
      ‖integrand K f q r‖ ≤ dom4 C R f r := by
  have h0 : ∀ᵐ r ∂((volume : Measure (ℝ × ℝ)).prod (volume : Measure (ℝ × ℝ))), r.1.1 ≠ r.1.2 :=
    Measure.quasiMeasurePreserving_fst.ae ae_offdiag
  filter_upwards [h0] with r hne
  unfold dom4
  by_cases hp : r.1 ∈ Sq
  · by_cases h1 : f r.2.1 = 0
    · simp [integrand, h1]
    by_cases h2 : f r.2.2 = 0
    · simp [integrand, h2]
    have h3 := hK.size R hR _ _ (hfR _ h1) (hfR _ h2) r.1 hp hne
    have h4 := thin_le one_pos hq1 hp hne
    rw [Real.one_rpow, one_mul] at h4
    have hCR : 0 ≤ C * R := mul_nonneg (by linarith [hK.one_le]) (by linarith)
    simp only [integrand, indicator_of_mem hp, norm_mul, Real.norm_eq_abs]
    calc |K (pt2 r.2.1 r.1.1) (pt2 r.2.2 r.1.2)| * (|f r.2.1| * |q r.1.1|) * (|f r.2.2| * |q r.1.2|)
        = |K (pt2 r.2.1 r.1.1) (pt2 r.2.2 r.1.2)| * (|q r.1.1| * |q r.1.2|) * (|f r.2.1| * |f r.2.2|) := by ring
      _ ≤ C * R * uu r.1.1 r.1.2 ^ (-(1 / 8) : ℝ) * (|q r.1.1| * |q r.1.2|) * (|f r.2.1| * |f r.2.2|) := by gcongr
      _ = C * R * (|q r.1.1| * |q r.1.2| * uu r.1.1 r.1.2 ^ (-(1 / 8) : ℝ)) * (|f r.2.1| * |f r.2.2|) := by ring
      _ ≤ _ := by gcongr
  · have h1 : q r.1.1 = 0 ∨ q r.1.2 = 0 := by
      rw [Sq, mem_prod, not_and_or] at hp
      exact hp.imp (hq _) (hq _)
    rw [indicator_of_notMem hp, zero_mul]
    rcases h1 with h1 | h1 <;> simp [integrand, h1]

theorem measurable_integrand (hK : Rough K C θ) {f q : ℝ → ℝ} (hf : Measurable f) (hq : Measurable q) : Measurable (integrand K f q) := by
  refine Measurable.mul (Measurable.mul (hK.meas.comp (Measurable.prodMk ?_ ?_)) ?_) ?_
  · exact continuous_pt2.measurable.comp (measurable_snd.fst.prodMk measurable_fst.fst)
  · exact continuous_pt2.measurable.comp (measurable_snd.snd.prodMk measurable_fst.snd)
  · exact (hf.comp measurable_snd.fst).mul (hq.comp measurable_fst.fst)
  · exact (hf.comp measurable_snd.snd).mul (hq.comp measurable_fst.snd)

/-- The limit of the vertical factors `χ_l / π`. -/
def flat (y : ℝ) : ℝ := (Ioo 0 π).indicator (fun _ => 1 / π) y

theorem flat_thin : Thin flat 1 := by
  refine ⟨fun y => ?_, fun y _ _ => dep_le_one y⟩
  unfold flat
  by_cases hy : y ∈ Ioo 0 π
  · rw [indicator_of_mem hy, abs_of_pos (by positivity), div_le_one Real.pi_pos]; linarith [Real.pi_gt_three]
  · rw [indicator_of_notMem hy]; simp

theorem tendsto_flat (y : ℝ) : Tendsto (fun l => chi l y * wave 0 y) atTop (𝓝 (flat y)) := by
  by_cases hy : y ∈ Ioo 0 π
  · have h1 : Tendsto (fun l : ℕ => ((1 : ℝ) / 2) ^ l) atTop (𝓝 0) := tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [h1.eventually (gt_mem_nhds hy.1), h1.eventually (gt_mem_nhds (sub_pos.2 hy.2))] with l h2 h3
    rw [chi_one l h2.le (by linarith), one_mul, flat, indicator_of_mem hy, wave]; simp
  · have h : ∀ l, chi l y * wave 0 y = 0 := fun l => ver_off (ver_chi l 0) hy
    simp only [h, flat, indicator_of_notMem hy]; exact tendsto_const_nhds

/-- **The variances tend to zero** if the kernel has vertical mean zero. -/
theorem tendsto_pair (hK : Rough K C θ) (h0 : ∀ t t', ∀ y ∈ Ioo 0 π, ∫ y' in Ioo 0 π, K (pt2 t y) (pt2 t' y') = 0) {f : ℝ → ℝ} (hf : Hor f) :
    Tendsto (fun l => S03F1.pair K (bandTest 0 l f) (bandTest 0 l f)) atTop (𝓝 0) := by
  obtain ⟨R₀, -, hR₀⟩ := hf.exists_bound
  set R := max R₀ 1
  have hR : 1 ≤ R := le_max_right _ _
  have hfR : ∀ t, f t ≠ 0 → |t| ≤ R := fun t ht => by
    by_contra h
    exact ht (hR₀ t ((le_max_left _ _).trans_lt (not_le.1 h)))
  have hfm := hf.smooth.continuous.measurable
  have hflat : Measurable flat := measurable_const.indicator measurableSet_Ioo
  have hoff : ∀ y ∉ Ioo 0 π, flat y = 0 := fun y hy => indicator_of_notMem hy _
  have h1 : Tendsto (fun l => ∫ r, integrand K f (fun y => chi l y * wave 0 y) r ∂((volume : Measure (ℝ × ℝ)).prod volume)) atTop
      (𝓝 (∫ r, integrand K f flat r ∂(volume.prod volume))) := by
    refine tendsto_integral_of_dominated_convergence (dom4 C R f)
      (fun l => (measurable_integrand hK hfm (ver_chi l 0).smooth.continuous.measurable).aestronglyMeasurable) (integrable_dom4 C R hf)
      (fun l => integrand_le hK (fun y hy => ver_off (ver_chi l 0) hy) (thin_cut 0 l) hR hfR) (ae_of_all _ fun r => ?_)
    exact (tendsto_const_nhds.mul (tendsto_const_nhds.mul (tendsto_flat _))).mul (tendsto_const_nhds.mul (tendsto_flat _))
  have hi : Integrable (integrand K f flat) (volume.prod volume) :=
    (integrable_dom4 C R hf).mono' (measurable_integrand hK hfm hflat).aestronglyMeasurable (integrand_le hK hoff flat_thin hR hfR)
  have h2 : ∫ r, integrand K f flat r ∂(volume.prod volume) = 0 := by
    rw [integral_prod_symm _ hi]
    refine integral_eq_zero_of_ae ?_
    filter_upwards [hi.prod_left_ae] with s hs
    show ∫ p, integrand K f flat (p, s) = 0
    rw [show (volume : Measure (ℝ × ℝ)) = volume.prod volume from rfl] at hs ⊢
    rw [integral_prod _ hs]
    refine integral_eq_zero_of_ae (ae_of_all _ fun y => ?_)
    show ∫ y', K (pt2 s.1 y) (pt2 s.2 y') * (f s.1 * flat y) * (f s.2 * flat y') = 0
    by_cases hy : y ∈ Ioo 0 π
    · have e : ∀ y', K (pt2 s.1 y) (pt2 s.2 y') * (f s.1 * flat y) * (f s.2 * flat y') =
          (f s.1 * flat y * f s.2 * (1 / π)) * (Ioo 0 π).indicator (fun y' => K (pt2 s.1 y) (pt2 s.2 y')) y' := fun y' => by
        by_cases hy' : y' ∈ Ioo 0 π
        · rw [flat, flat, indicator_of_mem hy', indicator_of_mem hy']; ring
        · rw [hoff y' hy', indicator_of_notMem hy']; ring
      simp_rw [e]
      rw [integral_const_mul, integral_indicator measurableSet_Ioo, h0 _ _ y hy, mul_zero]
    · simp [hoff y hy]
  rw [h2] at h1
  refine h1.congr fun l => ?_
  exact (pair_eq_four hK hf (ver_chi l 0) (thin_cut 0 l) hR hfR).symm

end

end MoT.S06P1B
