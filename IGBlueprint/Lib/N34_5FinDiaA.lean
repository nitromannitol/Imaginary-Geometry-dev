import IGBlueprint.Lib.N34_5FinChDefs
import IGBlueprint.Lib.N74_1Area

/-!
# Node 34.5, step `DiamStep`: the logarithmic metric

`gm f p α β`: the metric `|f'| / |f - p|` on the part of the disk which the map `f` sends to the annulus `α ≤ |w - p| ≤ β`.
* `gm_energy`: for an injective map its energy is at most `2π log (β / α)`.
* `gm_length`: a path in the disk whose image crosses the annulus has length at least `log (β / α)`.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric MeasureTheory
open scoped Real ENNReal

namespace IGBlueprint.Lib.N34_5Fin

open IGBlueprint IGBlueprint.Lib.N74_1Area

variable {f : ℂ → ℂ} {p : ℂ} {α β : ℝ}

/-- The part of the disk over the annulus. -/
def Sg (f : ℂ → ℂ) (p : ℂ) (α β : ℝ) : Set ℂ := D ∩ {z | ‖f z - p‖ ∈ Icc α β}

/-- The logarithmic metric. -/
def gm (f : ℂ → ℂ) (p : ℂ) (α β : ℝ) : ℂ → ℝ≥0∞ :=
  (Sg f p α β).indicator fun z => ENNReal.ofReal (‖deriv f z‖ / ‖f z - p‖)

theorem Sg_meas (hf : ContinuousOn f D) : MeasurableSet (Sg f p α β) := by
  obtain ⟨u, hu, h⟩ := continuousOn_iff_isClosed.1 ((hf.sub (continuousOn_const (c := p))).norm) (Icc α β) isClosed_Icc
  have e : Sg f p α β = u ∩ D := by rw [← h]; ext z; exact and_comm
  rw [e]
  exact hu.measurableSet.inter isOpen_ball.measurableSet

theorem gm_meas (hf : DifferentiableOn ℂ f D) (hα : 0 < α) : Measurable (gm f p α β) := by
  classical
  have h1 : ContinuousOn (fun z => ENNReal.ofReal (‖deriv f z‖ / ‖f z - p‖)) (Sg f p α β) :=
    ENNReal.continuous_ofReal.comp_continuousOn
      (((hf.deriv isOpen_ball).continuousOn.mono inter_subset_left).norm.div
        ((hf.continuousOn.mono inter_subset_left).sub continuousOn_const).norm fun z hz => (hα.trans_le hz.2.1).ne')
  have h2 := h1.measurable_piecewise (g := (0 : ℂ → ℝ≥0∞)) continuousOn_const (Sg_meas hf.continuousOn)
  rwa [piecewise_eq_indicator] at h2

/-- The energy of the logarithmic metric on the annulus. -/
theorem ann_energy (p : ℂ) (hα : 0 < α) (hαβ : α < β) :
    ∫⁻ w in {w : ℂ | ‖w - p‖ ∈ Icc α β}, ENNReal.ofReal (1 / ‖w - p‖ ^ 2) ≤ ENNReal.ofReal (2 * π * Real.log (β / α)) := by
  have hm : MeasurableSet {w : ℂ | ‖w - p‖ ∈ Icc α β} :=
    (isClosed_Icc.preimage (by fun_prop : Continuous fun w : ℂ => ‖w - p‖)).measurableSet
  rw [← lintegral_indicator hm, ← lintegral_add_left_eq_self _ p, ← Complex.lintegral_comp_polarCoord_symm]
  have e : ∀ q ∈ polarCoord.target, ENNReal.ofReal q.1 • ({w : ℂ | ‖w - p‖ ∈ Icc α β}.indicator
      (fun w => ENNReal.ofReal (1 / ‖w - p‖ ^ 2)) (p + Complex.polarCoord.symm q)) =
      (Icc α β ×ˢ univ).indicator (fun q : ℝ × ℝ => ENNReal.ofReal q.1⁻¹) q := by
    rintro ⟨r, θ⟩ hq
    have hr : 0 < r := by rw [polarCoord_target] at hq; exact hq.1
    have hn : ‖p + Complex.polarCoord.symm (r, θ) - p‖ = r := by
      rw [add_sub_cancel_left, Complex.norm_polarCoord_symm, abs_of_pos hr]
    have hiff : p + Complex.polarCoord.symm (r, θ) ∈ {w : ℂ | ‖w - p‖ ∈ Icc α β} ↔ r ∈ Icc α β := by
      rw [mem_ofPred_eq, hn]
    by_cases h : r ∈ Icc α β
    · rw [indicator_of_mem (hiff.2 h), indicator_of_mem (show (r, θ) ∈ Icc α β ×ˢ univ from ⟨h, trivial⟩), hn, smul_eq_mul,
        ← ENNReal.ofReal_mul hr.le]
      congr 1; field_simp
    · rw [indicator_of_notMem (mt hiff.1 h), indicator_of_notMem (fun h' => h h'.1), smul_zero]
  rw [setLIntegral_congr_fun polarCoord.open_target.measurableSet e, polarCoord_target,
    setLIntegral_indicator (measurableSet_Icc.prod MeasurableSet.univ), prod_inter_prod, univ_inter,
    inter_eq_left.2 (show Icc α β ⊆ Ioi 0 from fun x hx => hα.trans_le hx.1), Measure.volume_eq_prod, ← Measure.prod_restrict,
    lintegral_prod _ (by fun_prop)]
  simp only [lintegral_const, Measure.restrict_apply MeasurableSet.univ, univ_inter, Real.volume_Ioo]
  rw [lintegral_mul_const _ (by fun_prop), ← setLIntegral_congr Ioo_ae_eq_Icc, lintegral_inv_Ioo hα hαβ, mul_comm,
    ← ENNReal.ofReal_mul (by linarith [Real.pi_pos])]
  exact ENNReal.ofReal_le_ofReal (le_of_eq (by ring))

/-- **The energy.** -/
theorem gm_energy (hf : DifferentiableOn ℂ f D) (hi : InjOn f D) (hα : 0 < α) (hαβ : α < β) :
    ∫⁻ z, gm f p α β z ^ 2 ≤ ENNReal.ofReal (2 * π * Real.log (β / α)) := by
  have hS := Sg_meas (p := p) (α := α) (β := β) hf.continuousOn
  have hd : ∀ z ∈ Sg f p α β, HasFDerivWithinAt f
      ((ContinuousLinearMap.smulRight (1 : ℂ →L[ℂ] ℂ) (deriv f z)).restrictScalars ℝ) (Sg f p α β) z := fun z hz =>
    ((hf.differentiableAt (isOpen_ball.mem_nhds hz.1)).hasDerivAt.hasFDerivAt.restrictScalars ℝ).hasFDerivWithinAt
  have h := lintegral_image_eq_lintegral_abs_det_fderiv_mul volume hS hd (hi.mono inter_subset_left)
    fun w => ENNReal.ofReal (1 / ‖w - p‖ ^ 2)
  refine le_trans (b := ∫⁻ w in f '' Sg f p α β, ENNReal.ofReal (1 / ‖w - p‖ ^ 2)) (le_of_eq ?_)
    ((lintegral_mono_set ?_).trans (ann_energy p hα hαβ))
  · rw [h, ← lintegral_indicator hS]
    refine lintegral_congr fun z => ?_
    by_cases hz : z ∈ Sg f p α β
    · rw [gm, indicator_of_mem hz, indicator_of_mem hz, det_smulRight, abs_of_nonneg (sq_nonneg _),
        ← ENNReal.ofReal_mul (sq_nonneg _), ← ENNReal.ofReal_pow (by positivity)]
      congr 1; ring
    · rw [gm, indicator_of_notMem hz, indicator_of_notMem hz]; simp
  · rintro _ ⟨z, hz, rfl⟩; exact hz.2

/-- A continuous function which goes down over a gap has a part which stays in the gap. -/
theorem cross_down {q : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b) (hq : ContinuousOn q (Icc a b)) (hαβ : α < β) (ha : β ≤ q a) (hb : q b ≤ α) :
    ∃ s t, a ≤ s ∧ s ≤ t ∧ t ≤ b ∧ q s = β ∧ q t = α ∧ ∀ r ∈ Icc s t, q r ∈ Icc α β := by
  have h1 : IsCompact (Icc a b ∩ q ⁻¹' {α}) := isCompact_Icc.of_isClosed_subset
    (hq.preimage_isClosed_of_isClosed isClosed_Icc isClosed_singleton) inter_subset_left
  obtain ⟨x, hx, hx'⟩ := intermediate_value_Icc' hab hq ⟨hb, hαβ.le.trans ha⟩
  obtain ⟨t, ⟨ht, ht'⟩, hmin⟩ := h1.exists_isLeast ⟨x, hx, hx'⟩
  have hq2 : ContinuousOn q (Icc a t) := hq.mono (Icc_subset_Icc_right ht.2)
  have h2 : IsCompact (Icc a t ∩ q ⁻¹' {β}) := isCompact_Icc.of_isClosed_subset
    (hq2.preimage_isClosed_of_isClosed isClosed_Icc isClosed_singleton) inter_subset_left
  obtain ⟨y, hy, hy'⟩ := intermediate_value_Icc' ht.1 hq2 ⟨ht'.le.trans hαβ.le, ha⟩
  obtain ⟨s, ⟨hs, hs'⟩, hmax⟩ := h2.exists_isGreatest ⟨y, hy, hy'⟩
  refine ⟨s, t, hs.1, hs.2, ht.2, hs', ht', fun r hr => ⟨?_, ?_⟩⟩
  · by_contra h
    obtain ⟨u, hu, hu'⟩ := intermediate_value_Icc' (hs.1.trans hr.1) (hq2.mono (Icc_subset_Icc_right hr.2)) ⟨(not_le.1 h).le, hαβ.le.trans ha⟩
    have h3 := hmin ⟨⟨hu.1, hu.2.trans (hr.2.trans ht.2)⟩, hu'⟩
    have : u = r := le_antisymm hu.2 (hr.2.trans h3)
    exact h (this ▸ hu'.ge)
  · by_contra h
    obtain ⟨u, hu, hu'⟩ := intermediate_value_Icc' hr.2 (hq2.mono (Icc_subset_Icc_left (hs.1.trans hr.1)))
      ⟨ht'.le.trans hαβ.le, (not_le.1 h).le⟩
    have h3 := hmax ⟨⟨(hs.1.trans hr.1).trans hu.1, hu.2⟩, hu'⟩
    have : u = r := le_antisymm (h3.trans hr.1) hu.1
    exact h (this ▸ hu'.le)

/-- The logarithm of the distance to `p` along a path. -/
theorem log_step {c : ℝ → ℂ} {s t : ℝ} (hf : DifferentiableOn ℂ f D) (hα : 0 < α) (hc : ContDiff ℝ 1 c) (hst : s ≤ t)
    (hD : ∀ r ∈ Icc s t, c r ∈ D) (hS : ∀ r ∈ Icc s t, ‖f (c r) - p‖ ∈ Icc α β) :
    ENNReal.ofReal |Real.log ‖f (c t) - p‖ - Real.log ‖f (c s) - p‖| ≤ ∫⁻ r in Icc s t, gm f p α β (c r) * ‖deriv c r‖ₑ := by
  have h0 : ∀ r ∈ Icc s t, f (c r) - p ≠ 0 := fun r hr h => by
    have := (hS r hr).1; rw [h, norm_zero] at this; linarith
  have h1 : ContDiffOn ℝ 1 (fun r => f (c r) - p) (Icc s t) :=
    (((hf.contDiffOn isOpen_ball).restrict_scalars ℝ).comp hc.contDiffOn hD).sub contDiffOn_const
  have h2 : ContDiffOn ℝ 1 (fun r => Real.log ‖f (c r) - p‖) (Icc s t) := (h1.norm ℝ h0).log fun r hr => norm_ne_zero_iff.2 (h0 r hr)
  have h3 := enorm_sub_le_lintegral_deriv_of_contDiffOn_Icc h2 hst
  rw [← ofReal_norm, Real.norm_eq_abs] at h3
  refine h3.trans (setLIntegral_mono' measurableSet_Icc fun r hr => ?_)
  have hn : 0 < ‖f (c r) - p‖ := norm_pos_iff.2 (h0 r hr)
  have d1 : HasDerivAt (fun r => f (c r) - p) (deriv f (c r) * deriv c r) r :=
    ((hf.differentiableAt (isOpen_ball.mem_nhds (hD r hr))).hasDerivAt.comp r
      (hc.differentiable one_ne_zero r).hasDerivAt).sub_const p
  have d2 := (d1.norm_sq.log (pow_ne_zero 2 hn.ne')).div_const 2
  have e : (fun r => Real.log (‖f (c r) - p‖ ^ 2) / 2) = fun r => Real.log ‖f (c r) - p‖ := by
    funext r; rw [Real.log_pow]; push_cast; ring
  rw [e] at d2
  rw [d2.deriv, gm, indicator_of_mem (show c r ∈ Sg f p α β from ⟨hD r hr, hS r hr⟩), ← ofReal_norm, ← ofReal_norm,
    ← ENNReal.ofReal_mul (by positivity)]
  refine ENNReal.ofReal_le_ofReal ?_
  have h4 := abs_real_inner_le_norm (f (c r) - p) (deriv f (c r) * deriv c r)
  rw [norm_mul] at h4
  rw [Real.norm_eq_abs, abs_div, abs_div, abs_mul, abs_two, abs_of_pos (pow_pos hn 2)]
  calc _ = |inner ℝ (f (c r) - p) (deriv f (c r) * deriv c r)| / ‖f (c r) - p‖ ^ 2 := by ring
    _ ≤ ‖f (c r) - p‖ * (‖deriv f (c r)‖ * ‖deriv c r‖) / ‖f (c r) - p‖ ^ 2 := by gcongr
    _ = _ := by field_simp

/-- **The length**: a path which crosses the annulus in either direction is long. -/
theorem gm_length {c : ℝ → ℂ} {a b x y : ℝ} (hf : DifferentiableOn ℂ f D) (hα : 0 < α) (hαβ : α < β) (hc : ContDiff ℝ 1 c)
    (hx : x ∈ Icc a b) (hy : y ∈ Icc a b) (hD : ∀ r ∈ uIcc x y, c r ∈ D) (hβ : β ≤ ‖f (c x) - p‖) (hα' : ‖f (c y) - p‖ ≤ α) :
    ENNReal.ofReal (Real.log (β / α)) ≤ ∫⁻ r in Icc a b, gm f p α β (c r) * ‖deriv c r‖ₑ := by
  have hq : ContinuousOn (fun r => ‖f (c r) - p‖) (uIcc x y) :=
    ((hf.continuousOn.comp hc.continuous.continuousOn hD).sub continuousOn_const).norm
  have hL : Real.log (β / α) = |Real.log α - Real.log β| := by
    rw [Real.log_div (hα.trans hαβ).ne' hα.ne', abs_sub_comm, abs_of_pos]
    linarith [Real.log_lt_log hα hαβ]
  rcases le_total x y with h | h
  · rw [uIcc_of_le h] at hq hD
    obtain ⟨s, t, h1, h2, h3, h4, h5, h6⟩ := cross_down h hq hαβ hβ hα'
    have h7 := log_step hf hα hc h2 (fun r hr => hD r ⟨h1.trans hr.1, hr.2.trans h3⟩) h6
    rw [h4, h5, ← hL] at h7
    exact h7.trans (lintegral_mono_set (Icc_subset_Icc (hx.1.trans h1) (h3.trans hy.2)))
  · rw [uIcc_of_ge h] at hq hD
    have hq' : ContinuousOn (fun r => ‖f (c (-r)) - p‖) (Icc (-x) (-y)) :=
      hq.comp continuous_neg.continuousOn fun r hr => ⟨by linarith [hr.2], by linarith [hr.1]⟩
    obtain ⟨s, t, h1, h2, h3, h4, h5, h6⟩ := cross_down (neg_le_neg h) hq' hαβ (by simpa using hβ) (by simpa using hα')
    have h7 := log_step (s := -t) (t := -s) hf hα hc (neg_le_neg h2)
      (fun r hr => hD r ⟨by linarith [hr.1], by linarith [hr.2]⟩)
      (fun r hr => by simpa using h6 (-r) ⟨by linarith [hr.2], by linarith [hr.1]⟩)
    rw [h4, h5, abs_sub_comm, ← hL] at h7
    exact h7.trans (lintegral_mono_set (Icc_subset_Icc (by linarith [hy.1]) (by linarith [hx.2])))

end IGBlueprint.Lib.N34_5Fin
