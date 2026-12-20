import IGBlueprint.Couplings
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls

/-! The actual compactly supported ambient test defines a bounded
weight on a spatial probability supported in the initial half-plane.
This allows the product-probability integral to read the original
Lebesgue test pairing. -/
set_option autoImplicit false
noncomputable section
open MeasureTheory Set Complex Metric
open scoped NNReal ENNReal
namespace IGBlueprint.Lib.N4_1

theorem exists_ambient_domain_weight_data (φ : HTest) {J : Set ℂ} (hs : tsupport φ⊆J) :
    ∃ (Q : Measure ℂ) (w : ℂ → ℝ),
      IsProbabilityMeasure Q ∧ Measurable w ∧ (∃ K : ℝ, 0≤K ∧ ∀ z, |w z|≤K) ∧
      (∀ᵐ z ∂Q, z ∈ H) ∧ Integrable Complex.im Q ∧
      (∀ z∉J,w z=0) ∧ (∀ z∉tsupport φ,w z=0) ∧
      (∀ f : ℂ → ℝ, against f φ = ∫ z,w z*f z ∂Q) ∧
      (∀ f : ℂ → ℝ, Integrable (fun z => f z*w z) Q → Integrable (fun z => f z*φ z)) := by
  let S := tsupport φ ∪ closedBall I (1/2:ℝ)
  have hS : IsCompact S := φ.hasCompactSupport.union (isCompact_closedBall _ _)
  have hSm := hS.isClosed.measurableSet
  have hSH : S ⊆ H := by
    intro z hz
    rcases hz with hz | hz
    · exact φ.tsupport_subset hz
    · have hn : ‖z-I‖ ≤ 1/2 := by simpa only [mem_closedBall,dist_eq_norm] using hz
      have hh := (Complex.abs_im_le_norm (z-I)).trans hn
      rw [Complex.sub_im,Complex.I_im] at hh
      exact show 0 < z.im by linarith [(abs_le.1 hh).1]
  have hpos : 0 < volume S := (measure_closedBall_pos volume I (by norm_num : (0:ℝ)<1/2)).trans_le
    (measure_mono subset_union_right)
  have hfin : volume S ≠ ⊤ := hS.measure_lt_top.ne
  let Q : Measure ℂ := (volume S)⁻¹ • volume.restrict S
  let k := (volume S).toReal
  let w : ℂ → ℝ := fun z => k*φ z
  have hQ : IsProbabilityMeasure Q := by
    constructor
    rw [show Q univ = (volume S)⁻¹*(volume.restrict S) univ from Measure.smul_apply _ _ _,
      Measure.restrict_apply_univ,ENNReal.inv_mul_cancel hpos.ne' hfin]
  letI : IsProbabilityMeasure Q := hQ
  have hQa : ∀ᵐ z ∂Q, z ∈ S := Measure.ae_smul_measure (ae_restrict_mem hSm) _
  have hk : 0 < k := ENNReal.toReal_pos hpos.ne' hfin
  have hw : Measurable w := measurable_const.mul φ.continuous.measurable
  obtain ⟨L,hL⟩ := φ.hasCompactSupport.exists_bound_of_continuous φ.continuous
  obtain ⟨M,hM⟩ := hS.exists_bound_of_continuousOn Complex.continuous_im.continuousOn
  have hi : Integrable Complex.im Q := Integrable.of_bound Complex.continuous_im.measurable.aestronglyMeasurable M
    (hQa.mono fun z hz => hM z hz)
  have hL0 : 0≤L := (norm_nonneg _).trans (hL 0)
  have hwzero (z : ℂ) (hz : z∉tsupport φ) : w z=0 := by
    simp [w,image_eq_zero_of_notMem_tsupport hz]
  refine ⟨Q,w,hQ,hw,⟨k*L,mul_nonneg hk.le hL0,fun z => ?_⟩,hQa.mono hSH,hi,
    fun z hz => hwzero z (fun h => hz (hs h)),hwzero,fun f => ?_,fun f hf => ?_⟩
  · rw [show w z = k*φ z from rfl,abs_mul,abs_of_pos hk]
    exact mul_le_mul_of_nonneg_left (by simpa only [Real.norm_eq_abs] using hL z) hk.le
  · have he : (fun z => w z*f z) = fun z => k*(f z*φ z) := funext fun z => by unfold w; ring
    rw [he,show Q = (volume S)⁻¹ • volume.restrict S from rfl,integral_smul_measure,integral_const_mul,
      smul_eq_mul,← mul_assoc,ENNReal.toReal_inv,inv_mul_cancel₀]
    · simp only [one_mul]
      unfold against
      rw [← integral_indicator hSm]
      apply integral_congr_ae
      exact ae_of_all _ fun z => by
        change f z * φ z = S.indicator (fun z => f z * φ z) z
        by_cases hz : z ∈ S
        · exact (indicator_of_mem hz (fun z => f z * φ z)).symm
        · have hzero := image_eq_zero_of_notMem_tsupport (fun hz' => hz (Or.inl hz'))
          rw [indicator_of_notMem hz,hzero,mul_zero]
    · exact hk.ne'

  · have hfi : Integrable (fun z => f z*w z) (volume.restrict S) :=
      (integrable_smul_measure (ENNReal.inv_ne_zero.2 hfin) (ENNReal.inv_ne_top.2 hpos.ne')).1 hf
    have hfi' := hfi.const_mul k⁻¹
    have hcon : Integrable (fun z => f z*φ z) (volume.restrict S) := by
      refine hfi'.congr (ae_of_all _ fun z => ?_)
      change k⁻¹*(f z*(k*φ z))=f z*φ z
      field_simp [hk.ne']
    have h := (integrable_indicator_iff hSm).2 hcon
    refine h.congr (ae_of_all _ fun z => ?_)
    by_cases hz : z∈S
    · exact indicator_of_mem hz _
    · rw [indicator_of_notMem hz]
      change 0=f z*φ z
      rw [image_eq_zero_of_notMem_tsupport (fun h => hz (Or.inl h)),mul_zero]

end IGBlueprint.Lib.N4_1
