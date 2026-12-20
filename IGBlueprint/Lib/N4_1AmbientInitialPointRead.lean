import IGBlueprint.Lib.N4_1AmbientDomainWeight
import IGBlueprint.Lib.N2_2Ref

/-! The deterministic initial corrected mean difference is integrable
against each supported test in the common chart. -/
set_option autoImplicit false
noncomputable section
open Set MeasureTheory Complex QuantumZipper InteractingSLE Classical
namespace IGBlueprint.Lib.N4_1

theorem ambient_initial_point_data {q : ℝ} (w v : Word) {J : Set ℂ} (hJ : MeasurableSet J)
    (hJH : J⊆H) {ψ : ℂ → ℂ} (hψ : ContinuousOn ψ J) (hψH : MapsTo ψ J H)
    {a₀ : ℂ → ℝ} (ha₀ : ContinuousOn a₀ J) (ξ : HTest) (hξ : tsupport ξ⊆J)
    {Q : Measure ℂ} [IsProbabilityMeasure Q] {b : ℂ → ℝ} (hb : Measurable b)
    {L : ℝ} (hL : 0≤L) (hbL : ∀ z, |b z|≤L) (hb0 : ∀ z∉tsupport ξ,b z=0) :
    let m := J.indicator (fun z => v.mean q (ψ z)-w.mean q z-chi q*a₀ z)
    Measurable m ∧ Integrable (fun z => m z*b z) Q := by
  intro m
  let f := fun z => v.mean q (ψ z)-w.mean q z-chi q*a₀ z
  have hf : ContinuousOn f J := ((N2_2Integrand.continuousOn_mean v q).comp hψ hψH).sub
    ((N2_2Integrand.continuousOn_mean w q).mono hJH) |>.sub (continuousOn_const.mul ha₀)
  have hm : Measurable m := hf.measurable_piecewise continuousOn_const hJ
  have hS : IsCompact (tsupport ξ) := ξ.hasCompactSupport
  obtain ⟨M,hM⟩ := hS.exists_bound_of_continuousOn (hf.mono hξ)
  have hM0 : 0 ≤ max M 0 := le_max_right _ _
  refine ⟨hm,Integrable.of_bound (hm.mul hb).aestronglyMeasurable (max M 0*L) (ae_of_all _ fun z => ?_)⟩
  rw [Real.norm_eq_abs,abs_mul]
  by_cases hz : z∈tsupport ξ
  · rw [show m z=f z from indicator_of_mem (hξ hz) f]
    exact mul_le_mul ((by simpa only [Real.norm_eq_abs] using hM z hz : |f z|≤M).trans (le_max_left _ _))
      (hbL z) (abs_nonneg _) hM0
  · rw [hb0 z hz,abs_zero,mul_zero]
    exact mul_nonneg hM0 hL

end IGBlueprint.Lib.N4_1
