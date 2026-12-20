import IGBlueprint.Lib.N4_1AmbientInitialPointRead

/-! The initial point correction tests to the difference of the genuine
old and reference initial means and their conformal winding shift. -/
set_option autoImplicit false
noncomputable section
open Set MeasureTheory Complex QuantumZipper InteractingSLE Classical
namespace IGBlueprint.Lib.N4_1

theorem ambient_initial_pairing {q : ℝ} (w v : Word) {J : Set ℂ} (hJ : MeasurableSet J)
    (hJH : J⊆H) {ψ : ℂ → ℂ} (hψ : ContinuousOn ψ J) (hψH : MapsTo ψ J H)
    {a₀ : ℂ → ℝ} (ha₀ : ContinuousOn a₀ J) (ξ ξ' : HTest) (hξ : tsupport ξ⊆J)
    (hpush : ∀ f, against f ξ'=against (f ∘ ψ) ξ)
    {μ : Measure ℂ} [IsProbabilityMeasure μ] {b : ℂ → ℝ} (hb : Measurable b)
    {L : ℝ} (hL : 0≤L) (hbL : ∀ z, |b z|≤L) (hb0 : ∀ z∉tsupport ξ,b z=0)
    (hread : ∀ f, against f ξ=∫ z,b z*f z ∂μ) :
    against (J.indicator (fun z => v.mean q (ψ z)-w.mean q z-chi q*a₀ z)) ξ=
      against (v.mean q) ξ'-against (w.mean q) ξ-chi q*against a₀ ξ := by
  have hI (f : ℂ → ℝ) (hf : ContinuousOn f J) : Integrable (fun z => b z*f z) μ := by
    let u := J.indicator f
    have hum : Measurable u := hf.measurable_piecewise continuousOn_const hJ
    have hS : IsCompact (tsupport ξ) := ξ.hasCompactSupport
    obtain ⟨M,hM⟩ := hS.exists_bound_of_continuousOn (hf.mono hξ)
    have hM0 : 0 ≤ max M 0 := le_max_right _ _
    have hi : Integrable (fun z => b z*u z) μ := by
      refine Integrable.of_bound (hb.mul hum).aestronglyMeasurable (L*max M 0) (ae_of_all _ fun z => ?_)
      rw [Real.norm_eq_abs,abs_mul]
      by_cases hz : z∈tsupport ξ
      · rw [show u z=f z from indicator_of_mem (hξ hz) f]
        exact mul_le_mul (hbL z) ((by simpa only [Real.norm_eq_abs] using hM z hz : |f z|≤M).trans (le_max_left _ _))
          (abs_nonneg _) hL
      · rw [hb0 z hz,abs_zero,zero_mul]
        exact mul_nonneg hL hM0
    refine hi.congr (ae_of_all _ fun z => ?_)
    change b z*u z=b z*f z
    by_cases hz : z∈J
    · rw [show u z=f z from indicator_of_mem hz f]
    · rw [hb0 z (fun h => hz (hξ h)),zero_mul,zero_mul]
  have hV := hI (v.mean q ∘ ψ) ((N2_2Integrand.continuousOn_mean v q).comp hψ hψH)
  have hW := hI (w.mean q) ((N2_2Integrand.continuousOn_mean w q).mono hJH)
  have hA := hI a₀ ha₀
  rw [hpush,hread,hread,hread,hread]
  rw [← integral_const_mul,← integral_sub hV hW]
  have hDiff : Integrable (fun z => b z*(v.mean q ∘ ψ) z-b z*w.mean q z) μ := hV.sub hW
  rw [← integral_sub hDiff (hA.const_mul (chi q))]
  apply integral_congr_ae
  exact ae_of_all _ fun z => by
    change b z*J.indicator (fun z => v.mean q (ψ z)-w.mean q z-chi q*a₀ z) z=
      b z*v.mean q (ψ z)-b z*w.mean q z-chi q*(b z*a₀ z)
    by_cases hz : z∈J
    · rw [indicator_of_mem hz]
      ring
    · rw [hb0 z (fun h => hz (hξ h))]
      ring

end IGBlueprint.Lib.N4_1
