import IGBlueprint.Lib.N4_1AmbientTestPairingIntegrable
import IGBlueprint.Lib.N4_1AmbientPairTestMean

/-! Pull the successful scalar relation and integrability back to the
physical test, including the original launch derivative correction. -/
set_option autoImplicit false
noncomputable section
open Set MeasureTheory
namespace IGBlueprint.Lib.N4_1

theorem ambient_physical_test_mean {U : Window} {f : ℂ → ℂ}
    (hd : DifferentiableOn ℂ f (points U)) (hi : InjOn f (points U)) (hH : MapsTo f (points U) H)
    (φ : Test U) (ξ : HTest) (hpair : ∀ u, against u ξ=against (u ∘ f) φ)
    {q M m j : ℝ} {a₀ b : ℂ → ℝ} {d : ℂ → ℝ}
    (hInt : Integrable (fun z => d z*ξ z))
    (ha : ContinuousOn a₀ (f '' points U)) (hb : ContinuousOn b (points U))
    (hM : M=m-chi q*against a₀ ξ-j-against d ξ)
    {Mphys : ℝ} (hphys : Mphys=M+against (fun z => -chi q*b z) φ) :
    let a := fun z => chi q*(a₀ (f z)+b z)
    Integrable (fun z => d (f z)*φ z) ∧ Integrable (fun z => a z*φ z) ∧
      Mphys=m-j-against a φ-against (d ∘ f) φ := by
  intro a
  have hA : ContinuousOn (a₀ ∘ f) (points U) := ha.comp hd.continuousOn (mapsTo_image _ _)
  have hAc : ContinuousOn a (points U) := continuousOn_const.mul (hA.add hb)
  have hia := integrable_mul_test_locW (hAc.locallyIntegrableOn U.isOpen.measurableSet) φ
  have hi₁ := integrable_mul_test_locW (hA.locallyIntegrableOn U.isOpen.measurableSet) φ
  have hi₂ := integrable_mul_test_locW (hb.locallyIntegrableOn U.isOpen.measurableSet) φ
  have he : against a φ=chi q*(against (a₀ ∘ f) φ+against b φ) := by
    unfold against
    have he' : (fun z => a z*φ z)=fun z => chi q*((a₀ ∘ f) z*φ z+b z*φ z) := by
      funext z
      unfold a
      simp only [Function.comp_apply]
      ring
    rw [he',integral_const_mul,integral_add hi₁ hi₂]
  have hb' : against (fun z => -chi q*b z) φ=-chi q*against b φ := by
    unfold against
    have he' : (fun z => -chi q*b z*φ z)=fun z => -chi q*(b z*φ z) := funext fun z => by ring
    rw [he',integral_const_mul]
  refine ⟨ambient_test_pairing_integrable hd hi hH φ ξ hpair hInt,hia,?_⟩
  rw [hphys,hM,hpair a₀,hpair d,he,hb']
  ring

end IGBlueprint.Lib.N4_1
