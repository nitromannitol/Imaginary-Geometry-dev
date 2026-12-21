import IGBlueprint.Lib.N42_1HarmonicTransfer
import IGBlueprint.Lib.N4_1NoiseTransport
import SupercriticalConformalCovariance.Reversal.Inverse

/-! A supported physical test has its exact inverse-chart test, with
both its affine field evaluation and its Green covariance on every
open surviving part of the active chart. -/

set_option autoImplicit false
noncomputable section
open Set Filter Topology MeasureTheory
open SupercriticalConformalCovariance SupercriticalConformalCovariance.Reversal
open SupercriticalConformalCovariance.ZBConformal
open scoped Classical

namespace IGBlueprint.Lib.N42_1ActiveTests

open N4_6FieldCompose

theorem transport_test {C : Window} (hCH : C≤hWin) {f : ℂ→ℂ}
    (hf : IsConformalBijection f hWin C) {b : ℂ→ℝ} (hb : ContinuousOn b H)
    (φ : HTest) (hφ : tsupport (φ:ℂ→ℝ)⊆points C) :
    ∃ ψ : HTest,∃ c : ℝ,
      (∀ g : HField,pullAdd hWin f b g ψ=g φ+c) ∧
      ∀ V : Set ℂ,IsOpen V→V⊆H → greenCov (f '' V) φ φ=greenCov V ψ ψ := by
  let g := Function.invFunOn f H
  let χ : Test C := ⟨φ,φ.contDiff,φ.hasCompactSupport,hφ⟩
  let ψ : HTest := confPushTest (inverse_conformal hf) χ
  have hψval : (ψ:ℂ→ℝ)=SmallGammaGeodesics.CC.confPullFun f H χ :=
    confPushTest_inverse_eq_confPullFun hf χ
  have him : f '' H=points C := hf.2.image_eq
  have hχ : confPushTest hf ψ=χ := confPushTest_inverse_right hf χ
  obtain ⟨P,hPs,hP,hPi,hPj⟩ := pullAdd_rule hf.1 hf.2.injOn (hf.2.mapsTo.mono_right hCH) hb
  have hPφ : P ψ=φ := by
    ext z
    by_cases hz : z∈f '' H
    · obtain ⟨w,hw,rfl⟩ := hz
      have he := hPj ψ w hw
      have hval : ψ w=‖deriv f w‖^2*φ (f w) := by
        rw [show ψ w=(ψ:ℂ→ℝ) w from rfl,hψval]
        exact indicator_of_mem hw _
      rw [hval] at he
      exact mul_right_cancel₀ (pow_ne_zero _ (norm_ne_zero_iff.2
        (QuantumZipper.CA.deriv_ne_zero_of_injOn QuantumZipper.isOpen_H hf.1 hf.2.injOn hw)))
        (by rwa [mul_comm (‖deriv f w‖^2)] at he)
    · rw [image_eq_zero_of_notMem_tsupport (fun h=>hz (hPs ψ h)),
        image_eq_zero_of_notMem_tsupport (fun h=>hz (him.symm ▸ hφ h))]
  refine ⟨ψ,∫ z,b z*ψ z,fun h=>by rw [hP,hPφ],?_⟩
  intro V hV hVH
  have hOpen : IsOpen (f '' V) := QuantumZipper.CA.isOpen_image_of_injOn' hV (hf.1.mono hVH) (hf.2.injOn.mono hVH)
  have he := N4_1.greenCov_subdomain_transport hf hVH hV hOpen (rfl : f '' V=f '' V) ψ ψ
  rw [hχ] at he
  exact he

end IGBlueprint.Lib.N42_1ActiveTests

#print axioms IGBlueprint.Lib.N42_1ActiveTests.transport_test
