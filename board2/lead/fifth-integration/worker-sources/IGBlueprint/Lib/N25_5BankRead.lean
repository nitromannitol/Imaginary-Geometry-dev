import IGBlueprint.Lib.N25_5BankHarmonic
import IGBlueprint.Lib.N4_6FieldCompose

/-! The actual frozen pullback without an additive correction uses the
same pushed tests as the bank covariance estimates. In the event of
avoidance, the difference of the two pulled-back residual fields gives
the harmonic difference of the two consistent mean lifts. -/

set_option autoImplicit false
noncomputable section

open Set Filter Topology MeasureTheory
open IGBlueprint QuantumZipper LQGMetric
open SupercriticalConformalCovariance SupercriticalConformalCovariance.ZBConformal

open scoped N25Bank

namespace IGBlueprint.Lib.N25_5BankRead

open N25_5BankPairing

/-- The actual bank test transport computes the frozen pullback pairing. -/
theorem pullAdd_zero_bank {U A : Window} {r : ℝ} {f : ℂ → ℂ}
    (hf : BankChartHyp[points A, r, f]) (hAU : A ≤ U) (T : Fld U) (ψ : Test (hCap r)) :
    pullAdd (hCap r) f (fun _ => 0) T ψ =
      T ((TestFunction.monoCLM ℝ (n₁ := ⊤) (n₂ := ⊤) (Ω₁ := bankImage hf) (Ω₂ := U)) (confPushTest (bankBijection hf) ψ)) := by
  let V := hCap r
  let W := bankImage hf
  let F := bankBijection hf
  have hWU : W ≤ U := (image_subset_iff.2 hf.2.2.2.1).trans hAU
  obtain ⟨P,hP,hPe,_,hPJ⟩ := N4_6FieldCompose.pullAdd_rule (U := U) (V := V) F.1 F.2.injOn
    (fun z hz => hWU (F.2.mapsTo hz)) (b := fun _ => 0) continuousOn_const
  let ρ := confPushTest F ψ
  let χ := (TestFunction.monoCLM ℝ (n₁ := ⊤) (n₂ := ⊤) (Ω₁ := W) (Ω₂ := U)) ρ
  have hχ : (χ : ℂ → ℝ) = ρ := by simp [χ, TestFunction.monoCLM_apply, hWU]
  have hEq : P ψ = χ := by
    ext y
    by_cases hy : y ∈ f '' points V
    · obtain ⟨z,hz,rfl⟩ := hy
      let g := Function.invFunOn f (points V)
      have hg (w : ℂ) (hw : w ∈ points V) : g (f w) = w := F.2.injOn.leftInvOn_invFunOn hw
      have hd := SmallGammaGeodesics.CC.hasDerivAt_leftInv V.isOpen F.1 F.2.injOn hg
        (show f z ∈ f '' points V from ⟨z,hz,rfl⟩)
      have hne : ‖deriv f z‖ ≠ 0 := norm_ne_zero_iff.2 (QuantumZipper.CA.deriv_ne_zero_of_injOn V.isOpen F.1 F.2.injOn hz)
      apply mul_right_cancel₀ (pow_ne_zero 2 hne)
      rw [hPJ ψ z hz]
      change ψ z = χ (f z) * ‖deriv f z‖^2
      rw [show χ (f z) = ρ (f z) from congrFun hχ (f z)]
      change ψ z = (W : Set ℂ).indicator (fun y => ‖deriv g y‖^2*ψ (g y)) (f z) * ‖deriv f z‖^2
      rw [indicator_of_mem (F.2.mapsTo hz),hd.deriv,hg z hz,norm_inv]
      field_simp [hne]
    · rw [image_eq_zero_of_notMem_tsupport fun h => hy (hP ψ h)]
      have hχs : tsupport χ ⊆ f '' points V := by
        rw [hχ]
        change tsupport ρ ⊆ f '' (V : Set ℂ)
        rw [F.2.image_eq]
        exact ρ.tsupport_subset
      rw [image_eq_zero_of_notMem_tsupport fun h => hy (hχs h)]
  rw [hPe T ψ,hEq]
  simp [χ,ρ,F,W]

/-- The harmonic bank difference is the difference of the two actual
residual pullbacks, in the same ambient representative. -/
theorem residual_difference_bank {U A B : Window} {r : ℝ} {f : ℂ → ℂ} {h M₁ M : Fld U}
    (hf : BankChartHyp[points A, r, f]) (hBA : B ≤ A) (hAU : A ≤ U)
    (hM₁ : HarmonicDist M₁ (points A)) (hM : HarmonicDist M (points B))
    (havoid : MapsTo f (halfDisk r) (points B)) :
    Harmonic (halfDisk r) (hvalue (M-M₁) ∘ f) ∧
      ∀ ψ : Test (hCap r),
        (pullAdd (hCap r) f (fun _ => 0) (h-M₁) ψ - pullAdd (hCap r) f (fun _ => 0) (h-M) ψ) =
          ∫ z, hvalue (M-M₁) (f z)*ψ z := by
  obtain ⟨hh,hr⟩ := N25_5BankHarmonic.harmonic_bank_difference hBA (hBA.trans hAU) hM₁ hM hf havoid
  refine ⟨hh,fun ψ => ?_⟩
  rw [pullAdd_zero_bank hf hAU,pullAdd_zero_bank hf hAU,← hr ψ]
  change h _ - M₁ _ - (h _ - M _) = M _ - M₁ _
  ring

end IGBlueprint.Lib.N25_5BankRead
