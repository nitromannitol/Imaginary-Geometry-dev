import IGBlueprint.Lib.N25_5BankRandomMoment

/-! Uniform collar moment bounds are stable under taking the actual
difference of two pulled residual distributions. -/

set_option autoImplicit false
noncomputable section

open Set Filter Topology MeasureTheory Metric
open scoped ENNReal
open IGBlueprint LQGMetric

namespace IGBlueprint.Lib.N25_5BankMoments

open N25_5BankRectangle

/-- Uniform square moment bound for deterministic compact chart tests in
an open subrectangle of a bank collar. -/
def CollarMoment {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) {r : ℝ}
    (D : Ω → Fld (hCap r)) (C : ℝ) : Prop :=
  ∀ {a b e s : ℝ}, a ≤ b → 0 ≤ e → s < r → bankRect a b e ⊆ ball 0 s →
    ∀ {O : Set ℂ}, IsOpen O → O ⊆ points (hCap r) → O ⊆ bankRect a b e →
    ∀ ψ : Test (hCap r), tsupport ψ ⊆ O →
      (∫⁻ ω, ENNReal.ofReal ((D ω ψ)^2) ∂P) ≤ ENNReal.ofReal (C*e^2*(∫ z, (ψ z)^2))

/-- Two measurable residual readings retain their actual difference in
one measurable field-valued version. -/
theorem aemeasurable_sub_field {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} {V : Window}
    {R S : Ω → Fld V} (hR : AEMeasurable R P) (hS : AEMeasurable S P) :
    AEMeasurable (fun ω => R ω - S ω) P := by
  let D (ω : Ω) := hR.mk R ω - hS.mk S ω
  have hD : Measurable D := measurable_distOn_iff.2 fun ψ =>
    ((measurable_distOn_apply ψ).comp hR.measurable_mk).sub ((measurable_distOn_apply ψ).comp hS.measurable_mk)
  refine ⟨D,hD,?_⟩
  filter_upwards [hR.ae_eq_mk,hS.ae_eq_mk] with ω h₁ h₂
  exact congrArg₂ (· - ·) h₁ h₂

/-- The difference of the two actual residuals has a collar variance
bound with coefficient four times the original coefficient. -/
theorem collarMoment_sub {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} {r C : ℝ}
    {R S : Ω → Fld (hCap r)} (hR : AEMeasurable R P) (hS : AEMeasurable S P)
    (hC : 0 ≤ C) (hRM : CollarMoment P R C) (hSM : CollarMoment P S C) :
    CollarMoment P (fun ω => R ω-S ω) (4*C) := by
  intro a b e s hab he hs hRect O hO hOV hOR ψ hψ
  let F (ω : Ω) := ENNReal.ofReal ((R ω ψ)^2)
  let G (ω : Ω) := ENNReal.ofReal ((S ω ψ)^2)
  let c := C*e^2*(∫ z, (ψ z)^2)
  have hc : 0 ≤ c := by dsimp [c]; positivity
  have hFm : AEMeasurable F P := ENNReal.measurable_ofReal.comp_aemeasurable (((measurable_distOn_apply ψ).comp_aemeasurable hR).pow_const 2)
  have hGm : AEMeasurable G P := ENNReal.measurable_ofReal.comp_aemeasurable (((measurable_distOn_apply ψ).comp_aemeasurable hS).pow_const 2)
  have hFb : (∫⁻ ω, F ω ∂P) ≤ ENNReal.ofReal c := hRM hab he hs hRect hO hOV hOR ψ hψ
  have hGb : (∫⁻ ω, G ω ∂P) ≤ ENNReal.ofReal c := hSM hab he hs hRect hO hOV hOR ψ hψ
  calc
    _ ≤ ∫⁻ ω, 2*F ω + 2*G ω ∂P := by
      apply lintegral_mono
      intro ω
      change ENNReal.ofReal ((R ω ψ - S ω ψ)^2) ≤ 2 * ENNReal.ofReal ((R ω ψ)^2) + 2 * ENNReal.ofReal ((S ω ψ)^2)
      rw [show (2:ℝ≥0∞) = ENNReal.ofReal 2 by norm_num]
      simp only [← ENNReal.ofReal_mul (by norm_num : (0:ℝ) ≤ 2)]
      rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
      exact ENNReal.ofReal_le_ofReal (by nlinarith [sq_nonneg (R ω ψ + S ω ψ)])
    _ = 2*(∫⁻ ω, F ω ∂P) + 2*(∫⁻ ω, G ω ∂P) := by
      rw [lintegral_add_left' (hFm.const_mul 2),lintegral_const_mul'' _ hFm,lintegral_const_mul'' _ hGm]
    _ ≤ 2*ENNReal.ofReal c + 2*ENNReal.ofReal c := by gcongr
    _ = _ := by
      rw [show (2:ℝ≥0∞) = ENNReal.ofReal 2 by norm_num]
      simp only [← ENNReal.ofReal_mul (by norm_num : (0:ℝ) ≤ 2)]
      rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
      congr 1
      dsimp only [c]
      ring

end IGBlueprint.Lib.N25_5BankMoments
