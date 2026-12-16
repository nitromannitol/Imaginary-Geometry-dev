import IGBlueprint.Lib.N2_2Exp
import InteractingSLE.Stochastic.Martingale.OptionalSampling

/-!
# Node 2.2, item 3: optional sampling for bounded complex martingales

A bounded adapted complex process with the multiplier martingale property (`MulMart`) has real and
imaginary parts that are martingales (`martingale_re_of_mulMart`, `martingale_im_of_mulMart`). With
continuous paths, optional sampling at bounded stops follows from Leo's real theorem
(`setIntegral_stoppedValue_eq_of_mulMart`).
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal

namespace IGBlueprint.Lib.N2_2Ito

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
  {𝓔 : Filtration ℝ≥0 mΩ} {Y : ℝ≥0 → Ω → ℂ} {C : ℝ}

theorem integrable_of_bdd {f : Ω → ℂ} (hf : AEStronglyMeasurable f P) (hb : ∀ ω, ‖f ω‖ ≤ C) :
    Integrable f P :=
  Integrable.of_bound (C := C) hf (Eventually.of_forall hb)

theorem setIntegral_eq_of_mulMart (hY : MulMart 𝓔 P Y) {s t : ℝ≥0} (hst : s ≤ t) {A : Set Ω}
    (hA : MeasurableSet[𝓔 s] A) : ∫ ω in A, Y t ω ∂P = ∫ ω in A, Y s ω ∂P := by
  have hAm : MeasurableSet A := 𝓔.le s A hA
  have hZ : StronglyMeasurable[𝓔 s] (A.indicator fun _ => (1 : ℂ)) :=
    stronglyMeasurable_const.indicator hA
  have h := hY hst hZ 1 fun ω => by
    by_cases h : ω ∈ A <;> simp [h, indicator]
  have e : ∀ u, (fun ω => A.indicator (fun _ => (1 : ℂ)) ω * Y u ω) = A.indicator (Y u) := by
    intro u; funext ω; by_cases h : ω ∈ A <;> simp [h, indicator]
  rw [e, e, integral_indicator hAm, integral_indicator hAm] at h
  exact h

theorem martingale_re_of_mulMart (hY : MulMart 𝓔 P Y)
    (hYa : ∀ u, StronglyMeasurable[𝓔 u] (Y u)) (hYb : ∀ u ω, ‖Y u ω‖ ≤ C) :
    Martingale (fun t ω => (Y t ω).re) 𝓔 P := by
  have hint : ∀ u, Integrable (Y u) P := fun u =>
    integrable_of_bdd ((hYa u).mono (𝓔.le u)).aestronglyMeasurable (hYb u)
  refine ⟨fun t => Complex.continuous_re.comp_stronglyMeasurable (hYa t), fun s t hst => ?_⟩
  refine (ae_eq_condExp_of_forall_setIntegral_eq (𝓔.le s) (hint t).re
    (fun A _ _ => (hint s).re.integrableOn) (fun A hA _ => ?_)
    (Complex.continuous_re.comp_stronglyMeasurable (hYa s)).aestronglyMeasurable).symm
  have h := setIntegral_eq_of_mulMart hY hst hA
  have h1 := integral_re (hint t).integrableOn (μ := P.restrict A)
  have h2 := integral_re (hint s).integrableOn (μ := P.restrict A)
  simp only [RCLike.re_to_complex] at h1 h2 ⊢
  rw [h1, h2, h]

theorem martingale_im_of_mulMart (hY : MulMart 𝓔 P Y)
    (hYa : ∀ u, StronglyMeasurable[𝓔 u] (Y u)) (hYb : ∀ u ω, ‖Y u ω‖ ≤ C) :
    Martingale (fun t ω => (Y t ω).im) 𝓔 P := by
  have hint : ∀ u, Integrable (Y u) P := fun u =>
    integrable_of_bdd ((hYa u).mono (𝓔.le u)).aestronglyMeasurable (hYb u)
  refine ⟨fun t => Complex.continuous_im.comp_stronglyMeasurable (hYa t), fun s t hst => ?_⟩
  refine (ae_eq_condExp_of_forall_setIntegral_eq (𝓔.le s) (hint t).im
    (fun A _ _ => (hint s).im.integrableOn) (fun A hA _ => ?_)
    (Complex.continuous_im.comp_stronglyMeasurable (hYa s)).aestronglyMeasurable).symm
  have h := setIntegral_eq_of_mulMart hY hst hA
  have h1 := integral_im (hint t).integrableOn (μ := P.restrict A)
  have h2 := integral_im (hint s).integrableOn (μ := P.restrict A)
  simp only [RCLike.im_to_complex] at h1 h2 ⊢
  rw [h1, h2, h]

/-- **Optional sampling** for a bounded continuous complex process with the multiplier
martingale property, at bounded stops. -/
theorem setIntegral_stoppedValue_eq_of_mulMart (hY : MulMart 𝓔 P Y)
    (hYa : ∀ u, StronglyMeasurable[𝓔 u] (Y u)) (hYb : ∀ u ω, ‖Y u ω‖ ≤ C)
    (hYc : ∀ ω, Continuous (Y · ω)) {σ σ' : Ω → WithTop ℝ≥0} (hσ : IsStoppingTime 𝓔 σ)
    (hσ' : IsStoppingTime 𝓔 σ') (hle : σ ≤ σ') {T : ℝ≥0} (hT : ∀ ω, σ' ω ≤ T) {A : Set Ω}
    (hA : MeasurableSet[hσ.measurableSpace] A) :
    ∫ ω in A, stoppedValue Y σ' ω ∂P = ∫ ω in A, stoppedValue Y σ ω ∂P := by
  have hre := martingale_re_of_mulMart hY hYa hYb
  have him := martingale_im_of_mulMart hY hYa hYb
  have hrc_re : ∀ ω t, ContinuousWithinAt (fun u => (Y u ω).re) (Ici t) t := fun ω t =>
    (Complex.continuous_re.comp (hYc ω)).continuousWithinAt
  have hrc_im : ∀ ω t, ContinuousWithinAt (fun u => (Y u ω).im) (Ici t) t := fun ω t =>
    (Complex.continuous_im.comp (hYc ω)).continuousWithinAt
  have hσT : ∀ ω, σ ω ≤ T := fun ω => (hle ω).trans (hT ω)
  have e1 := InteractingSLE.setIntegral_stoppedValue_eq_of_rightContinuous hre hrc_re hσ hσ' hle hT hA
  have e2 := InteractingSLE.setIntegral_stoppedValue_eq_of_rightContinuous him hrc_im hσ hσ' hle hT hA
  -- integrability of the complex stopped values
  have i1 := (InteractingSLE.tendsto_lintegral_stoppedValue_dyadicUpperTime hre.supermartingale
    hrc_re hσ' hT).2.1
  have i2 := (InteractingSLE.tendsto_lintegral_stoppedValue_dyadicUpperTime him.supermartingale
    hrc_im hσ' hT).2.1
  have i3 := (InteractingSLE.tendsto_lintegral_stoppedValue_dyadicUpperTime hre.supermartingale
    hrc_re hσ hσT).2.1
  have i4 := (InteractingSLE.tendsto_lintegral_stoppedValue_dyadicUpperTime him.supermartingale
    hrc_im hσ hσT).2.1
  have hc : ∀ ρ : Ω → WithTop ℝ≥0, Integrable (stoppedValue (fun t ω => (Y t ω).re) ρ) P →
      Integrable (stoppedValue (fun t ω => (Y t ω).im) ρ) P → Integrable (stoppedValue Y ρ) P := by
    intro ρ hr hi
    have e : stoppedValue Y ρ = fun ω => ((stoppedValue (fun t ω => (Y t ω).re) ρ ω : ℝ) : ℂ) +
        ((stoppedValue (fun t ω => (Y t ω).im) ρ ω : ℝ) : ℂ) * Complex.I := by
      funext ω; simp [stoppedValue, Complex.re_add_im]
    rw [e]
    exact hr.ofReal.add (hi.ofReal.mul_const _)
  have j1 := hc σ' i1 i2
  have j2 := hc σ i3 i4
  apply Complex.ext
  · have a1 := integral_re j1.integrableOn (μ := P.restrict A)
    have a2 := integral_re j2.integrableOn (μ := P.restrict A)
    simp only [RCLike.re_to_complex] at a1 a2
    rw [← a1, ← a2]
    exact e1.symm
  · have a1 := integral_im j1.integrableOn (μ := P.restrict A)
    have a2 := integral_im j2.integrableOn (μ := P.restrict A)
    simp only [RCLike.im_to_complex] at a1 a2
    rw [← a1, ← a2]
    exact e2.symm

end IGBlueprint.Lib.N2_2Ito
