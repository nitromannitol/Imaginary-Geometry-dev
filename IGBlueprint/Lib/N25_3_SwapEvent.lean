import IGBlueprint.Lib.N25_3Union
import IGBlueprint.Lib.N21_2GivenCondDistrib
import IGBlueprint.Lib.N30_2NoiseContainment
import IGBlueprint.Lib.N30_2ReadIndependence

/-! 25.3: exchange an event with the conditional law given an observed restriction. -/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical
namespace IGBlueprint.Lib.N25_3

variable {Ω : Type} [mΩ : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {X Y : Type} [MeasurableSpace X] [MeasurableSpace Y]

theorem SwapEvent {h : Ω → X} (hh : Measurable h) {L : X → Y} (hl : Measurable L)
    {K : Kernel Y X} [IsMarkovKernel K] (hk : Given P (L ∘ h) h K)
    {E : Set Ω} (he : MeasurableSet E)
    (hc : condExp (readSigma P h) P (E.indicator (1 : Ω → ℝ)) =ᵐ[P]
      condExp (readSigma P (L ∘ h)) P (E.indicator (1 : Ω → ℝ)))
    {T : Set X} (ht : MeasurableSet T) :
    P (E ∩ h ⁻¹' T) = ∫⁻ ω in E, K (L (h ω)) T ∂P := by
  set F : Ω → Y := L ∘ h with hF
  set D : Set Ω := h ⁻¹' T with hD
  have hDm : MeasurableSet D := hh ht
  set Y0 : Ω → ℝ := D.indicator (1 : Ω → ℝ) with hY0
  have hY0i : Integrable Y0 P := (integrable_const (1 : ℝ)).indicator hDm
  have h1le : readSigma P h ≤ mΩ := N30_2ReadIndependence.readSigma_le_ambient h
  have h2le : readSigma P F ≤ mΩ := N30_2ReadIndependence.readSigma_le_ambient F
  have hDs : MeasurableSet[readSigma P h] D :=
    MeasurableSpace.measurableSet_generateFrom
      ⟨hDm, D, ⟨T, ht, rfl⟩, Eventually.of_forall fun _ => Iff.rfl⟩
  have hY0m : AEStronglyMeasurable[readSigma P h] Y0 P :=
    (stronglyMeasurable_const.indicator hDs).aestronglyMeasurable
  have hcond : condExp (readSigma P F) P Y0 =ᵐ[P] fun ω => (K (F ω) T).toReal :=
    condExp_read_given hk ht
  set Z' : Ω → ℝ := condExp (readSigma P F) P (E.indicator (1 : Ω → ℝ)) with hZ'
  set Y1 : Ω → ℝ := condExp (readSigma P F) P Y0 with hY1
  have h3 : (∫ ω in E, Y0 ω ∂P) = ∫ ω, Y0 ω * Z' ω ∂P := by
    rw [N30_2NoiseContainment.integral_mul_condExp_indicator h1le hY0i hY0m he]
    exact integral_congr_ae (hc.mono fun ω hω => by simp only [hω])
  have hZ'1 : ∀ᵐ ω ∂P, ‖Z' ω‖ ≤ 1 := by
    have h := ae_bdd_condExp_of_ae_bdd (m := readSigma P F) (μ := P) (R := 1)
      (f := E.indicator (1 : Ω → ℝ)) (Eventually.of_forall fun ω => by
        by_cases hω : ω ∈ E <;> simp [hω])
    exact h.mono fun ω hω => by simpa [Real.norm_eq_abs] using hω
  have hprod : Integrable (Y0 * Z') P :=
    hY0i.mul_bdd (c := 1) integrable_condExp.aestronglyMeasurable hZ'1
  have h4 : (∫ ω, Y0 ω * Z' ω ∂P) = ∫ ω, Y1 ω * Z' ω ∂P := by
    have h := condExp_mul_of_stronglyMeasurable_right (μ := P) (m := readSigma P F)
      (f := Y0) (g := Z') stronglyMeasurable_condExp hprod hY0i
    calc (∫ ω, Y0 ω * Z' ω ∂P) = ∫ ω, (condExp (readSigma P F) P (Y0 * Z')) ω ∂P :=
          (integral_condExp h2le).symm
      _ = ∫ ω, Y1 ω * Z' ω ∂P := integral_congr_ae (h.mono fun ω hω => hω)
  have h5 : (∫ ω in E, Y1 ω ∂P) = ∫ ω, Y1 ω * Z' ω ∂P :=
    N30_2NoiseContainment.integral_mul_condExp_indicator h2le integrable_condExp
      stronglyMeasurable_condExp.aestronglyMeasurable he
  have h6 : (∫ ω in E, Y0 ω ∂P) = ∫ ω in E, (K (F ω) T).toReal ∂P := by
    rw [h3, h4, ← h5]
    exact integral_congr_ae (ae_restrict_of_ae hcond)
  have hKm : AEMeasurable (fun ω => K (F ω) T) (P.restrict E) :=
    ((K.measurable_coe ht).comp (hl.comp hh)).aemeasurable
  have hlt : ∀ᵐ ω ∂(P.restrict E), K (F ω) T < ∞ :=
    Eventually.of_forall fun ω => measure_lt_top _ _
  have h7 : (∫ ω in E, Y0 ω ∂P) = (P (E ∩ D)).toReal := by
    rw [hY0, integral_indicator_one hDm, measureReal_def, Measure.restrict_apply hDm,
      Set.inter_comm]
  rw [h7, integral_toReal hKm hlt] at h6
  have hfin : ∫⁻ ω in E, K (F ω) T ∂P ≠ ∞ := by
    refine ne_top_of_le_ne_top (measure_ne_top (P.restrict E) univ) ?_
    rw [← lintegral_one]
    exact lintegral_mono fun ω => prob_le_one
  exact (ENNReal.toReal_eq_toReal_iff' (measure_ne_top _ _) hfin).1 h6

end IGBlueprint.Lib.N25_3
