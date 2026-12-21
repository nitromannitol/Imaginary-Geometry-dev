import IGBlueprint.Lib.N42_1RefinedHarmonic
import IGBlueprint.Lib.N21_2GivenPull

/-! Return the refined Gaussian law and harmonic mean to the same
original ambient field after disintegrating by the preceding record.
The observed data retain the preceding record and the new event. -/

set_option autoImplicit false
noncomputable section

open Set Filter Topology MeasureTheory ProbabilityTheory LQGMetric
open scoped Classical NNReal ENNReal

namespace IGBlueprint.Lib.N42_1RefinedTransfer

open N21_2 N42_1RefinedKernel N42_1RefinedHarmonic InteractingSLE

/-- The fiberwise calculation under the old conditional field law
supplies the full ambient conditional law after the genuine update. -/
theorem refined_greenGiven {A R : Type} [MeasurableSpace A] [MeasurableSpace R]
    [MeasurableSpace.CountablyGenerated R] {P : Measure HField} [IsProbabilityMeasure P]
    {Z : HField → A} (hZ : Measurable Z) (κ : Kernel A HField) [IsMarkovKernel κ]
    (hOld : Given P Z id κ) {D : A × HField → R} (hD : Measurable D)
    {q : A × R → Curve} (hq : Measurable q)
    (hscalar : ∀ᵐ a ∂P.map Z, ∀ᵐ g ∂κ a, ∀ φ : HTest, ∃ m : ℝ,
      ((condDistrib id (fun y => D (a,y)) (κ a)) (D (a,g))).map (fun y => y φ) =
        gaussianReal m (greenCov (N4_5K.offTr (q (a,D (a,g)))) φ φ).toNNReal)
    (hharm : ∀ᵐ a ∂P.map Z, ∀ᵐ g ∂κ a,
      IsHarmonicDistOn (kernelMean hWin (condDistrib id (fun y => D (a,y)) (κ a)) (D (a,g)))
        (N4_5K.offTr (q (a,D (a,g))))) :
    let Y (g : HField) := (Z g,D (Z g,g))
    ∃ K : Kernel (A × R) HField, IsMarkovKernel K ∧ Given P Y id K ∧
      GreenGiven P (readSigma P Y) id (kernelMean hWin K ∘ Y) (fun g => N4_5K.offTr (q (Y g))) ∧
      ∀ᵐ g ∂P, IsHarmonicDistOn (kernelMean hWin K (Y g)) (N4_5K.offTr (q (Y g))) := by
  intro Y
  let J (g : HField) := (Z g,g)
  let C (p : A × HField) := (p.1,D p)
  have hJ : Measurable J := hZ.prodMk measurable_id
  have hC : Measurable C := measurable_fst.prodMk hD
  have hY : Measurable Y := hC.comp hJ
  obtain ⟨L,hL,hLe,hpair⟩ := N1_1.map_pair_eq_compProd hOld
  letI := hL
  have hmap : P.map J = P.map Z ⊗ₘ κ := by
    rw [← Measure.compProd_congr hLe]
    exact hpair
  letI : IsProbabilityMeasure (P.map Z) := (Measure.isProbabilityMeasure_map_iff hZ.aemeasurable).2 inferInstance
  obtain ⟨K,hK,hGiven,hScalar,hH⟩ := exists_refined_harmonic κ hD hq hscalar hharm
  letI := hK
  rw [←hmap] at hGiven hScalar hH
  have hNew : Given P Y id K := given_pullback hJ.aemeasurable K hGiven
  refine ⟨K,hK,hNew,?_,?_⟩
  · apply greenGiven_of_kernel hY hNew
      (ae_of_all _ fun g => ⟨(N4_5K.offTr (q (Y g))).isOpen,N4_5K.offTr_sub _⟩)
    intro φ
    exact ae_of_ae_map hJ.aemeasurable (hScalar φ)
  · exact ae_of_ae_map hJ.aemeasurable hH

end IGBlueprint.Lib.N42_1RefinedTransfer

#print axioms IGBlueprint.Lib.N42_1RefinedTransfer.refined_greenGiven
