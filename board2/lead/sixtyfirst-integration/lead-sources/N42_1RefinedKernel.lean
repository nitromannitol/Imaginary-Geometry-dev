import IGBlueprint.Lib.N21_2ConditionalFiber
import IGBlueprint.Lib.N21_2KernelMean
import IGBlueprint.Lib.N21_2GivenChar
import IGBlueprint.Lib.N21_2GivenPull
import IGBlueprint.Lib.N21_2CutStoppedField

/-! A jointly Borel conditional field kernel for a refined record. A
fiberwise Gaussian calculation and the measurable distributional mean
of the refined kernel supply the ambient conditional character. -/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology LQGMetric
open scoped NNReal ENNReal

namespace IGBlueprint.Lib.N42_1RefinedKernel

open N21_2

variable {A R : Type} [MeasurableSpace A] [MeasurableSpace R] [MeasurableSpace.CountablyGenerated R]
  {μ : Measure A} [IsProbabilityMeasure μ] (κ : Kernel A HField) [IsMarkovKernel κ]
  {D : A × HField → R}

/-- Refine the old record jointly for all its parameters. The means of the
pointwise Gaussian laws determine one Borel random distribution by the
existing Gaussian kernel mean construction. -/
theorem exists_refined_gaussian (hD : Measurable D) {V : A × R → Set ℂ}
    (hVm : ∀ φ : HTest, Measurable fun r => greenCov (V r) φ φ)
    (hscalar : ∀ᵐ a ∂μ, ∀ᵐ g ∂κ a, ∀ φ : HTest, ∃ m : ℝ,
      ((condDistrib id (fun y => D (a,y)) (κ a)) (D (a,g))).map (fun y => y φ) =
        gaussianReal m (greenCov (V (a,D (a,g))) φ φ).toNNReal) :
    ∃ K : Kernel (A × R) HField, IsMarkovKernel K ∧
      Given (μ ⊗ₘ κ) (fun p => (p.1,D p)) Prod.snd K ∧
      ∀ φ : HTest, ∀ᵐ p ∂μ ⊗ₘ κ, (K (p.1,D p)).map (fun g => g φ) =
        gaussianReal (kernelMean hWin K (p.1,D p) φ) (greenCov (V (p.1,D p)) φ φ).toNNReal := by
  obtain ⟨K,hK,hGiven,hSec⟩ := exists_conditional_fiber κ hD measurable_snd
  letI := hK
  have hR : Measurable fun p : A × HField => (p.1,D p) := measurable_fst.prodMk hD
  refine ⟨K,hK,given_compProd_mix hR measurable_snd K (ae_of_all _ hGiven),?_⟩
  intro φ
  let S : Set (A × HField) := {p | (K (p.1,D p)).map (fun g => g φ) =
        gaussianReal (kernelMean hWin K (p.1,D p) φ) (greenCov (V (p.1,D p)) φ φ).toNNReal}
  have hS : MeasurableSet S := measurableSet_prob_eq
    ((Measure.measurable_map _ (measurable_distOn_apply φ)).comp (K.measurable.comp hR))
    (measurable_gaussianReal.comp (((measurable_distOn_apply φ).comp ((measurable_kernelMean hWin K).comp hR)).prodMk
      (measurable_real_toNNReal.comp ((hVm φ).comp hR))))
    (fun p => (Measure.isProbabilityMeasure_map_iff (measurable_distOn_apply φ).aemeasurable).2 inferInstance)
  apply (Measure.ae_compProd_iff hS).2
  filter_upwards [hscalar] with a ha
  filter_upwards [ha,hSec a] with g hg he
  have hAll (ψ : HTest) : ∃ m : ℝ, (K (a,D (a,g))).map (fun y => y ψ) =
      gaussianReal m (greenCov (V (a,D (a,g))) ψ ψ).toNNReal := by rw [he]; exact hg ψ
  have hCoords (c : CoordJ) : ∃ m v, (K (a,D (a,g))).map (fun y => y (comb hWin c)) = gaussianReal m v := by
    obtain ⟨m,hm⟩ := hAll (comb hWin c)
    exact ⟨m,_,hm⟩
  obtain ⟨m,hm⟩ := hAll φ
  obtain ⟨c,hc⟩ := exists_comb_tendsto_all φ
  have hDiff (n : ℕ) : ∃ m v, (K (a,D (a,g))).map (fun y => y (comb hWin (c n)-φ)) = gaussianReal m v := by
    obtain ⟨m,hm⟩ := hAll (comb hWin (c n)-φ)
    exact ⟨m,_,hm⟩
  have hM := kernelMean_test hCoords φ hm c hc hDiff
  change (K (a,D (a,g))).map (fun y => y φ) = gaussianReal (kernelMean hWin K (a,D (a,g)) φ)
    (greenCov (V (a,D (a,g))) φ φ).toNNReal
  rw [hM]
  exact hm

/-- The conditional Gaussian kernel gives the literal GreenGiven law
when its covariance comes from the new record. -/
theorem greenGiven_of_kernel {Ω X : Type} [MeasurableSpace Ω] [MeasurableSpace X]
    {P : Measure Ω} [IsProbabilityMeasure P] {T : Ω → X} {F : Ω → HField}
    (hT : Measurable T) {K : Kernel X HField} [IsMarkovKernel K] (hK : Given P T F K)
    {V : Ω → Set ℂ} (hV : ∀ᵐ ω ∂P, IsOpen (V ω) ∧ V ω ⊆ H)
    (h : ∀ φ : HTest, ∀ᵐ ω ∂P, (K (T ω)).map (fun g => g φ) =
      gaussianReal (kernelMean hWin K (T ω) φ) (greenCov (V ω) φ φ).toNNReal) :
    GreenGiven P (readSigma P T) F (kernelMean hWin K ∘ T) V := by
  have hM := (measurable_kernelMean hWin K).comp hT
  refine ⟨hM.aemeasurable,fun B hB => ?_,fun φ => ?_⟩
  · let S := (kernelMean hWin K ∘ T) ⁻¹' B
    have hS : MeasurableSet[readSigma P T] S := MeasurableSpace.measurableSet_generateFrom
      ⟨hM hB,S,⟨(kernelMean hWin K) ⁻¹' B,measurable_kernelMean hWin K hB,rfl⟩,ae_of_all _ fun _=>Iff.rfl⟩
    exact ⟨S,hS,ae_of_all _ fun _=>Iff.rfl⟩
  · let f (g : HField) := cis (g φ)
    have hf : Measurable f := (show Continuous cis from by unfold cis; fun_prop).measurable.comp
      (measurable_distOn_apply φ)
    have hc := condExp_readSigma_given hT hK hf (fun g => (norm_cis (g φ)).le)
    filter_upwards [hc,h φ,hV] with ω hχ hG hO
    change P[f ∘ F | readSigma P T] ω = _
    rw [hχ]
    have he := gaussian_eval_char (InteractingSLE.LocalSets.zeroGFFTestCov_self_nonneg hO.1 hO.2 φ) hG (1:ℚ)
    simpa only [f,Rat.cast_one,one_mul,one_pow,Function.comp_apply,greenCov] using he

end IGBlueprint.Lib.N42_1RefinedKernel

#print axioms IGBlueprint.Lib.N42_1RefinedKernel.exists_refined_gaussian
#print axioms IGBlueprint.Lib.N42_1RefinedKernel.greenGiven_of_kernel
