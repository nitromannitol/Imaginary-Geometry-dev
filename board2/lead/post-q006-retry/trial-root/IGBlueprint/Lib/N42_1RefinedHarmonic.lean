import IGBlueprint.Lib.N42_1RefinedKernel
import IGBlueprint.Lib.N42_1HarmonicUnion
import IGBlueprint.Lib.N4_5M
import IGBlueprint.Lib.N21_2GivenCondDistrib

/-! The fiberwise refined conditional kernel and its harmonic mean can
be assembled jointly on the updated record. The equality of kernels
ensures that the harmonic mean and the Gaussian law use the same mean. -/

set_option autoImplicit false
noncomputable section

open Set Filter Topology MeasureTheory ProbabilityTheory LQGMetric
open scoped Classical NNReal ENNReal

namespace IGBlueprint.Lib.N42_1RefinedHarmonic

open N21_2 N42_1RefinedKernel N42_1HarmonicUnion InteractingSLE

variable {A R : Type} [MeasurableSpace A] [MeasurableSpace R] [MeasurableSpace.CountablyGenerated R]
  {μ : Measure A} [IsProbabilityMeasure μ] (κ : Kernel A HField) [IsMarkovKernel κ]
  {D : A × HField → R}

/-- Jointly Borel refined kernels with the specified scalar covariance
and harmonic distributional mean off the actual updated curve. -/
theorem exists_refined_harmonic (hD : Measurable D) {q : A × R → Curve} (hq : Measurable q)
    (hscalar : ∀ᵐ a ∂μ, ∀ᵐ g ∂κ a, ∀ φ : HTest, ∃ m : ℝ,
      ((condDistrib id (fun y => D (a,y)) (κ a)) (D (a,g))).map (fun y => y φ) =
        gaussianReal m (greenCov (N4_5K.offTr (q (a,D (a,g)))) φ φ).toNNReal)
    (hharm : ∀ᵐ a ∂μ, ∀ᵐ g ∂κ a,
      IsHarmonicDistOn (kernelMean hWin (condDistrib id (fun y => D (a,y)) (κ a)) (D (a,g)))
        (N4_5K.offTr (q (a,D (a,g))))) :
    ∃ K : Kernel (A × R) HField, IsMarkovKernel K ∧
      Given (μ ⊗ₘ κ) (fun p => (p.1,D p)) Prod.snd K ∧
      (∀ φ : HTest, ∀ᵐ p ∂μ ⊗ₘ κ, (K (p.1,D p)).map (fun g => g φ) =
        gaussianReal (kernelMean hWin K (p.1,D p) φ) (greenCov (N4_5K.offTr (q (p.1,D p))) φ φ).toNNReal) ∧
      ∀ᵐ p ∂μ ⊗ₘ κ, IsHarmonicDistOn (kernelMean hWin K (p.1,D p)) (N4_5K.offTr (q (p.1,D p))) := by
  obtain ⟨K,hK,hGiven,hG⟩ := exists_refined_gaussian κ hD
    (V:=fun p=>N4_5K.offTr (q p)) (fun φ=>(N4_5M.measurable_cov_offTr φ φ).comp hq) hscalar
  letI := hK
  obtain ⟨L,hL,hLgiven,hSec⟩ := exists_conditional_fiber κ hD measurable_snd
  letI := hL
  let J (p : A × HField) := (p.1,D p)
  have hJ : Measurable J := measurable_fst.prodMk hD
  have hGL : Given (μ ⊗ₘ κ) J Prod.snd L :=
    given_compProd_mix hJ measurable_snd L (ae_of_all _ hLgiven)
  have hKL := given_kernel_unique hGiven hGL
  have hH : ∀ᵐ p ∂μ ⊗ₘ κ, IsHarmonicDistOn (kernelMean hWin L (J p)) (N4_5K.offTr (q (J p))) := by
    have hS : MeasurableSet {p : A × HField | IsHarmonicDistOn (kernelMean hWin L (J p)) (N4_5K.offTr (q (J p)))} :=
      measurable_harmonic_complement ((measurable_kernelMean hWin L).comp hJ) (hq.comp hJ)
    apply (Measure.ae_compProd_iff hS).2
    filter_upwards [hharm] with a ha
    filter_upwards [ha,hSec a] with g hg he
    change IsHarmonicDistOn (kernelMean hWin L (a,D (a,g))) (N4_5K.offTr (q (a,D (a,g))))
    have hm : kernelMean hWin L (a,D (a,g)) = kernelMean hWin (condDistrib id (fun y => D (a,y)) (κ a)) (D (a,g)) := by
      unfold kernelMean
      rw [he]
      rfl
    rw [hm]
    exact hg
  refine ⟨K,hK,hGiven,hG,?_⟩
  filter_upwards [hKL,hH] with p hp hh
  have hm : kernelMean hWin K (J p) = kernelMean hWin L (J p) := by
    unfold kernelMean
    change K (J p) = L (J p) at hp
    simp only [hp]
  change IsHarmonicDistOn (kernelMean hWin K (J p)) (N4_5K.offTr (q (J p)))
  rw [hm]
  exact hh

end IGBlueprint.Lib.N42_1RefinedHarmonic

#print axioms IGBlueprint.Lib.N42_1RefinedHarmonic.exists_refined_harmonic
