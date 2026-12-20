import LQGMetric.Field.ZeroBoundaryVar
import SupercriticalConformalCovariance.ZBConformal.Covariance
import IGBlueprint.Lib.N29_1BankEnergy

set_option autoImplicit false
noncomputable section
open Set Filter Topology MeasureTheory TopologicalSpace
open scoped ENNReal Real

namespace IGBlueprint.Lib.N29_1
open IGBlueprint
open QuantumZipper (zeroSpace dirichletEnergyOn zeroGFFTestCov)
open LQGMetric

/-- The variance of the difference of two tests is bounded by twice the sum
of their variances, on any Greenian domain. -/
theorem difference_variance_le {U : Opens ℂ} (hU : ZBAdmissible U) (φ ψ : TestOn U) :
    0 ≤ zeroGFFTestCov U (φ-ψ : TestOn U) (φ-ψ : TestOn U) ∧
      zeroGFFTestCov U (φ-ψ : TestOn U) (φ-ψ : TestOn U) ≤
        2*zeroGFFTestCov U φ φ+2*zeroGFFTestCov U ψ ψ := by
  have hφ := zeroGFFTestCov_self_nonneg hU φ
  have hψ := zeroGFFTestCov_self_nonneg hU ψ
  have hφψ := zeroGFFTestCov_self_nonneg hU (φ-ψ)
  have hbound : 0 ≤ 2*zeroGFFTestCov U φ φ+2*zeroGFFTestCov U ψ ψ := by positivity
  refine ⟨hφψ,(ENNReal.ofReal_le_ofReal_iff hbound).1 ?_⟩
  rw [ofReal_zeroGFFTestCov_self hU]
  refine iSup₂_le fun f hf => ?_
  have hfE := hf.2
  have hfi : Integrable (fun z => f z*φ z) :=
    (hf.1.1.continuous.mul φ.continuous).integrable_of_hasCompactSupport (hf.1.2.1.mul_right)
  have hfj : Integrable (fun z => f z*ψ z) :=
    (hf.1.1.continuous.mul ψ.continuous).integrable_of_hasCompactSupport (hf.1.2.1.mul_right)
  have he : (∫ z, f z*((φ-ψ : TestOn U) : ℂ → ℝ) z) =
      (∫ z, f z*φ z)-(∫ z, f z*ψ z) := by
    have heq : (fun z => f z*((φ-ψ : TestOn U) : ℂ → ℝ) z) =
        fun z => f z*φ z-f z*ψ z := by
      funext z
      change f z*(φ z-ψ z) = _
      ring
    rw [heq,integral_sub hfi hfj]
  have hle (χ : TestOn U) : (∫ z, f z*χ z)^2/dirichletEnergyOn U f ≤ zeroGFFTestCov U χ χ :=
    (ENNReal.ofReal_le_ofReal_iff (zeroGFFTestCov_self_nonneg hU χ)).1
      ((le_iSup₂ (f := fun g (_ : g ∈ {g ∈ zeroSpace (U : Set ℂ) | 0 < dirichletEnergyOn U g}) =>
        ENNReal.ofReal ((∫ z, g z*χ z)^2/dirichletEnergyOn U g)) f hf).trans_eq
          (ofReal_zeroGFFTestCov_self hU χ).symm)
  rw [he]
  apply ENNReal.ofReal_le_ofReal
  have hh := (div_le_iff₀ hfE).1 (hle φ)
  have hh' := (div_le_iff₀ hfE).1 (hle ψ)
  apply (div_le_iff₀ hfE).2
  nlinarith [sq_nonneg ((∫ z, f z*φ z)+(∫ z, f z*ψ z))]

/-- Thus two sequences whose individual variances vanish have differences with
vanishing variance on the same domain. -/
theorem difference_variance_tendsto {U : Opens ℂ} (hU : ZBAdmissible U) (φ ψ : ℕ → TestOn U)
    (hφ : Tendsto (fun n => zeroGFFTestCov U (φ n) (φ n)) atTop (𝓝 0))
    (hψ : Tendsto (fun n => zeroGFFTestCov U (ψ n) (ψ n)) atTop (𝓝 0)) :
    Tendsto (fun n => zeroGFFTestCov U (φ n-ψ n : TestOn U) (φ n-ψ n : TestOn U)) atTop (𝓝 0) := by
  have h := (hφ.const_mul 2).add (hψ.const_mul 2)
  simp only [mul_zero,add_zero] at h
  exact squeeze_zero (fun n => (difference_variance_le hU (φ n) (ψ n)).1)
    (fun n => (difference_variance_le hU (φ n) (ψ n)).2) h

end IGBlueprint.Lib.N29_1
