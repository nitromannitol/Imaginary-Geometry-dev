import IGBlueprint.Lib.N29_1BankDecay
import IGBlueprint.Lib.N29_1CovarianceComparison

set_option autoImplicit false
noncomputable section
open Set Filter Topology MeasureTheory TopologicalSpace
open scoped Real

namespace IGBlueprint.Lib.N29_1
open IGBlueprint
open LQGMetric
open SupercriticalConformalCovariance SupercriticalConformalCovariance.ZBConformal
open QuantumZipper (zeroGFFTestCov)

/-- Bank test variances vanish after conformal transport from a subdomain of the
half-plane containing their supports. The comparison uses the whole upper
half-plane variance, so it also applies with punctures left out of the chart. -/
theorem transported_bank_variance {o : Opening} (hv : o.valid) {V U : Opens ℂ}
    (hV : (V : Set ℂ) ⊆ QuantumZipper.H) {f : ℂ → ℂ} (hf : IsConformalBijection f V U)
    (φ : ℕ → TestOn V)
    (hφ : ∀ᶠ n in atTop, (φ n : ℂ → ℝ) =
      (bankTest (hCap (2*o.R)) (bumpIn o.interval) n : ℂ → ℝ)) :
    Tendsto (fun n => zeroGFFTestCov U (confPushTest hf (φ n)) (confPushTest hf (φ n)))
      atTop (𝓝 0) := by
  have hVH : (V : Set ℂ) ⊆ hWin := hV
  have hH : ZBAdmissible hWin := zbAdmissible_of_subset_H subset_rfl
  have hV' := zbAdmissible_of_subset_H hV
  have h := bank_variance_tendsto_zero hv
  refine squeeze_zero' ?_ ?_ h
  · exact Eventually.of_forall fun n => by
      rw [zeroGFFTestCov_conformal hf]
      exact zeroGFFTestCov_self_nonneg hV' _
  · filter_upwards [hφ] with n hn
    rw [zeroGFFTestCov_conformal hf]
    let ψ : HTest := ⟨(φ n : ℂ → ℝ), (φ n).contDiff, (φ n).hasCompactSupport, (φ n).tsupport_subset.trans hVH⟩
    have hh := zeroGFFTestCov_self_mono hVH hV' hH (φ n) ψ rfl
    change _ ≤ zeroGFFTestCov QuantumZipper.H (φ n) (φ n) at hh
    rw [hn] at hh
    rw [hn]
    exact hh

/-- In a smaller exterior domain, the very same physical tests have no larger
variance, provided their supports lie in the smaller domain. -/
theorem bank_variance_restrict {U V : Opens ℂ} (hUV : (U : Set ℂ) ⊆ V)
    (hU : ZBAdmissible U) (hV : ZBAdmissible V) (φ : ℕ → TestOn U) (ψ : ℕ → TestOn V)
    (he : ∀ᶠ n in atTop, (φ n : ℂ → ℝ) = (ψ n : ℂ → ℝ))
    (hψ : Tendsto (fun n => zeroGFFTestCov V (ψ n) (ψ n)) atTop (𝓝 0)) :
    Tendsto (fun n => zeroGFFTestCov U (φ n) (φ n)) atTop (𝓝 0) := by
  refine squeeze_zero' (Eventually.of_forall fun n => zeroGFFTestCov_self_nonneg hU _) ?_ hψ
  filter_upwards [he] with n hn
  exact zeroGFFTestCov_self_mono hUV hU hV (φ n) (ψ n) hn.symm

end IGBlueprint.Lib.N29_1
