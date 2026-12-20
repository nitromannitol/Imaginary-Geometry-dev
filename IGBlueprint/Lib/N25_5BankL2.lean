import IGBlueprint.Lib.N30_2EnergyTestFamily
import IGBlueprint.Lib.N25_5BankCovariance

/-! Continuity of the ordinary squared test norm for a family with common
bounded support, as used in the density step of the bank moment bound. -/

set_option autoImplicit false
noncomputable section

open Set Filter Topology MeasureTheory Metric
open scoped Distributions
open IGBlueprint LQGMetric

namespace IGBlueprint.Lib.N25_5BankL2

/-- Squared Lebesgue norm is continuous on a continuous family of tests
whose supports lie in a single finite-measure set. -/
theorem continuous_sqIntegral {V : Window} {Θ : Type} [TopologicalSpace Θ]
    {F : Θ → Test V} (hF : Continuous F) {K : Set ℂ}
    (hK : volume K ≠ ⊤) (hS : ∀ θ, tsupport (F θ) ⊆ K) :
    Continuous fun θ => ∫ z, (F θ z)^2 := by
  let μ : Measure ℂ := volume.restrict K
  letI : IsFiniteMeasure μ := ⟨by rw [Measure.restrict_apply_univ]; exact lt_top_iff_ne_top.2 hK⟩
  let L := N30_2EnergyTestFamily.integralPairingBCF (ν := μ) (integrable_const (1 : ℝ))
  let B := TestFunction.toBoundedContinuousFunctionCLM ℝ (Ω := V) (F := ℝ) (n := ⊤)
  have hc : Continuous fun θ => L ((B (F θ))^2) :=
    L.continuous.comp ((B.continuous.comp hF).pow 2)
  have he : (fun θ => L ((B (F θ))^2)) = fun θ => ∫ z, (F θ z)^2 := by
    funext θ
    change (∫ z in K, (1:ℝ)*(F θ z)^2) = _
    simp only [one_mul]
    exact setIntegral_eq_integral_of_forall_compl_eq_zero (fun z hz => by
      rw [image_eq_zero_of_notMem_tsupport (fun hs => hz (hS θ hs)),zero_pow (by decide : 2 ≠ 0)])
  rwa [he] at hc

end IGBlueprint.Lib.N25_5BankL2
