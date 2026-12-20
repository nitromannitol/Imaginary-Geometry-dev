import IGBlueprint.Fields

set_option autoImplicit false
noncomputable section
open MeasureTheory Set Topology
namespace IGBlueprint.Lib.N25_2
open IGBlueprint
variable {W : Window}

/-- `g φ` is integrable when `g` is continuous on `W` and `φ` is a test on `W`. -/
theorem integrable_mul_test {g : ℂ → ℝ} (hg : ContinuousOn g (points W)) (φ : Test W) :
    Integrable fun z => g z * φ z := by
  have hK : IsCompact (tsupport φ) := φ.hasCompactSupport.isCompact
  have hsub : tsupport φ ⊆ points W := φ.tsupport_subset
  refine IntegrableOn.integrable_of_forall_notMem_eq_zero (s := tsupport φ)
    (ContinuousOn.integrableOn_compact hK ((hg.mono hsub).mul φ.continuous.continuousOn)) ?_
  intro z hz
  rw [image_eq_zero_of_notMem_tsupport hz, mul_zero]

end IGBlueprint.Lib.N25_2
