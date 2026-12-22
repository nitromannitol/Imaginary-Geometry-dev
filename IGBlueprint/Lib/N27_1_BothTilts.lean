import IGBlueprint.Lib.N26_1ShiftInvariance
import IGBlueprint.Lib.PlaneIndex
import IGBlueprint.Lib.N27_1Route
import IGBlueprint.Lib.N27_1Data
import IGBlueprint.Lib.N25_6MaxCutGrounded

/-! 27.1: a tilt invariance transports a full event both ways. -/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N27_1
open IGBlueprint IGBlueprint.Lib LQGMetric
open N25_6

theorem BothTilts {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} (E : Ω ≃ᵐ Ω)
    {d : Ω → ℝ≥0∞} (hd : Measurable d) (hp : ∀ x, 0 < d x)
    (ht : (μ.withDensity d).map E = μ)
    {P : Ω → Prop} (h : ∀ᵐ x ∂μ, P x) :
    ∀ᵐ x ∂μ, P (E x) ∧ P (E.symm x) := by

  have hac : μ ≪ μ.withDensity d :=
    withDensity_absolutelyContinuous' hd.aemeasurable (Eventually.of_forall fun x => (hp x).ne')
  have h1 : ∀ᵐ x ∂μ, P (E x) := by
    have h2 : ∀ᵐ y ∂(μ.withDensity d).map E, P y := by rw [ht]; exact h
    exact hac.ae_le (ae_of_ae_map E.measurable.aemeasurable h2)
  have h3 : ∀ᵐ x ∂μ, P (E.symm x) := by
    have h2 : ∀ᵐ x ∂μ.withDensity d, P (E.symm (E x)) := by
      have h5 : ∀ᵐ x ∂μ.withDensity d, P x := (withDensity_absolutelyContinuous μ d).ae_le h
      exact h5.mono fun x hx => by rwa [E.symm_apply_apply]
    have h4 := N26_1.ae_map_equiv E (P := fun y => P (E.symm y)) h2
    rwa [ht] at h4
  exact h1.and h3

end IGBlueprint.Lib.N27_1
