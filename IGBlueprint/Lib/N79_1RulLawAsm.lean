import IGBlueprint.Lib.N79_1RulLawCnd

/-!
# `LawStep`: the assembly

`lawStep_of`: `LawStep` from `LocStep`, `SureStep`, `NeatStep`, `ReadStep`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N79_1Rul.Law

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N79_1Rul LQGMetric

attribute [local instance] LQGMetric.standardBorelSpace_distOn

/-- **The assembly.** -/
theorem lawStep_of (hLo : LocStep) (hSu : SureStep) (hNe : NeatStep) (hRe : ReadStep) : LawStep := by
  intro p hp hL I hI hs hma second K hK
  have hP : IsProbabilityMeasure (I.gaussian p) := gaussStep p I hp hI
  have hQf : IsFiniteMeasure (onHeld p I second) := by unfold onHeld; infer_instance
  have hℓ : AEMeasurable (line p I second) (onHeld p I second) :=
    (aemeasurable_line (hL I hI hs)).mono_measure Measure.restrict_le_self
  have h1 : ∀ᵐ A ∂(onHeld p I second).map (line p I second), Neat I A second :=
    N79_1Image.ae_map_of_standard hℓ (hNe p hp hL I hI hs hma second)
  filter_upwards [h1, offStep_of hLo hSu p hp hL I hI hs hma second K hK] with A h2 ⟨h3, M, h4, h5⟩ a ha
  exact hRe p I second A (K A) M hp hI h3 h4 h5 h2 a ha

end IGBlueprint.Lib.N79_1Rul.Law
