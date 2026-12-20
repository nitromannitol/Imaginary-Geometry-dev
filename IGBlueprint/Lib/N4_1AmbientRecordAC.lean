import IGBlueprint.Lib.N4_1ShareKernel
import Mathlib.Probability.Kernel.RadonNikodym

/-! Conditional absolute continuity established on the common stopped
path experiment descends to the actual record marginal. Measurability
is automatic for the two finite conditional kernels. -/
set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set
namespace IGBlueprint.Lib.N4_1

theorem ambient_record_ac_of_samples {U : Window} {μ ν : Measure (Curve × Fld U)}
    [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {Z : Ω → Curve}
    (hZ : AEMeasurable Z P) (hcover : μ.fst ≪ P.map Z) (hpath : μ.fst ≪ ν.fst)
    (hfield : ∀ᵐ ω ∂P, μ.condKernel (Z ω) ≪ ν.condKernel (Z ω)) : μ ≪ ν := by
  apply ac_of_conditional_fields hpath
  apply hcover.ae_le
  exact (ae_map_iff hZ (Kernel.measurableSet_absolutelyContinuous μ.condKernel ν.condKernel)).2 hfield

theorem ambient_record_equivalent_of_samples {U : Window} {μ ν : Measure (Curve × Fld U)}
    [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {Z : Ω → Curve}
    (hZ : AEMeasurable Z P) (hμ : Equivalent μ.fst (P.map Z)) (hν : Equivalent ν.fst (P.map Z))
    (hfield : ∀ᵐ ω ∂P, Equivalent (μ.condKernel (Z ω)) (ν.condKernel (Z ω))) : Equivalent μ ν :=
  ⟨ambient_record_ac_of_samples hZ hμ.1 (hμ.1.trans hν.2) (hfield.mono fun _ h => h.1),
    ambient_record_ac_of_samples hZ hν.1 (hν.1.trans hμ.2) (hfield.mono fun _ h => h.2)⟩

end IGBlueprint.Lib.N4_1
