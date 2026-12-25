import IGBlueprint.CommonGate

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N27_5

theorem seed_borel {X Y : Type} [MeasurableSpace X] [MeasurableSpace Y]
    (Q : Kernel (X × ℂ) Y) [IsMarkovKernel Q] {D : Set ((X × ℂ) × Y)}
    (hd : MeasurableSet D) :
    MeasurableSet {p | 0 < Q p (Prod.mk p ⁻¹' D)} ∧
    MeasurableSet {x | 0 < volume {z : ℂ | 0 < Q (x,z) (Prod.mk (x,z) ⁻¹' D)}} := by
  have h1 : MeasurableSet {p : X × ℂ | 0 < Q p (Prod.mk p ⁻¹' D)} :=
    measurableSet_lt measurable_const (Kernel.measurable_kernel_prodMk_left hd)
  refine ⟨h1, ?_⟩
  have h2 : Measurable fun x : X =>
      volume (Prod.mk x ⁻¹' {p : X × ℂ | 0 < Q p (Prod.mk p ⁻¹' D)}) :=
    measurable_measure_prodMk_left h1
  exact measurableSet_lt measurable_const h2
