import IGBlueprint.S48BlockData
import IGBlueprint.HighSlit
import IGBlueprint.Lib.N48_1Fin
import IGBlueprint.S34Cells
import IGBlueprint.S36Jordan

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint

/-- 48.1. The reference section is fixed on the lower lift.
All disk labels use the walls alone. Intrinsic colors of the
reversed block are those of the exchanged unweighted field. -/
theorem n48_1 {Ω : Type} [MeasurableSpace Ω] (K : ℝ) (P : Measure Ω)
    (z : ℂ) (h : Ω → PlaneField) (L R : Ω → Ray)
    (hk : narrow K) (hp : IsProbabilityMeasure P)
    (hl : ordinarySample P (.plane (period (dual K))) (dual K) z (π/2) h L)
    (hr : ordinarySample P (.plane (period (dual K))) (dual K) z (-π/2) h R) :
    realCritical K ∧
    lowerLaw K P z (wallData L R) (wallSection (dual K) L h) (ordinaryContour (dual K) ∘ h) := by
  exact (Lib.N48_1Fin.dev48_1_of n34_4 n36_2) K P z h L R hk hp hl hr

end IGBlueprint
