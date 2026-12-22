import IGBlueprint.Lib.N34_3_CodeWalls

/-! Node 34.4, marked code: the two walls are a measurable function of the sample. -/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N34_4

variable {Ω : Type} [MeasurableSpace Ω]

/-- Piece 1. The two walls are a measurable function of the sample. -/
theorem markedWalls (k : ℝ) (P : Measure Ω) (z : ℂ) (h : Ω → PlaneField) (L R : Ω → Ray)
    (hk : 2 < k) (hu : k < 4) (hp : IsProbabilityMeasure P)
    (hl : ordinarySample P (.plane (period k)) k z (π/2) h L)
    (hr : ordinarySample P (.plane (period k)) k z (-π/2) h R) :
    AEMeasurable (wallData L R) P :=
  N34_3.walls_ae_flowing k P z h L R (by linarith) hu hp hl hr

end IGBlueprint.Lib.N34_4
