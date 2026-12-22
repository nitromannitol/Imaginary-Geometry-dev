import IGBlueprint.Lib.N27_1_PlaneStageCore
import IGBlueprint.Lib.N27_1_PlaneDominates

/-! Node 27.1, piece 9.07: a stage source when the field lives in the plane. -/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N27_1.Q025

open IGBlueprint IGBlueprint.Lib LQGMetric
open IGBlueprint.Lib.N27_1 N25_6
open TipCut
open N22_1 InteractingSLE.GFF

namespace Items

variable {Ω : Type} [MeasurableSpace Ω] {k : ℝ} {d : Exp Ω}

theorem planeStageSource (hk : flowing k) (seven : I7 k) (eight : I8 k)
    (hd : d.valid k) (hu : d.b.U = ⊤) (n : ℕ) :
    ∃ J, StageSource d k n J :=
  planeStageSource_of_dominates hk seven eight n (planeDominates hk hd hu n)

end Items

end IGBlueprint.Lib.N27_1.Q025
