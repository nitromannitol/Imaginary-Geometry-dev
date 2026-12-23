import IGBlueprint.S48BlockData
import IGBlueprint.HighSlit

/-! The statement of node 48.1 as a proposition, for the files which the file of that node imports. -/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.Stm

/-- The statement of node 48.1. -/
abbrev n48_1 : Prop :=
  ∀ {Ω : Type} [MeasurableSpace Ω] (K : ℝ) (P : Measure Ω)
    (z : ℂ) (h : Ω → PlaneField) (L R : Ω → Ray)
    (hk : narrow K) (hp : IsProbabilityMeasure P)
    (hl : ordinarySample P (.plane (period (dual K))) (dual K) z (π/2) h L)
    (hr : ordinarySample P (.plane (period (dual K))) (dual K) z (-π/2) h R),
    realCritical K ∧
    lowerLaw K P z (wallData L R) (wallSection (dual K) L h) (ordinaryContour (dual K) ∘ h)

end IGBlueprint.Lib.Stm
