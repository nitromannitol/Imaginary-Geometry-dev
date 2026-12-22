import IGBlueprint.CoverKernelsData
import IGBlueprint.RadialCover

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint

/-- 66.1. Each conditional field includes the actual harmonic
boundary values. Pure gaps and traced intervals are distinguished
inside RoundCell.inherits, even on the joining disk. -/
theorem n66_1 (K : ℝ) (w : Word) (u : ℂ) (hK : narrow K)
    (hw : w.branching K) (hu : u ∈ H) :
    Conditional (w.field K) (geometricBanks K w u) id
      (fun Z J => ∃ d, coverFields K w u Z d J) := by
  sorry

end IGBlueprint
