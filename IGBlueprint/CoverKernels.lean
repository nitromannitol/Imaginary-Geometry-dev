import IGBlueprint.CoverKernelsData
import IGBlueprint.RadialCover
import IGBlueprint.Lib.N66_1Fin
import IGBlueprint.Lib.N50_2FinOne
import IGBlueprint.Lib.N65_1FinTop
import IGBlueprint.S34Inward
import IGBlueprint.S34Cells
import IGBlueprint.S35Targets
import IGBlueprint.S47Radial
import IGBlueprint.S57Rooted
import IGBlueprint.S63Graphs
import IGBlueprint.S65Original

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
  exact (Lib.N66_1Fin.n66_1_of ⟨n35_3,n47_2,(Lib.N50_2Fin.used50_2_of n34_2 n34_3 n34_4 n35_3),n63_7⟩ (Lib.N65_1Fin.strong_fin n35_3 n47_2 n57_2 n63_7) n65_3) K w u hK hw hu

end IGBlueprint
