import IGBlueprint.Lib.N66_1FinTop
import IGBlueprint.Lib.N66_1FinCelEnd
import IGBlueprint.Lib.N65_4Fin
import IGBlueprint.Lib.N65_4FinLap

/-!
# Node 66.1: reduction to the heights in the cells

`inputs`: all inputs of the steps from 35.3, 47.2, the first clause of 50.2, 63.7, 65.1 (strong form) and 65.3. `cellStep`: every disk has a valid cell.
`of_read`: 66.1 from these inputs and `ReadStep`, the heights of the field in the valid cells. No module which 66.3 imports may import this one.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology

namespace IGBlueprint.Lib.N66_1Fin

open IGBlueprint IGBlueprint.Lib

/-- **All inputs of the steps.** -/
theorem inputs (hi : N66_3Fin.Inp) (h651 : N65_1Fin.Strong) (h653 : N65_3Fin.Statement) : Inputs :=
  inputs_of hi (N65_4Fin.statement_of_inp hi h651 h653) (N65_4Fin.rideStep hi h651 h653)
    (N65_4Fin.realStep_of (N65_4Fin.lapRule'_of hi h651) hi.h645 (N65_4Fin.rooted_ae hi))

/-- **Every disk of the banks has a valid cell.** -/
theorem cellStep (hi : N66_3Fin.Inp) (h651 : N65_1Fin.Strong) : CellStep := cellStep_of (N65_4Fin.lapRule'_of hi h651)

/-- **66.1 from the heights in the valid cells.** -/
theorem of_read (hR : ReadStep) (h35 : Open35_3) (h47 : N47_2Fin.Statement) (h50 : N57_2Fin.Used50_2) (h63 : N63_7Fin.Goal) (h651 : N65_1Fin.Strong)
    (h653 : N65_3Fin.Statement) : ∀ (K : ℝ) (w : Word) (u : ℂ) (_hK : narrow K) (_hw : w.branching K) (_hu : u ∈ H),
    Conditional (w.field K) (geometricBanks K w u) id (fun Z J => ∃ d, coverFields K w u Z d J) :=
  of_cells (cellStep ⟨h35, h47, h50, h63⟩ h651) hR (inputs ⟨h35, h47, h50, h63⟩ h651 h653)

end IGBlueprint.Lib.N66_1Fin
