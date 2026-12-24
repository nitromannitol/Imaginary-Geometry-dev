import IGBlueprint.Lib.N12_2FinLocAsm
import IGBlueprint.Lib.N12_2FinBal
import IGBlueprint.Lib.N12_2FinEndFl
import IGBlueprint.Lib.N12_2FinEndFr
import IGBlueprint.Lib.N12_2FinViw
import IGBlueprint.Lib.N12_2FinJnt
import IGBlueprint.Lib.N12_2FinJntP
import IGBlueprint.Lib.N12_2FinOsc

/-!
# Node 12.2: exchange symmetry from stationarity

`n12_2_of`: node 12.2 from the statement of node 11.4 (`Fact11_4`), the only input which is not proved here.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N12_2Fin

open IGBlueprint IGBlueprint.Lib

/-- **Node 12.2**, from node 11.4. -/
theorem n12_2_of (h11 : Fact11_4) (k : ℝ) (hk : ordinary k) (p : Profile) (hp : p.valid) (hw : p.one = none)
    (ν : Measure Curve) (A : Measure Update) (hA : p.stepLaw k ν A) (hs : A.map Update.new = ν) :
    A.map Update.swap = A ∧ Given A Update.draws Update.old (p.redraw k ∘ shields) :=
  n12_2_of_steps h11 joinStep (fun _ hk _ hp hw => balStep hk hp hw) (fun _ hk _ hp hw => flipTV hk hp hw)
    (fun _ hk _ hp hw => freshTV hk hp hw) (fun _ hk _ hp hw S => ⟨pickStep hk hp hw S, viewStep S, oscStep hk hp hw S⟩)
    k hk p hp hw ν A hA hs

end IGBlueprint.Lib.N12_2Fin
