import DL78.CxRoot
import DL78.CxHeld
import IGBlueprint.Lib.N78_MyvAsm
import IGBlueprint.Lib.N78_MxuFin
import IGBlueprint.Lib.N78_MvtFin
import IGBlueprint.Lib.N78_MylTxt
import IGBlueprint.Lib.N78_MxnEnd
import IGBlueprint.Lib.N78_Mxq
import IGBlueprint.Lib.N78_MymFlo

/-! The joins of `CxInputs.lean` to the proved theorems of `leo/78-80-11-pieces` at `8796e2a7`. NOT COMPILED: it waits for group L's
library on main. `cx_held` is c1's, moved to the words of `N78_MufWrd` (`DL78/CxHeld.lean`). -/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical ProbabilityTheory

namespace IGBlueprint.E3
open IGBlueprint IGBlueprint.AnnularCut IGBlueprint.Lib
attribute [-instance] IGBlueprint.curveTopology

theorem readStepM_of_eq (h : Lib.N78_Mxf.ReadStepEq) : Lib.N78_Myv.ReadStepM := by
  have hB := Lib.N78_Mxf.readStep_of_eq h
  intro p P hp hP u hu δ hm hf ht e D j
  obtain ⟨G, hG, hx⟩ := hB p P hp hP u hu δ hm hf ht e D j
  refine ⟨G, hG, hx.mono fun x a b Cn hC => ?_⟩
  obtain ⟨κ, E, St, hκ, hE, hSt, hg⟩ := a b Cn hC
  refine ⟨κ, E, St, hκ, hE, hSt, fun g hv => ?_⟩
  obtain ⟨Ln, hL, hae⟩ := hg g hv
  exact ⟨Ln, hL, hae.mono fun h a x' γ hW => a x' γ hW.1⟩

theorem cxMass_join (hW : Lib.N78_Myv.WorldStepM) (hSt : Lib.N78_Mxf.StopStep) (hCh : Lib.N78_Mxf.ChordStepB)
    (hRd : Lib.N78_Myv.ReadStepM) : CxMassStep := fun p P => cx_mass_ofM p P hW hSt hCh hRd

example : Lib.N78_Mxf.StopStep := Lib.N78_Mxu.stopStep
example : LinesValuedOnce := Lib.N78_Mvt.linesValuedOnce
example : TargetChange := targetChange
example : CxHeldStep := cx_held
example : CxTermStep := cx_term
example : CxSplitStep := cx_split
example : CxFlowStep := Lib.N78_Mym.cxFlow

end IGBlueprint.E3
