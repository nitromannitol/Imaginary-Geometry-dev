import IGBlueprint.Lib.N81_2FinEnd
import IGBlueprint.Lib.N81_2FinXon
import IGBlueprint.Lib.N81_2FinTrm
import IGBlueprint.Lib.N81_2FinRet
import IGBlueprint.Lib.N81_2FinSta
import IGBlueprint.Lib.N81_2FinGro
import IGBlueprint.Lib.N80_5FinJnMkn4
import IGBlueprint.Lib.N80_4MapAnalytic

/-!
# Node 81.2 from the nodes before it

`Stm81_2`: the text of the node. `n81_2_of_nodes`: the node from 77.2, 79.1, 80.1, 80.4, 80.5, 81.1 (their texts), `ExperimentsEndWell` (78.1 at the levels `u + s`, `u + t`), and the
open statements `XoneStep` (78.1), `GrownMark` and `GrowthAnalytic` (79.1).
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N81_2Fin

open IGBlueprint

/-- The text of node 81.2. -/
def Stm81_2 : Prop := ∀ (p : PairParameters) (_ : p.good) (j : ℝ × ℝ) (P : Measure DirectedPair) (_ : fixedEnds p j P),
    ∃ N : ℕ, ∃ E : ℕ → Set DirectedPair,
      Monotone E ∧ (∀ n, MeasurableSet (E n)) ∧ P (⋃ n, E n)ᶜ = 0 ∧
      ∀ n ≥ N, ∀ m ≥ n,
        ((P.restrict (E n)).map (tailStubObservation m ∘ Prod.fst)) ≪
          stubReference p j (-(m : ℝ)) (-(m : ℝ))

/-- **Node 81.2** from the nodes before it and the open statements. -/
theorem n81_2_of_nodes (h781 : Root812.ExperimentsEndWell) (h772 : Root812.T77_2) (h791 : SelSupplier3.T791) (h801 : SelSupplier3.T801)
    (h804 : Root812I.T804) (h805 : Root812I.T805M) (h811 : Root812.T81_1)
    (step : XoneStep) (hGM : QMeas.GrownMark) (hGA : QMeas.GrowthAnalytic) : Stm81_2 := by
  have hini : Root812.InitialGivenObservation :=
    Root812I.initial_root h772 h791 h801 h804 h805 (Root812I.retained_meas_of h772)
      (fun p _ => QGood.goodBorelAE Piece.rayAnalytic Piece.mapAnalytic p) (fun p _ I hI => QLines.gaussian_prob p I hI)
      (QMeas.growthAlong_of_marks h791 hGM hGA) (Root812I.stubStatistic h772)
  exact Root812.n81_2_root h781 h811 (singleLevel_of_step step) (Root812.endsAe h772) (Root812I.stub_measurability_of h772) (Root812.truncation h772) hini
    (Root812.terminalFromObservation h772) Root812.reversedEnds

end IGBlueprint.Lib.N81_2Fin

#print axioms IGBlueprint.Lib.N81_2Fin.n81_2_of_nodes
