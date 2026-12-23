import IGBlueprint.Lib.N81_1FinWpf
import IGBlueprint.Lib.N81_1FinCan
import IGBlueprint.Lib.N81_1FinMea
import IGBlueprint.Lib.N81_1FinCom
import IGBlueprint.Lib.N81_1FinRsv
import IGBlueprint.Lib.N81_2Fin
import IGBlueprint.Lib.N77_1FinCanon
import IGBlueprint.Lib.N77_2FinEnd
import IGBlueprint.Lib.N78_XoneTop

/-!
# Node 81.1 from the nodes before it

`Stm81_1`: the text of the node. `n81_1_of_nodes`: the node from 77.2, 79.1, 80.1, 80.4, 80.5 (their texts), `T781u` (78.1 at the levels `u + s`, `u + t`; it follows
from `ExperimentsEndWell` of 81.2 by `experiments_of`), `XoneStep` (single
tips, 78.1) and `GrowthAlong`. `n81_1_of_open`: the same with 77.2 and `XoneStep` put in and `GrowthAlong` reduced to `GrownMark` and `GrowthAnalytic`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N81_1Fin

open IGBlueprint

/-- The text of node 81.1. -/
def Stm81_1 : Prop := ∀ (p : PairParameters) (_ : p.good) (P : Measure DirectedPair)
    (_ : OrderedResampling p P),
    (∀ᵐ x ∂P, let j := windingStats p x.1
      x.1.windingEnds p j.1 j.2 ∧ x.2.windingEnds p j.1 j.2 ∧
        windingStats p x.2 = j) ∧
    Recovers P Prod.fst (fun x => windingStats p x.1) ∧
    Recovers P Prod.snd (fun x => windingStats p x.1) ∧
    Conditional P (windingStats p ∘ Prod.fst) id (fun _ J => OrderedResampling p J) ∧
    (∀ β, ∀ᵐ x ∂canonicalPair p β, (windingStats p x.1).1 = β) ∧
    OrderedResampling p.swap (P.map directedReverse)

/-- The experiments of 78.1 without the clause on the pole. -/
theorem experiments_of (h781 : Root812.ExperimentsEndWell) : Root811.T781u := by
  intro p P hp hP u hu
  obtain ⟨N, -, h⟩ := h781 p P hp hP u hu
  refine ⟨N, fun s t hs ht => ?_⟩
  obtain ⟨R, L, hR, hL⟩ := h s t hs ht
  exact ⟨R, L, fun n => ⟨(hR n).1, (hR n).2.1, (hR n).2.2.1, (hR n).2.2.2.1⟩, hL⟩

/-- The retained data at the levels `u + s`, `u + t`. -/
theorem retained_of (h772 : Root812.T77_2) : Root811.RetainedMeasW := by
  intro p P hp hP u _ s t
  have h := Root812I.stub_measurability_of h772 p hp P hP (u + s) (u + t)
  exact ⟨h.2, h.1.restrict⟩

/-- `FirstEndExists` from the nodes before it. -/
theorem firstEnd_of_nodes (h781 : Root811.T781u) (h772 : Root812.T77_2) (h791 : SelSupplier3.T791)
    (h801 : SelSupplier3.T801) (h804 : Root812I.T804) (h805 : Root812I.T805M) (step : N81_2Fin.XoneStep)
    (hGrow : ∀ p : PairParameters, p.good → Root812I.GrowthAlong p) : Root811.FirstEndExists :=
  Root811.firstEndExists_of_78u h781 (fun p P hp hP => N81_2Fin.singleLevel_of_step step p hp P hP)
    (Root812.endsAe h772) (retained_of h772) h791 h801 h804 h805
    (fun p P hp hP => (Root812.geometry_ae h772 p hp P hP).mono fun _ h => h.2.1)
    (fun p _ => QGood.goodBorelAE Piece.rayAnalytic Piece.mapAnalytic p) CrossBorel.crossingBorel
    (fun p _ I hI => QLines.gaussian_prob p I hI) hGrow Root811.wpFirst

/-- **Node 81.1** from the nodes before it and the open statements. -/
theorem n81_1_of_nodes (h781 : Root811.T781u) (h772 : Root812.T77_2) (h791 : SelSupplier3.T791)
    (h801 : SelSupplier3.T801) (h804 : Root812I.T804) (h805 : Root812I.T805M) (step : N81_2Fin.XoneStep)
    (hGrow : ∀ p : PairParameters, p.good → Root812I.GrowthAlong p) : Stm81_1 :=
  Root811.n81_1_root Root811.resamplingReversal (firstEnd_of_nodes h781 h772 h791 h801 h804 h805 step hGrow)
    Root811.firstEndCommon Root811.endReversal Root811.windingMeasurable (fun p hp β => N77_1Fin.resample p hp β)
    Root811.canonicalFirstEnd

/-- 77.2 in the words of 81.2. -/
theorem node77_2 : Root812.T77_2 := N77_2Fin.corrected

/-- **Node 81.1** with 77.2 and `XoneStep` put in and `GrowthAlong` reduced to its two open parts. -/
theorem n81_1_of_open (h781 : Root811.T781u) (h791 : SelSupplier3.T791) (h801 : SelSupplier3.T801)
    (h804 : Root812I.T804) (h805 : Root812I.T805M)
    (hGM : QMeas.GrownMark) (hGA : QMeas.GrowthAnalytic) : Stm81_1 :=
  n81_1_of_nodes h781 node77_2 h791 h801 h804 h805 N78_XoneFin.xoneStep (QMeas.growthAlong_of_marks h791 hGM hGA)

end IGBlueprint.Lib.N81_1Fin

#print axioms IGBlueprint.Lib.N81_1Fin.n81_1_of_nodes
#print axioms IGBlueprint.Lib.N81_1Fin.n81_1_of_open
