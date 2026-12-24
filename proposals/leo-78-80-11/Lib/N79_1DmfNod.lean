import IGBlueprint.Lib.N79_1DlvEnd
import IGBlueprint.Lib.N79_1DmeTop
import IGBlueprint.Lib.N79_1DmfEnd
import IGBlueprint.Lib.N79_1DmgTop
import IGBlueprint.Lib.N79_1DmhTop
import IGBlueprint.Lib.N79_1ConH78
import IGBlueprint.Lib.N79_1DmCross
import IGBlueprint.Lib.N79_1DkmTop
import IGBlueprint.Lib.N79_1DkfTop
import IGBlueprint.Lib.N79_1DkfMea
import IGBlueprint.Lib.N79_1DkrEnd
import IGBlueprint.Lib.N79_1DkfGph
import IGBlueprint.Lib.N79_1GwgTop
import IGBlueprint.Lib.N79_1RulDone
import IGBlueprint.Lib.N79_1PosFin

/-!
# Node 79.1 without hypotheses

`secondRemainder`: line 2 of the grown cut is the rest of line 2, from the four parts of `N79_1DlvPts` (`SideStep`, `DiskStep`, `ChordStep`, `TowerStep`), which are proved.
`n79_1`: the frozen statement of node 79.1, with the derivation at the end of `N79_1Dkm.n79_1_of_leaves` (N79_1ConRoot); none of the leaves there is used.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N79_1Dmf

open IGBlueprint IGBlueprint.AnnularCut
open IGBlueprint.Lib.N79_1Dkf hiding growsExist linesGiven markov

/-- **A disk of `J` is a disk of `I`.** -/
theorem diskStep : N79_1Dlv.DiskStep := diskStep_of N79_1Dme.sideStep

theorem secondRemainder {p : PairParameters} (hp : p.good) : Root79Transport.SecondRemainder p :=
  N79_1Dlv.secondRemainder_of_parts N79_1Dme.sideStep diskStep N79_1Dmg.chordStep N79_1Dmh.towerStep hp (N79_1Dkm.linesGiven hp)

/-- **Node 79.1.** -/
theorem n79_1 (p : PairParameters) (I : AnnularCut) (hp : p.good)
    (hI : I.marked) (hs : I.separated) (hm : I.outer.matched p) :
    I.twoGraphs p (I.experiment p) ∧
      (∀ A, I.twoGraphs p A → A =ᵐ[I.gaussian p] I.experiment p) ∧
      0 < I.successProbability p ∧
      I.twoRules p (I.selected p) ∧
      (∀ R, I.twoRules p R → R = I.selected p) ∧
      (∀ R : Measure OuterTrial, OuterTrial.observationKernel p R →
        Given (normalize (R.restrict {x | x.test = true})) OuterTrial.data OuterTrial.crossing
          (fun J => J.selected p)) ∧
      AnnularCut.growthMeasurable p ∧
      ∀ s ∈ Ioo 0 I.modulus, I.grows p s (I.unselectedGrowth p s) ∧ I.restarts p s ∧ I.growsAlong p s := by
  have h78 : N78_2 := N79_1Dkm.h78_proved
  have hL : ∀ J : AnnularCut, J.marked → J.separated → J.linesGiven p := N79_1Dkm.linesGiven hp
  have hR : ∀ I : AnnularCut, I.marked → I.separated → I.outer.matched p → I.twoRules p (I.selected p) := N79_1.crossing_rules p hp hL
  have hT : Root79Transport.Transport p := Root79Transport.transport p (fun I hI hs s hsm => ⟨_, (hL I hI hs).2.2.2.2.2 s hsm⟩) (nested p hp) (drivenLines p hp) (remainderStep p hp hL)
    N79_1Gwg.growGrow (Root79Transport.crossCarries_of_three p hp hL (N79_1.orderedReceived p hp hL) (remainderFull_first p hp hL) (secondRemainder hp))
  exact ⟨(hL I hI hs).1, fun A hA => graphsUniqueAe hp hI hs hA (hL I hI hs).1, N79_1.crossing_positive p hp hL I hI hs hm, hR I hI hs hm,
    fun R h => h78 I p hp hI hs hm R _ h (hR I hI hs hm), given_of hR h78 hp,
    QMeas.growthMeasurable_of p hp (nested p hp) (fun I hI _ => graphsUnique p I hp hI) (drivenLines p hp) fun I hI hs => ⟨(hL I hI hs).1, (hL I hI hs).2.2.2.2.2⟩,
    fun s hsm => ⟨(hL I hI hs).2.2.2.2.2 s hsm, restarts_of hp hL hT hI hs hm hsm, growsAlong_of (hL I hI hs) hI hsm⟩⟩

end IGBlueprint.Lib.N79_1Dmf
