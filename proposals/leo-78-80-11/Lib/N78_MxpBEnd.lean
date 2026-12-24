import IGBlueprint.Lib.N78_MxpBAsm
import IGBlueprint.Lib.N78_MucSee
import IGBlueprint.Lib.N78_MycTop

/-!
# Node 78.1: `held_diff_of`, from what is still open only

Of the eleven fields of `N78_Mud.DiffParts` ten are put in (`cell` and `meas` in the corrected words); `AgreeBoundary` is left.
The moving laws of the trial `hML` are `cx_flow` with `held_free`, `movingLaw_of_cross`.

* `held_diff_of`: from `AgreeBoundary`.
* `held_diff_of_tests`: from `PairSymmTests` in its place (FR78M); `MatchAe` is `N78_Myc.matchAe`.

This file needs the name `cutTurn` in `N78_1FinCutA` (before: `turn`, a name of `N78_MkvTxt`).
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N78_MxpB

open IGBlueprint IGBlueprint.E3 IGBlueprint.Lib.N78_Mhd

/-- **`held_diff`** from `AgreeBoundary` and the two moving laws of the trial. -/
theorem held_diff_of (hB : AgreeBoundary) (p : PairParameters) (P : Measure DirectedPair)
    (hp : p.good) (hP : OrderedResampling p P) (u : ℝ) (hu : SingleTips P u) (δ : Decor)
    (hm : ∀ e, Measurable (δ e)) (ht : TrueData p P δ) (J : Measure DirectedPair) (hJ : J = P) (e : Exp)
    (S : Source p J e) (D : ℝ) (hML : ∀ j : Bool, ∃ ρ κ, MovingLaw p (S.R (plain δ) u D) j ρ κ) (j : Bool) :
    ∀ᵐ ω ∂S.μ, (S.trial δ u D ω).test = true →
      LocallyIntegrable (fun x =>
        heldValue p (S.trial δ u D ω).data (pr (S.trial δ u D ω).crossing j) (!j) x -
        heldValue p (S.trial δ u D ω).data (pr (S.trial δ u D ω).crossing (!j)) j x) :=
  held_diff_boundary hB N78_Muc.seenSuccess p P hp hP u hu δ hm ht J hJ e S D hML j

/-- **`held_diff`** from the symmetry of the pair value on the tests and the two moving laws of the trial. -/
theorem held_diff_of_tests (hsym : N78_Mxa.PairSymmTests) (p : PairParameters) (P : Measure DirectedPair)
    (hp : p.good) (hP : OrderedResampling p P) (u : ℝ) (hu : SingleTips P u) (δ : Decor)
    (hm : ∀ e, Measurable (δ e)) (ht : TrueData p P δ) (J : Measure DirectedPair) (hJ : J = P) (e : Exp)
    (S : Source p J e) (D : ℝ) (hML : ∀ j : Bool, ∃ ρ κ, MovingLaw p (S.R (plain δ) u D) j ρ κ) (j : Bool) :
    ∀ᵐ ω ∂S.μ, (S.trial δ u D ω).test = true →
      LocallyIntegrable (fun x =>
        heldValue p (S.trial δ u D ω).data (pr (S.trial δ u D ω).crossing j) (!j) x -
        heldValue p (S.trial δ u D ω).data (pr (S.trial δ u D ω).crossing (!j)) j x) :=
  held_diff_tests hsym N78_Myc.matchAe N78_Muc.seenSuccess p P hp hP u hu δ hm ht J hJ e S D hML j

end IGBlueprint.Lib.N78_MxpB
