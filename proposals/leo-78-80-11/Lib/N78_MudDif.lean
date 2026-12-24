import IGBlueprint.Lib.N78_MudOff
import IGBlueprint.Lib.N78_MhdDif
import IGBlueprint.Lib.N78_MhqFin

/-!
# Node 78.1: `held_diff` from what is still open

`DiffParts`: the open statements of the node which the proof uses, each in the words of `N78_MhdWrd`; `pair_agree_off` and `flowMean_sq` are put in.
`held_diff_laws`: `held_diff` from them and from the two moving laws of the one trial (with the field 0). It does not ask for `CrossLaw`, which is
false for `j = true` until `Succeeds` has the clause on the unit disk. `held_diff_parts`: the same from `CrossLaw` and `HeldFree`, for the changed words.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N78_Mud

open IGBlueprint IGBlueprint.E3 IGBlueprint.Lib.N78_Mhd

theorem agreeOff : AgreeOff := fun p P hp hP u hu δ hm ht J hJ e S D hae j ρ κ hML =>
  pair_agree_off p P hp hP u hu δ hm ht J hJ e S D hae j ρ κ hML

theorem flowSq : FlowMeanSq := fun q hq M => flowMean_sq q hq M

/-- What `held_diff` still takes from the node. -/
structure DiffParts : Prop where
  chambers : ChambersExist
  cell : CorrCell
  off : CorrOff
  cum : CumBound
  trace : HeldTrace
  boundary : AgreeBoundary
  harm : PairHarmonic
  harm' : PairHarmonicSecond
  meas : HeldMeasurable
  meas' : PairMeasurable
  seen : SeenSuccess

/-- **`held_diff`** from the open parts and the two moving laws of the trial. -/
theorem held_diff_laws (H : DiffParts) (p : PairParameters) (P : Measure DirectedPair)
    (hp : p.good) (hP : OrderedResampling p P) (u : ℝ) (hu : SingleTips P u) (δ : Decor)
    (hm : ∀ e, Measurable (δ e)) (ht : TrueData p P δ) (J : Measure DirectedPair) (hJ : J = P) (e : Exp)
    (S : Source p J e) (D : ℝ) (hML : ∀ j : Bool, ∃ ρ κ, MovingLaw p (S.R (plain δ) u D) j ρ κ) (j : Bool) :
    ∀ᵐ ω ∂S.μ, (S.trial δ u D ω).test = true →
      LocallyIntegrable (fun x =>
        heldValue p (S.trial δ u D ω).data (pr (S.trial δ u D ω).crossing j) (!j) x -
        heldValue p (S.trial δ u D ω).data (pr (S.trial δ u D ω).crossing (!j)) j x) := by
  have hm' : ∀ e, Measurable (plain δ e) := hm
  have ht' : TrueData p P (plain δ) := ht
  have hae : AEMeasurable (S.trial (plain δ) u D) S.μ := trial_measurable p P J hp hP u hu hJ e S (plain δ) hm' measurable_const D
  have key : ∀ j : Bool, ∀ᵐ ω ∂S.μ, (S.trial δ u D ω).test = true → LocallyIntegrable fun x =>
      pairValue p (S.trial δ u D ω).data false (S.trial δ u D ω).crossing x -
        heldValue p (S.trial δ u D ω).data (pr (S.trial δ u D ω).crossing j) (!j) x := fun j => by
    obtain ⟨ρ, κ, h⟩ := hML j
    filter_upwards [sample_diff hp hP hu hm' ht' hJ hae H.chambers H.cell H.off H.cum flowSq H.trace agreeOff H.boundary H.harm H.harm'
      H.meas H.meas' H.seen h] with ω h1
    have h2 : S.trial (plain δ) u D ω = withField (S.trial (plain δ) u D ω).field (S.trial δ u D ω) := plain_trial e δ u D _ _ _
    rw [near_trial, h2] at h1
    exact h1
  filter_upwards [key j, key (!j)] with ω h1 h2 h3
  have h4 := (h2 h3).sub (h1 h3)
  have e1 : (fun x => heldValue p (S.trial δ u D ω).data (pr (S.trial δ u D ω).crossing j) (!j) x -
        heldValue p (S.trial δ u D ω).data (pr (S.trial δ u D ω).crossing (!j)) j x) =
      (fun x => pairValue p (S.trial δ u D ω).data false (S.trial δ u D ω).crossing x -
        heldValue p (S.trial δ u D ω).data (pr (S.trial δ u D ω).crossing (!j)) (!!j) x) -
      fun x => pairValue p (S.trial δ u D ω).data false (S.trial δ u D ω).crossing x -
        heldValue p (S.trial δ u D ω).data (pr (S.trial δ u D ω).crossing j) (!j) x := by
    funext x
    rw [Bool.not_not]
    exact (sub_sub_sub_cancel_left _ _ _).symm
  rw [e1]; exact h4

/-- The same from `CrossLaw` and `HeldFree`. -/
theorem held_diff_parts (H : DiffParts) (hG : CrossLaw) (hF : HeldFree) (p : PairParameters) (P : Measure DirectedPair)
    (hp : p.good) (hP : OrderedResampling p P) (u : ℝ) (hu : SingleTips P u) (δ : Decor)
    (hm : ∀ e, Measurable (δ e)) (ht : TrueData p P δ) (J : Measure DirectedPair) (hJ : J = P) (e : Exp)
    (S : Source p J e) (D : ℝ) (j : Bool) :
    ∀ᵐ ω ∂S.μ, (S.trial δ u D ω).test = true →
      LocallyIntegrable (fun x =>
        heldValue p (S.trial δ u D ω).data (pr (S.trial δ u D ω).crossing j) (!j) x -
        heldValue p (S.trial δ u D ω).data (pr (S.trial δ u D ω).crossing (!j)) j x) :=
  held_diff_of hG hF H.chambers H.cell H.off H.cum flowSq H.trace agreeOff H.boundary H.harm H.harm' H.meas H.meas' H.seen
    p P hp hP u hu δ hm ht J hJ e S D j

end IGBlueprint.Lib.N78_Mud
