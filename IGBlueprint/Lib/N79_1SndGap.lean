import IGBlueprint.Lib.N79_1FomEnd
import IGBlueprint.Lib.N79_1PdvRep
import IGBlueprint.Lib.N79_1FedSnfEnd
import IGBlueprint.Lib.N79_1FedSnfDsk

/-!
# Node 79.1, the second line: everything from one statement

`ForeMoveStep` and the stay at a repeated contact are proved. What is left of the second line is `ForeGapStep`, its law
at a typical starting position.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped NNReal ENNReal Real Classical
open IGBlueprint IGBlueprint.QLines IGBlueprint.Lib.N79_1Fed
open IGBlueprint.Lib.N79_1FedSnd (TurnAt MissAt WeightAt HitAt StayInAt StayFreshAt StayRepeatAt FollowsEdgeAt edge_smallS followsEdgeAt_of)
open IGBlueprint.Lib.N79_1Trw (DiskRefAt turnAt_ref missAt_true weightAt_of hitAt_of tailTrue_ref cornerStep follows_smallR)
open IGBlueprint.Lib.N79_1Sty (InnerAt stayInAt_of stayFreshAt_of)
open IGBlueprint.Lib.N79_1Fof (ForeGapStep ForeMoveStep)

namespace IGBlueprint.Lib.N79_1FedSnf

theorem diskRef_of_gap (h : N79_1Fof.ForeGapStep) : N79_1Trw.DiskRefAt true := diskRefAt_true h N79_1Fom.foreMoveStep

/-- `fore_edge` from the one open statement. -/
theorem fore_edge_of_gap (h : N79_1Fof.ForeGapStep) (p : PairParameters) (I : AnnularCut) (hp : p.good) (hI : I.marked)
    (hs : I.separated) (ht : TipRead I) (x : ℝ) (hx : x ∈ Ioo 0 I.modulus)
    (L : CircleWord → Measure DiskPair) (hL : IGBlueprint.Lib.N21_1Parts.DiskKernelsBody p.q 0 (refC p + p.d) L) :
    ∀ᵐ y ∂L (foreWord p I), ∀ A : Curve, A.start = I.start true → RefPath I x y.1 A → ∀ h : Fld I.window,
      restrictField (collar I (mid I x)) h = toCollar p I (mid I x) (shift y.2 (-p.d)) →
      ∀ t ∈ Ico (0 : ℝ) 1, A.run t ∈ I.base →
      ∃ (c ε : ℚ) (y a b : ℝ), 0 < ε ∧ 2*(ε : ℝ) < min π I.modulus ∧ |y-c| < ε ∧
        ((t = 0 ∧ a = 0 ∧ y = I.force) ∨ (0 < a ∧ a < t ∧ ∃ x : ℚ, y = x)) ∧
        ((I.edgeSteps p c ε).word p.q (-y) (AnnularCut.pathAngle p true)).ready ∧ t < b ∧ b < 1 ∧
        (A.part a b).subarc (I.edgeLine p true c ε y h) :=
  fore_edge_of_parts h N79_1Fom.foreMoveStep (N79_1Pdv.stayRepeat_ref (diskRef_of_gap h)) p I hp hI hs ht x hx L hL

end IGBlueprint.Lib.N79_1FedSnf
