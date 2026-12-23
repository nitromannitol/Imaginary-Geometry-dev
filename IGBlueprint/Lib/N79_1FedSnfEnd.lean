import IGBlueprint.Lib.N79_1FedSnfLev
import IGBlueprint.Lib.N79_1FedSnfDsk
import IGBlueprint.Lib.N79_1TrwTop
import IGBlueprint.Lib.N79_1StyIn

/-!
# Second line of node 79.1: `fore_edge` from the open parts

`lateFore_of_seven`: `LateFore` from the seven parts in the frame `InRefsAt true` of `N79_1FedSndPts`. `lateFore_of_disk`: the parts which are proved are put in; what is left is
the followed line in the disk at the cut words, `DiskRefAt true`, and `StayRepeatAt true`. `fore_edge_of_parts`: with `fore_followed` it rests on `ForeGapStep`, `ForeMoveStep` and
`StayRepeatAt true`. `followsEdgeAt_true_of_parts`: the same for `FollowsEdgeAt true`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N79_1FedSnf

open IGBlueprint IGBlueprint.QLines IGBlueprint.Lib.N79_1Fed
open IGBlueprint.Lib.N79_1FedSnd (TurnAt MissAt WeightAt HitAt StayInAt StayFreshAt StayRepeatAt FollowsEdgeAt edge_smallS followsEdgeAt_of)
open IGBlueprint.Lib.N79_1Trw (DiskRefAt turnAt_ref missAt_true weightAt_of hitAt_of tailTrue_ref cornerStep follows_smallR)
open IGBlueprint.Lib.N79_1Sty (InnerAt stayInAt_of stayFreshAt_of)
open IGBlueprint.Lib.N79_1Fof (ForeGapStep ForeMoveStep)

/-- `LateFore` from the seven parts of the others. -/
theorem lateFore_of_seven (hT : TurnAt true) (hM : MissAt true) (hW : WeightAt true) (hH : HitAt true) (g1 : StayInAt true) (g2 : StayFreshAt true)
    (g3 : StayRepeatAt true) : LateFore := lateFore_of_small (edge_smallS zeroAt_true freshAt_true hT hM hW hH g1 g2 g3)

/-- The rays along the line, from the followed line at the words of the cuts, as `N79_1Sty.innerAt_of`. -/
theorem innerAt_ref (hD : DiskRefAt true) : InnerAt true := by
  intro p I hp hI hs ht x hx L hL
  filter_upwards [follows_smallR true hD p I hp hI hs ht x hx L hL] with y hy A hA h hh t htt hK
  obtain ⟨c, z, δ, η, ε, a, b, h1, h2, h3, h4, h5, h6, h7, -, h8⟩ := hy A hA h hh t htt hK univ isOpen_univ (by
    obtain ⟨v, -, e⟩ := hK; exact ⟨v, mem_univ _, e⟩)
  exact ⟨c, z, δ, η, ε, a, b, h1, h2, h3, h4, h5, h6, h7, h8⟩

theorem lateFore_of_disk (hD : DiskRefAt true) (g3 : StayRepeatAt true) : LateFore :=
  lateFore_of_seven (turnAt_ref true hD) (missAt_true freshAt_true) (weightAt_of (tailTrue_ref hD)) (hitAt_of (tailTrue_ref hD) cornerStep)
    (stayInAt_of true (innerAt_ref hD)) (stayFreshAt_of true freshAt_true) g3

/-- `FollowsEdgeAt true` from the same parts. -/
theorem followsEdgeAt_true_of_parts (h1 : ForeGapStep) (h2 : ForeMoveStep) (g3 : StayRepeatAt true) : FollowsEdgeAt true :=
  have hD := diskRefAt_true h1 h2
  followsEdgeAt_of zeroAt_true freshAt_true (turnAt_ref true hD) (missAt_true freshAt_true) (weightAt_of (tailTrue_ref hD)) (hitAt_of (tailTrue_ref hD) cornerStep)
    (stayInAt_of true (innerAt_ref hD)) (stayFreshAt_of true freshAt_true) g3

/-- **`LateFore` from the three open parts.** -/
theorem lateFore_of_parts (h1 : ForeGapStep) (h2 : ForeMoveStep) (g3 : StayRepeatAt true) : LateFore := lateFore_of_disk (diskRefAt_true h1 h2) g3

/-- **`fore_edge`**, in the words of the other group, from the three open parts. -/
theorem fore_edge_of_parts (h1 : ForeGapStep) (h2 : ForeMoveStep) (g3 : StayRepeatAt true) (p : PairParameters) (I : AnnularCut) (hp : p.good) (hI : I.marked)
    (hs : I.separated) (ht : TipRead I) (x : ℝ) (hx : x ∈ Ioo 0 I.modulus)
    (L : CircleWord → Measure DiskPair) (hL : IGBlueprint.Lib.N21_1Parts.DiskKernelsBody p.q 0 (refC p + p.d) L) :
    ∀ᵐ y ∂L (foreWord p I), ∀ A : Curve, A.start = I.start true → RefPath I x y.1 A → ∀ h : Fld I.window,
      restrictField (collar I (mid I x)) h = toCollar p I (mid I x) (shift y.2 (-p.d)) →
      ∀ t ∈ Ico (0 : ℝ) 1, A.run t ∈ I.base →
      ∃ (c ε : ℚ) (y a b : ℝ), 0 < ε ∧ 2*(ε : ℝ) < min π I.modulus ∧ |y-c| < ε ∧
        ((t = 0 ∧ a = 0 ∧ y = I.force) ∨ (0 < a ∧ a < t ∧ ∃ x : ℚ, y = x)) ∧
        ((I.edgeSteps p c ε).word p.q (-y) (AnnularCut.pathAngle p true)).ready ∧ t < b ∧ b < 1 ∧
        (A.part a b).subarc (I.edgeLine p true c ε y h) :=
  fore_edge (lateFore_of_parts h1 h2 g3) p I hp hI hs ht x hx L hL

end IGBlueprint.Lib.N79_1FedSnf
