import IGBlueprint.Lib.N79_1FedZer
import IGBlueprint.Lib.N79_1FedCha
import IGBlueprint.Lib.N79_1FedBeg
import IGBlueprint.Lib.N79_1FedConTop
import IGBlueprint.Lib.N79_1FedRepEnd

/-!
# `follows_edge` of node 79.1: the assembly

`zeroStep`, `freshStep`: the start and the fresh contacts, without hypotheses. `follows_edge_small_of`, `follows_edge_of`: `follows_edge`, first with
half discs as small as one likes, from the open parts of the repeated contacts.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N79_1Fed

open IGBlueprint IGBlueprint.QLines

/-- **The start.** -/
theorem zeroStep : ZeroStep := zero_of beginStep chartStep

/-- **Fresh contacts.** -/
theorem freshStep : FreshStep := fresh_of N79_1FedCon.contactStep chartStep

/-- **Repeated contacts**, from the open parts. -/
theorem repeat_of_parts (h1 : TurnStep) (h2 : MissStep) (h3 : WeightStep) (h4 : HitStep) (h5 : StayInStep) (h6 : StayFreshStep)
    (h7 : StayRepeatStep) : RepeatStep := repeat_of zeroStep freshStep h1 h2 h3 h4 h5 h6 h7

/-- **The edge clause with small half discs**, from the part of the repeated contacts. -/
theorem follows_edge_small_of (hR : RepeatStep) (p : PairParameters) (I : AnnularCut) (hp : p.good) (hI : I.marked)
    (hs : I.separated) (ht : TipRead I) (x : ℝ) (hx : x ∈ Ioo 0 I.modulus)
    (L : CircleWord → Measure DiskPair) (hL : IGBlueprint.Lib.N21_1Parts.DiskKernelsBody p.q 0 (refC p) L) (r : ℝ) (hr : 0 < r) :
    ∀ᵐ y ∂L (refWord p I), ∀ A : Curve, RefLine I x y.1 A → ∀ h : Fld I.window,
      restrictField (collar I (mid I x)) h = toCollar p I (mid I x) y.2 → ∀ t ∈ Ico (0 : ℝ) 1, A.run t ∈ I.base →
      ∃ (c ε : ℚ) (y a b : ℝ), 0 < ε ∧ 2*(ε : ℝ) < min π I.modulus ∧ (ε : ℝ) < r ∧ |y-c| < ε ∧
        ((t = 0 ∧ a = 0 ∧ y = I.driver) ∨ (0 < a ∧ a < t ∧ ∃ x : ℚ, y = x)) ∧
        ((I.edgeSteps p c ε).word p.q (-y) (AnnularCut.pathAngle p false)).ready ∧ t < b ∧ b < 1 ∧
        (A.part a b).subarc (I.edgeLine p false c ε y h) :=
  edge_small_of zeroStep freshStep hR p I hp hI hs ht x hx L hL r hr

/-- **`follows_edge`, word by word**, from the part of the repeated contacts. -/
theorem follows_edge_of (hR : RepeatStep) (p : PairParameters) (I : AnnularCut) (hp : p.good) (hI : I.marked)
    (hs : I.separated) (ht : TipRead I) (x : ℝ) (hx : x ∈ Ioo 0 I.modulus)
    (L : CircleWord → Measure DiskPair) (hL : IGBlueprint.Lib.N21_1Parts.DiskKernelsBody p.q 0 (refC p) L) :
    ∀ᵐ y ∂L (refWord p I), ∀ A : Curve, RefLine I x y.1 A → ∀ h : Fld I.window,
      restrictField (collar I (mid I x)) h = toCollar p I (mid I x) y.2 → ∀ t ∈ Ico (0 : ℝ) 1, A.run t ∈ I.base →
      ∃ (c ε : ℚ) (y a b : ℝ), 0 < ε ∧ 2*(ε : ℝ) < min π I.modulus ∧ |y-c| < ε ∧
        ((t = 0 ∧ a = 0 ∧ y = I.driver) ∨ (0 < a ∧ a < t ∧ ∃ x : ℚ, y = x)) ∧
        ((I.edgeSteps p c ε).word p.q (-y) (AnnularCut.pathAngle p false)).ready ∧ t < b ∧ b < 1 ∧
        (A.part a b).subarc (I.edgeLine p false c ε y h) :=
  edge_of zeroStep freshStep hR p I hp hI hs ht x hx L hL

end IGBlueprint.Lib.N79_1Fed
