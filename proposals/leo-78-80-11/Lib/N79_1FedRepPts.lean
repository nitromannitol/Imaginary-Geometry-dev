import IGBlueprint.Lib.N79_1FedRdr

/-!
# `follows_edge` of node 79.1: the parts of `RepeatStep`

At a repeated contact the path `A` touches the inner edge over an earlier contact, one or more whole turns before. The line of the edge from a near
rational height starts below the earlier turn. The proof has two halves.

* `JoinStep`: shortly before a repeated contact the path runs along such a line for a while.
* Then it does not leave this line again, as long as it is in the half disc. One text, `Stays`, for three kinds of times: `StayInStep` (in the open
  strip), `StayFreshStep` (at a fresh contact), `StayRepeatStep` (at a repeated contact).

All half discs are inside the collar (`ε < mid I x`): beyond it the field `h` is arbitrary.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N79_1Fed

open IGBlueprint IGBlueprint.QLines

/-- The disc of radius `ε` about the height `c` of the inner edge. -/
def disc (c ε : ℝ) : Set Sph := pt '' ball ((c : ℂ) * Complex.I) ε

/-- The setting of `InRef`, for a property of the cut, the level, the field and the path. -/
def InRefs (T : (p : PairParameters) → (I : AnnularCut) → ℝ → Fld I.window → Curve → Prop) : Prop :=
  ∀ (p : PairParameters) (I : AnnularCut), p.good → I.marked → I.separated → TipRead I → ∀ x ∈ Ioo 0 I.modulus,
    ∀ L : CircleWord → Measure DiskPair, IGBlueprint.Lib.N21_1Parts.DiskKernelsBody p.q 0 (refC p) L →
      ∀ᵐ y ∂L (refWord p I), ∀ A : Curve, RefLine I x y.1 A → ∀ h : Fld I.window,
        restrictField (collar I (mid I x)) h = toCollar p I (mid I x) y.2 → T p I x h A

/-- **Part: the path joins a line of the edge before a repeated contact.** From this moment to the contact it stays in the half disc of the line. -/
def JoinStep : Prop := ∀ r : ℝ, 0 < r → InRefs fun p I x h A => ∀ t ∈ Ioo (0:ℝ) 1, A.run t ∈ I.base → ¬ Fresh A t →
  ∃ (c ε y : ℚ) (a b : ℝ), OkT p I (min r (mid I x)) c ε y ∧ 0 < a ∧ a < b ∧ b < t ∧ (∀ u ∈ Icc a t, A.run u ∈ disc c ε) ∧
    (A.part a b).subarc (I.edgeLine p false c ε y h)

/-- If the path has run along a line of the edge up to a time of the kind `K`, at a point of the open disc, then it does so a bit longer. -/
def Stays (K : (I : AnnularCut) → Curve → ℝ → Prop) : Prop := InRefs fun p I x h A => ∀ c ε y : ℚ, OkT p I (mid I x) c ε y →
  ∀ a t : ℝ, 0 < a → a < t → t < 1 → K I A t → A.run t ∈ disc c ε → (A.part a t).subarc (I.edgeLine p false c ε y h) →
    ∃ b, t < b ∧ b < 1 ∧ (A.part a b).subarc (I.edgeLine p false c ε y h)

/-- **Part: in the open strip.** -/
def StayInStep : Prop := Stays fun I A t => A.run t ∈ I.strip

/-- **Part: at a fresh contact.** -/
def StayFreshStep : Prop := Stays fun I A t => A.run t ∈ I.base ∧ Fresh A t

/-- **Part: at a repeated contact.** -/
def StayRepeatStep : Prop := Stays fun I A t => A.run t ∈ I.base ∧ ¬ Fresh A t

end IGBlueprint.Lib.N79_1Fed
