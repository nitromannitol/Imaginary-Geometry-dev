import IGBlueprint.Lib.N79_1FedRepPts
import IGBlueprint.Lib.N79_1FedRepFld
import IGBlueprint.Lib.N79_1RulCalRay

/-!
# `follows_edge` of node 79.1: the parts of `JoinStep`

* `TurnStep`: up to the time `t` the path has its absolute heights, with the whole number `0` of turns, if the edge clause holds at all contacts
  before `t`.
* `MissStep`: the path does not visit the jumps of the inner edge, and it is not on the inner edge during an interval of times.
* `WeightStep`: at a contact the data of the edge are strictly between `-λ` and `λ`.
* `HitStep`: an arc in the open strip which ends at a contact is joined, before the contact, by the line from a near rational height.

`HitStep` is the random part: a line of the edge started close to the end of a given ray hits this ray almost surely.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N79_1Fed

open IGBlueprint IGBlueprint.QLines
open IGBlueprint.Lib.N79_1PosSta (jumps)
open IGBlueprint.Lib.N79_1RulCal (Hold)

/-- The height of the path at the time `t`. -/
def hgtA (A : Curve) (t : ℝ) : ℝ := (value (A.run t)).im

/-- **Part: the absolute turn.** -/
def TurnStep : Prop := InRefs fun p I x h A => ∀ t ∈ Ioo (0:ℝ) 1,
  (∀ t' ∈ Ico (0:ℝ) t, A.run t' ∈ I.base → EdgeAt p I h A t' (mid I x)) →
    ∀ u ∈ Ioo (0:ℝ) t, A.run u ∈ I.strip → Hold p I false A h u 0

/-- **Part: no jump is visited, and no interval of times is spent on the edge.** -/
def MissStep : Prop := InRefs fun _ I _ _ A => (∀ t ∈ Ioo (0:ℝ) 1, A.run t ∈ I.base → hgtA A t ∉ jumps I) ∧
  ∀ u v : ℝ, 0 ≤ u → u < v → v ≤ 1 → ∃ s ∈ Ioo u v, A.run s ∈ I.strip

/-- **Part: the data at a contact.** -/
def WeightStep : Prop := InRefs fun p I _ _ A => ∀ t ∈ Ioo (0:ℝ) 1, A.run t ∈ I.base → hgtA A t ∉ jumps I →
  |I.leftHeight p (hgtA A t) + π * chi p.q / 2| < lam p.q

/-- **Part: the line from a near height joins the path before a contact.** -/
def HitStep : Prop := InRefs fun p I x h A => ∀ c ε : ℚ, 0 < ε → 2 * (ε : ℝ) < min π I.modulus → (ε : ℝ) < mid I x →
  ∀ a t : ℝ, 0 < a → a < t → t < 1 → A.run t ∈ I.base → (∀ u ∈ Ico a t, A.run u ∈ I.strip) → (∀ u ∈ Icc a t, A.run u ∈ disc c ε) →
    (∀ u ∈ Ico a t, Hold p I false A h u 0) → hgtA A t ∉ jumps I → |I.leftHeight p (hgtA A t) + π * chi p.q / 2| < lam p.q →
      ∃ (y : ℚ) (a' b' : ℝ), OkT p I (mid I x) c ε y ∧ a < a' ∧ a' < b' ∧ b' < t ∧ (A.part a' b').subarc (I.edgeLine p false c ε y h)

end IGBlueprint.Lib.N79_1Fed
