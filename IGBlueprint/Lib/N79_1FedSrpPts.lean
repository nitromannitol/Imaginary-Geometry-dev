import IGBlueprint.Lib.N79_1FedRepPts
import IGBlueprint.Lib.N79_1RulCalRay

/-!
# `follows_edge` of node 79.1, the stay at a repeated contact: the four parts

At the contact `Y = A(t)` the path `A` has run along the line `E` of the edge. After `Y` two curves are given, the rest of `A` and the rest of `E`. The
proof compares the sides of the two curves, there is no common chart.

* `RawSide`: the path is not between `E` and the edge. This uses the law of the lines of the edge only.
* `PathSide`: the line `E` is not between `A` and the edge. This uses the law of the path given its past.
* `TurnAfter`: the heights along the path have no whole turn after the contact. It is a hypothesis in `RawSide`.
* `TurnSide`: the line `E` is not between an earlier turn of `A` and the edge. It is a hypothesis in `PathSide`.

`Low T Y r w`: the point `w` of the disc of radius `r` about `Y` is joined in this disc, off `T`, to the half-plane behind the edge.
All parts are about a contact before which all contacts are good (`EdgeAt`).
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N79_1Fed

open IGBlueprint IGBlueprint.QLines
open IGBlueprint.Lib.N79_1RulCal (Hold)

/-- The point `w` is joined to the half-plane behind the edge, in the disc of radius `r` about `Y` and off `T`. -/
def Low (T : Set ℂ) (Y : ℂ) (r : ℝ) (w : ℂ) : Prop := ∃ v : ℂ, v.re < 0 ∧ JoinedIn {z | z ∈ ball Y r ∧ z ∉ T} w v

/-- The path `A`, lowered by `k` turns. If `A` has been `k` turns above the point `Y`, then this copy goes through `Y`. -/
def copyOf (A : Curve) (k : ℤ) : Set ℂ := {w | pt (w + (k * (2 * π) : ℝ) * Complex.I) ∈ A.trace}

/-- The path `A` has run along the line of the edge with the data `c ε y` up to the repeated contact at the time `t`, and all contacts before are good. The
line is there at its time `τ`. -/
structure AtRepeat (p : PairParameters) (I : AnnularCut) (x : ℝ) (h : Fld I.window) (A : Curve) (c ε y : ℚ) (a t τ : ℝ) : Prop where
  ok : OkT p I (mid I x) c ε y
  pos : 0 < a
  lt : a < t
  lt1 : t < 1
  base : A.run t ∈ I.base
  rep : ¬ Fresh A t
  past : ∀ t' ∈ Ico (0:ℝ) t, A.run t' ∈ I.base → EdgeAt p I h A t' (mid I x)
  near : A.run t ∈ disc c ε
  sub : (A.part a t).subarc (I.edgeLine p false c ε y h)
  time : τ ∈ Ioc (0:ℝ) 1
  at_time : (I.edgeLine p false c ε y h).run τ = A.run t

/-- **Part 1: the heights along the path have no whole turn shortly after the contact.** -/
def TurnAfter : Prop := InRefs fun p I x h A => ∀ (c ε y : ℚ) (a t τ : ℝ), AtRepeat p I x h A c ε y a t τ →
  ∃ δ > 0, ∀ u ∈ Ioo t (t + δ), u < 1 → A.run u ∈ I.strip → Hold p I false A h u 0

/-- **Part 2: the line of the edge does not end at the contact, and after the contact the path is not between this line and the edge.** -/
def RawSide : Prop := InRefs fun p I x h A => ∀ (c ε y : ℚ) (a t τ : ℝ), AtRepeat p I x h A c ε y a t τ →
  (∃ δ > 0, ∀ u ∈ Ioo t (t + δ), u < 1 → A.run u ∈ I.strip → Hold p I false A h u 0) →
    τ < 1 ∧ ∃ r > 0, ∃ δ > 0, ∀ u ∈ Ioo t (t + δ), u < 1 →
      ¬ Low (I.edgeLine p false c ε y h).finiteTrace (value (A.run t)) r (value (A.run u))

/-- **Part 3: after the contact the line of the edge is not between an earlier turn of the path and the edge.** -/
def TurnSide : Prop := InRefs fun p I x h A => ∀ (c ε y : ℚ) (a t τ : ℝ), AtRepeat p I x h A c ε y a t τ →
  ∀ t' ∈ Ico (0:ℝ) t, ∀ k : ℤ, A.run t' = pt (value (A.run t) + (k * (2 * π) : ℝ) * Complex.I) →
    ∃ r > 0, ∃ δ > 0, ∀ σ ∈ Ioo τ (τ + δ), σ < 1 → ¬ Low (copyOf A k) (value (A.run t)) r (value ((I.edgeLine p false c ε y h).run σ))

/-- **Part 4: after the contact the line of the edge is not between the path and the edge**, if it is not behind an earlier turn of the path. -/
def PathSide : Prop := InRefs fun p I x h A => ∀ (c ε y : ℚ) (a t τ : ℝ), AtRepeat p I x h A c ε y a t τ →
  (∀ t' ∈ Ico (0:ℝ) t, ∀ k : ℤ, A.run t' = pt (value (A.run t) + (k * (2 * π) : ℝ) * Complex.I) →
    ∃ r > 0, ∃ δ > 0, ∀ σ ∈ Ioo τ (τ + δ), σ < 1 → ¬ Low (copyOf A k) (value (A.run t)) r (value ((I.edgeLine p false c ε y h).run σ))) →
    ∃ r > 0, ∃ δ > 0, ∀ σ ∈ Ioo τ (τ + δ), σ < 1 → ¬ Low A.finiteTrace (value (A.run t)) r (value ((I.edgeLine p false c ε y h).run σ))

/-- `StayRepeatStep` at a contact before which all contacts are good. This is enough for `follows_edge`. -/
def StayRepeatHold : Prop := InRefs fun p I x h A => ∀ c ε y : ℚ, OkT p I (mid I x) c ε y →
  ∀ a t : ℝ, 0 < a → a < t → t < 1 → A.run t ∈ I.base → ¬ Fresh A t →
    (∀ t' ∈ Ico (0:ℝ) t, A.run t' ∈ I.base → EdgeAt p I h A t' (mid I x)) → A.run t ∈ disc c ε →
      (A.part a t).subarc (I.edgeLine p false c ε y h) → ∃ b, t < b ∧ b < 1 ∧ (A.part a b).subarc (I.edgeLine p false c ε y h)

theorem Low.mono {T : Set ℂ} {Y w : ℂ} {r r' : ℝ} (h : Low T Y r w) (hr : r ≤ r') : Low T Y r' w := by
  obtain ⟨v, hv, hj⟩ := h
  exact ⟨v, hv, hj.mono fun z hz => ⟨ball_subset_ball hr hz.1, hz.2⟩⟩

end IGBlueprint.Lib.N79_1Fed
