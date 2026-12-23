import IGBlueprint.S72ThresholdData
import IGBlueprint.Lib.N72_2FinDefs

/-!
# Node 72.11: the corrected statement and the steps

`Stm72_11` is the text of `Lib/N72_0RepE.lean` (which needs the definitions of the shared main), over the definitions of `N72_2FinDefs`.

The proof does not use 72.2. The radial prefix is a prefix of a chord of a legal word in the chart of a pole next to the pole of the
comparison (`NearStep`, from the proof of `FollowStep` of 72.2); behind the near end of the interval the sum of this word is `c` up to `∞`.
* `TailStep`: the chord fills such a ray for `c ≤ K/2-4`, contains no interval of it for `c > K/2-4`, and misses it for `c ≥ K/2-2`.
* `LateStep`: later points of the chord are in the closure of the part of the half-plane which is still joined to `∞`.
* `ChartStep`: a chart of the disk from the opening to a pole, on the line (deterministic).
* `NearStep`: the radial prefix, seen from a pole as near as we like to a given free point.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N72_11Fin

export IGBlueprint.ConeComparison (OuterPass)

export IGBlueprint (jointGraph)
export IGBlueprint.Lib.N47_2Fin (Whole)
export IGBlueprint.ConeProfile (markedWord markedLaw circleMark sideSum)
export IGBlueprint.ConeComparison (valid Framed)
export IGBlueprint.Lib.N72_2Fin (Frame)

section Rep

/-- **72.11, corrected.** -/
def Stm72_11 : Prop :=
  ∀ p : ConeProfile, p.good → -2 < p.c →
    ∀ᵐ x ∂markedLaw p, ∀ (t : ℝ≥0) (B : ConeComparison p x t) (s : Side) (a b : ℝ),
      valid B → Framed B → OuterPass B s a b →
      let S := B.chart '' (realPt '' Ioo a b)
      let A := x.1.path.trace
      let swallowed := ∀ y ∈ S, y ∉ closure (pt '' x.1.dom t)
      (swallowed → p.c ≤ crit p.K → S ⊆ A) ∧
      (swallowed → crit p.K < p.c → ∀ u v, a ≤ u → u < v → v ≤ b →
        ¬ B.chart '' (realPt '' Ioo u v) ⊆ A) ∧
      (avoid p.K ≤ p.c → Disjoint S (x.1.arc t).trace ∧ (swallowed → Disjoint S A))

end Rep

/-- A curve on a ray behind the last mark of the word `w`, where the sum is `c`. -/
def Tail (K : ℝ) (w : Word) (X : Curve) : Prop :=
  ∀ (s : Side) (q c : ℝ), 0 ≤ q → (∀ r, q < r → w.cum s r = c) →
    (c ≤ crit K → ∀ y ∈ s.ray, q < |y| → realPt y ∈ X.trace) ∧
    (crit K < c → ∀ u v, u < v → (∀ y ∈ Ioo u v, y ∈ s.ray ∧ q < |y|) → ∃ y ∈ Ioo u v, realPt y ∉ X.trace) ∧
    (avoid K ≤ c → ∀ y ∈ s.ray, q < |y| → realPt y ∉ X.trace)

/-- **The chord on a ray behind the last mark.** -/
def TailStep : Prop := ∀ (K : ℝ) (w : Word), 4 < K → w.legal → ∀ᵐ g ∂w.field K, Tail K w (jointGraph ((K,w),g))

/-- Later points are limits of a connected part of the half-plane off the past which reaches to `∞`. -/
def Late (X : Curve) : Prop :=
  X.trace ⊆ closure half ∧ ∀ τ ∈ Ico (0 : ℝ) 1, ∀ σ ∈ Icc τ 1, ∃ C : Set Sph, IsPreconnected C ∧ C ⊆ half \ X.run '' Icc 0 τ ∧
    X.run σ ∈ closure C ∧ pole ∈ closure C

/-- **Later points of a chord.** -/
def LateStep : Prop := ∀ (K : ℝ) (w : Word), 4 < K → w.legal → ∀ᵐ g ∂w.field K, Late (jointGraph ((K,w),g))

/-- The chart `f` of the disk with the pole `e` on the line: `θ` is the angle, increasing on each half-line. -/
structure Turn (f : SphereMap) (e : ℝ) (θ : ℝ → ℝ) : Prop where
  mem : ∀ y ≠ 0, θ y ∈ Ioo (0 : ℝ) fullTurn ∧ f (realPt y) = cpt (θ y)
  right : ∀ y > 0, θ y < e
  left : ∀ y < 0, e < θ y
  monoR : StrictMonoOn θ (Ioi 0)
  monoL : StrictMonoOn θ (Iio 0)
  surjR : ∀ a ∈ Ioo 0 e, ∃ y > 0, θ y = a
  surjL : ∀ a ∈ Ioo e fullTurn, ∃ y < 0, θ y = a

/-- **The chart on the line** (deterministic). -/
def ChartStep : Prop := ∀ (f : SphereMap) (e : ℝ), e ∈ Ioo (0 : ℝ) fullTurn → ChordChart f disc (pt 1) (cpt e) → ∃ θ, Turn f e θ

/-- **The radial prefix, seen from a pole near a free point `e`.** -/
def NearStep : Prop := ∀ p : ConeProfile, p.good → -2 < p.c → ∃ E : Set Frame, E.Countable ∧ (∀ d ∈ E, d.Good p) ∧
  ∀ᵐ x ∂markedLaw p, Whole x.1 ∧ ∀ (t : ℝ≥0) (e u v : ℝ), cis e ∈ closure (x.1.dom t) \ x.1.trace t → 0 ≤ u → u < v → v ≤ fullTurn →
    e ∈ Icc u v → ∃ d ∈ E, d.e ∈ Ioo u v ∧ cis d.e ∈ closure (x.1.dom t) \ x.1.trace t ∧
      ∃ τ ∈ Icc (0 : ℝ) 1, x.1.arc t = ((d.path p.K x.2).part 0 τ).map d.chart

end IGBlueprint.Lib.N72_11Fin
