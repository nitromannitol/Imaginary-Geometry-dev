import IGBlueprint.Arrivals
import IGBlueprint.Boundary
import IGBlueprint.Capacity
import IGBlueprint.GateLines

/-! IG IV, P4, statement (2): the interaction rule at first contacts in the half plane, for an interior ray against
a boundary flow line, and for two boundary flow lines from different starts. Statement only; proof to follow. -/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped Real unitInterval NNReal ENNReal

namespace IGBlueprint.Lib.P4K4

/-- The rule at every first contact in `H`, in both orders of arrival; and two lines which have arrived together at
a fresh common point of `H` leave it together.  Every clause is local at a point of `H`: nothing is said about what
happens at a common point on the real line. -/
def RuleInH (k : ℝ) (a b : Passage) : Prop :=
  (∀ T s t, a.firstAt b T s t → a.pos s ∈ H → a.rule b k s t) ∧
  (∀ T s t, b.firstAt a T s t → b.pos s ∈ H → b.rule a k s t) ∧
  ∀ s t, a.freshAt b s t → a.pos s ∈ H → a.matchedIn b k s t → a.matchedOut b k s t

/-- P4, statement (2), interior ray against boundary line: the ray from `z` at angle `θ` and the line from `x` at
angle `φ`, of one field. -/
theorem rule_ray_line {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (k x θ φ : ℝ) (z : ℂ) (hk : flowing k) (b : Steps) (hb : b.valid) (hr : (b.word k x φ).ready)
    (h : Ω → HField) (hh : InteractingSLE.IsGFFWithBoundaryData P h b.value b.changes)
    (hlaw : HasLawOn P h b.law)
    (γ : Ω → Ray) (hγ : RaySample (Background.proper hWin b.mean) (.flow k 0 0) P z θ h γ)
    (X : Ω → Curve) (hX : BoundaryLine k b x φ P h X) :
    ∀ᵐ ω ∂P, RuleInH k (Passage.ray hWin z (γ ω) k θ) (boundaryPassage k φ (X ω)) := by
  sorry

/-- P4, statement (2), boundary line against boundary line: the lines of one field from `x ≠ y` at any angles. -/
theorem rule_line_line {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (k x y θ φ : ℝ) (hk : flowing k) (hxy : x ≠ y) (b : Steps) (hb : b.valid)
    (hrx : (b.word k x θ).ready) (hry : (b.word k y φ).ready)
    (h : Ω → HField) (hh : InteractingSLE.IsGFFWithBoundaryData P h b.value b.changes)
    (hlaw : HasLawOn P h b.law)
    (X : Ω → Curve) (hX : BoundaryLine k b x θ P h X)
    (Y : Ω → Curve) (hY : BoundaryLine k b y φ P h Y) :
    ∀ᵐ ω ∂P, RuleInH k (boundaryPassage k θ (X ω)) (boundaryPassage k φ (Y ω)) := by
  sorry

end IGBlueprint.Lib.P4K4
