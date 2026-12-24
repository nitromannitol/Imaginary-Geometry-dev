import IGBlueprint.Arrivals
import IGBlueprint.Boundary
import IGBlueprint.Capacity
import IGBlueprint.GateLines

/-! IG IV, P4, statement (2): the interaction rule at every common point of `H` which is new for both lines and at
which they do not arrive together.  The other line need not have been missed before: it is only new there.

Statements only; proofs to follow. -/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped Real unitInterval NNReal ENNReal

namespace IGBlueprint.Lib.P4K4

/-- The rule at every fresh common point of `H` at which the two lines have not arrived together. -/
def RuleFresh (k : ℝ) (a b : Passage) : Prop :=
  ∀ s t, a.freshAt b s t → a.pos s ∈ H → ¬ a.sameIn b s t → a.rule b k s t

/-- The interior ray from `z` at angle `θ` and the boundary line from `x` at angle `φ`, of one field. -/
theorem fresh_rule_ray_line {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (k x θ φ : ℝ) (z : ℂ) (hk : flowing k) (b : Steps) (hb : b.valid) (hr : (b.word k x φ).ready)
    (h : Ω → HField) (hh : InteractingSLE.IsGFFWithBoundaryData P h b.value b.changes)
    (hlaw : HasLawOn P h b.law)
    (γ : Ω → Ray) (hγ : RaySample (Background.proper hWin b.mean) (.flow k 0 0) P z θ h γ)
    (X : Ω → Curve) (hX : BoundaryLine k b x φ P h X) :
    ∀ᵐ ω ∂P, RuleFresh k (Passage.ray hWin z (γ ω) k θ) (boundaryPassage k φ (X ω)) ∧
      RuleFresh k (boundaryPassage k φ (X ω)) (Passage.ray hWin z (γ ω) k θ) := by
  sorry

/-- The boundary lines of one field from `x` and `y`, which may be equal, at any angles. -/
theorem fresh_rule_line_line {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (k x y θ φ : ℝ) (hk : flowing k) (b : Steps) (hb : b.valid)
    (hrx : (b.word k x θ).ready) (hry : (b.word k y φ).ready)
    (h : Ω → HField) (hh : InteractingSLE.IsGFFWithBoundaryData P h b.value b.changes)
    (hlaw : HasLawOn P h b.law)
    (X : Ω → Curve) (hX : BoundaryLine k b x θ P h X)
    (Y : Ω → Curve) (hY : BoundaryLine k b y φ P h Y) :
    ∀ᵐ ω ∂P, RuleFresh k (boundaryPassage k θ (X ω)) (boundaryPassage k φ (Y ω)) ∧
      RuleFresh k (boundaryPassage k φ (Y ω)) (boundaryPassage k θ (X ω)) := by
  sorry

end IGBlueprint.Lib.P4K4
