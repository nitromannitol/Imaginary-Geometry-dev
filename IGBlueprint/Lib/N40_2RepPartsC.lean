import IGBlueprint.Lib.N40_2RepStep
import IGBlueprint.Lib.N40_2CorRay
import IGBlueprint.S29LiftsData

/-!
# Node 40.2, repaired form: open parts for the clause `proper`

Only statements. Nothing here is proved, and no file of the proof rests on this one.
-/

set_option autoImplicit false
noncomputable section
open Set Filter Topology MeasureTheory
open scoped NNReal Real

namespace IGBlueprint.Lib.N40_2Rep
open IGBlueprint IGBlueprint.Lib

/-- The logarithm of a nice transient ray which avoids its source is a line. Deterministic. -/
def LinePart : Prop := ∀ (p : Seed) (θ : ℝ) (e : PlaneRay), e.generated → N40_2Cor.RayNice e →
  Tendsto e.η atTop (Bornology.cobounded ℂ) → (∀ t, e.η t ≠ 0) →
  (sheets p θ e.sequence 0).line ∧ ∀ t, Complex.exp ((sheets p θ e.sequence 0).pos t) = e.η t

/-- If the ray has not returned to its source, then one point of the circle at most is mapped to the source.
Deterministic. -/
def AccessPart : Prop := ∀ (e : PlaneRay) (s : ℝ) (c₁ c₂ : ℂ), e.generated → (∀ t ≤ s, e.η t ≠ 0) →
  ‖c₁‖ = 1 → ‖c₂‖ = 1 → e.inv s (pt c₁) = pt 0 → e.inv s (pt c₂) = pt 0 → c₁ = c₂

/-- A given point of the circle, other than the start of the path, is not hit. -/
def PolarPart : Prop := ∀ (K : ℝ) (p : Seed) (S : List (ℝ × ℤ)) (j : ℕ) (θ : ℝ) (a : CircleWord) (x : ℝ),
  p.sector K → Stage p S j θ → shape a = S → a.ordered → cis x ≠ cis a.w →
  ∀ᵐ d ∂rlaw p a, ∀ t, d.tip t ≠ cis x

end IGBlueprint.Lib.N40_2Rep
