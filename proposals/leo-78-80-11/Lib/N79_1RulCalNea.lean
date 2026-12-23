import IGBlueprint.Lib.N79_1RulStyCal

/-!
# Step 1b of 79.1: the calibration, local form

The turn of a ray is read with a principal value (`expTurn`), so it is the true turn only between near times. `CalStep` and `CalLineStep` compare the turns
between all pairs of times and fail when the line winds by more than a half turn around the seed. `CalNear` asks for near times only, for the lines which
stop at their first visit of a level; the lines which land are covered by stopping them after the time in question.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped NNReal ENNReal Real

namespace IGBlueprint.Lib.N79_1RulCal

open IGBlueprint IGBlueprint.Lib.N28_2Fin IGBlueprint.Lib.N28_4Fin IGBlueprint.Lib.N79_1RulOrd IGBlueprint.Lib.N79_1RulSty

/-- **Calibration, local form.** On every local ray of `follows` a line which stops in the open strip has near each time the turn of the ray of the field. -/
def CalNear : Prop := InGood fun p I => ∀ (s : Bool) (c z : ℂ) (δ η ε : ℝ), z ∈ ball c δ → δ < η → η < ε → 2 * ε < π →
  ball c ε ⊆ I.openStrip → ∀ F : WPField (sd p.q).r → PlaneRay, PlaneVersion (sd p.q) F →
  ∀ (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P] (h : Ω → Fld I.window) (G : Ω → PlaneField),
    Beside p I (win (ball c η)) P h G →
    ∀ᵐ ω ∂P, ∀ A : Curve, Strand p I (h ω) s A → ∀ a b : ℝ, 0 < a → a < b → b < 1 →
      (A.part a b).subarc (I.localRay p s (win (ball c δ)) (win (ball c η)) (win (ball c ε)) z (h ω)) →
      ∀ i : ℤ, Turned F (AnnularCut.pathAngle p s) z (G ω) i → ∀ f : ℝ → ℝ, ContinuousOn f (Ioo a b) → StrictMonoOn f (Ioo a b) →
        (∀ u ∈ Ioo a b, N79_1Cross.ext A u = ln F (AnnularCut.pathAngle p s) z (G ω) (f u) ∧
          f u ≤ (ray F (AnnularCut.pathAngle p s) z (G ω)).exitTime (around (win (ball c δ)) z)) →
        ∀ t ∈ Ioo a b, ∀ᶠ e : ℝ × ℝ in 𝓝 (t, t), e.1 < e.2 →
          (full p s 0 A).arg e.1 e.2 = (lay F (AnnularCut.pathAngle p s) z (G ω) i).arg (f e.1) (f e.2)

end IGBlueprint.Lib.N79_1RulCal
