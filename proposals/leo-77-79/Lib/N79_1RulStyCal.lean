import IGBlueprint.Lib.N79_1RulOrdCal
import IGBlueprint.Lib.N79_1RulOrdGrf

/-!
# Step 1b of 79.1, `StayStep`: the calibration of the stopped lines, `CalLineStep`

`StayStep` speaks of lines which stop in the open strip. `CalStep` speaks of lines which land, and nothing says that a stopped line belongs to one which lands.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped NNReal ENNReal Real

namespace IGBlueprint.Lib.N79_1RulSty

open IGBlueprint IGBlueprint.Lib.N28_2Fin IGBlueprint.Lib.N28_4Fin IGBlueprint.Lib.N79_1RulOrd

/-- A stopped line with the geometry of a graph of a strip of some width: it stops at its first visit of the level where it ends. So its horizontal
continuation (`full`) is a line without double points. -/
def Strand (p : PairParameters) (I : AnnularCut) (h : Fld I.window) (s : Bool) (A : Curve) : Prop :=
  I.lineBefore p h s A ∧ ∃ m : ℝ, 0 < m ∧ Graph m A (value (I.start s))

/-- **Open. Calibration of the stopped lines**: the text of `CalStep` with `Strand` in the place of `graphAt`. On every local ray of `follows` a line which
stops in the open strip has exactly the turn of the ray of the field. Such a line need not be a piece of a graph line. -/
def CalLineStep : Prop := InGood fun p I => ∀ (s : Bool) (c z : ℂ) (δ η ε : ℝ), z ∈ ball c δ → δ < η → η < ε → 2 * ε < π →
  ball c ε ⊆ I.openStrip → ∀ F : WPField (sd p.q).r → PlaneRay, PlaneVersion (sd p.q) F →
  ∀ (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P] (h : Ω → Fld I.window) (G : Ω → PlaneField),
    Beside p I (win (ball c η)) P h G →
    ∀ᵐ ω ∂P, ∀ A : Curve, Strand p I (h ω) s A → ∀ a b : ℝ, 0 < a → a < b → b < 1 →
      (A.part a b).subarc (I.localRay p s (win (ball c δ)) (win (ball c η)) (win (ball c ε)) z (h ω)) →
      ∀ i : ℤ, Turned F (AnnularCut.pathAngle p s) z (G ω) i → ∀ f : ℝ → ℝ, ContinuousOn f (Ioo a b) → StrictMonoOn f (Ioo a b) →
        (∀ u ∈ Ioo a b, N79_1Cross.ext A u = ln F (AnnularCut.pathAngle p s) z (G ω) (f u) ∧
          f u ≤ (ray F (AnnularCut.pathAngle p s) z (G ω)).exitTime (around (win (ball c δ)) z)) →
        ∀ u v : ℝ, a < u → u < v → v < b →
          (full p s 0 A).arg u v = (lay F (AnnularCut.pathAngle p s) z (G ω) i).arg (f u) (f v)

end IGBlueprint.Lib.N79_1RulSty
