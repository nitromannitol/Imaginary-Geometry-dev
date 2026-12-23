import IGBlueprint.Lib.N79_1RulOrdPts
import IGBlueprint.Lib.N28_4FinFresh

/-!
# Node 79.1: the calibration of the lines, `CalStep`

`G` is a plane field which agrees with the angular field of the strip near a small disc. `lay` is the ray of `G` from a point, with the lift
`i`; `Turned`: this lift is the one which fits `G` itself, not only `G` modulo the period.

`CalStep`: where a graph line `A` of number `s` is a piece of the ray from `z` in the disc, the turn of `A`, counted along the whole line from
its horizontal tail (`full p s 0 A`), is exactly the turn of the ray of `G`. The two offsets are both `-pathAngle p s * chi p.q`, so the two
readings `offset + chi * arg` agree, with no whole turn between them.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped NNReal ENNReal Real

namespace IGBlueprint.Lib.N79_1RulOrd

open IGBlueprint IGBlueprint.Lib.N28_2Fin IGBlueprint.Lib.N28_4Fin

variable {q : ℝ}

/-- The ray of angle `θ` from `z` in the plane field `G`, with lift `i`. -/
def lay (F : WPField (sd q).r → PlaneRay) (θ : ℝ) (z : ℂ) (G : PlaneField) (i : ℤ) : Passage :=
  Passage.fromRay ⊤ z ((ray F θ z G).addIndex i).sequence (sd q) θ 0

/-- The lift `i` fits the field `G`. -/
def Turned (F : WPField (sd q).r → PlaneRay) (θ : ℝ) (z : ℂ) (G : PlaneField) (i : ℤ) : Prop :=
  ((ray F θ z G).addIndex i).aligned (sd q) (moveField ⊤ z (θ * (sd q).σ) G)

/-- `G` is a plane field, up to null sets and the period, which is the angular field of `h` on the window `O`. -/
structure Beside (p : PairParameters) (I : AnnularCut) (O : Window) {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω)
    (h : Ω → Fld I.window) (G : Ω → PlaneField) : Prop where
  law : HasLawOn P h (I.gaussian p)
  meas : AEMeasurable G P
  ac : P.map (fun ω => reduceField (sd p.q).r (G ω)) ≪ wpField (sd p.q).r
  eq : ∀ᵐ ω ∂P, restrictField O (G ω) = I.angularField p (h ω) O

/-- **Calibration.** On every local ray of `follows` a graph line has exactly the turn of the ray of the field. -/
def CalStep : Prop := InGood fun p I => ∀ (s : Bool) (c z : ℂ) (δ η ε : ℝ), z ∈ ball c δ → δ < η → η < ε → 2 * ε < π →
  ball c ε ⊆ I.openStrip → ∀ F : WPField (sd p.q).r → PlaneRay, PlaneVersion (sd p.q) F →
  ∀ (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P] (h : Ω → Fld I.window) (G : Ω → PlaneField),
    Beside p I (win (ball c η)) P h G →
    ∀ᵐ ω ∂P, ∀ A : Curve, I.graphAt p (h ω) s A → ∀ a b : ℝ, 0 < a → a < b → b < 1 →
      (A.part a b).subarc (I.localRay p s (win (ball c δ)) (win (ball c η)) (win (ball c ε)) z (h ω)) →
      ∀ i : ℤ, Turned F (AnnularCut.pathAngle p s) z (G ω) i → ∀ f : ℝ → ℝ, ContinuousOn f (Ioo a b) → StrictMonoOn f (Ioo a b) →
        (∀ u ∈ Ioo a b, N79_1Cross.ext A u = ln F (AnnularCut.pathAngle p s) z (G ω) (f u) ∧
          f u ≤ (ray F (AnnularCut.pathAngle p s) z (G ω)).exitTime (around (win (ball c δ)) z)) →
        ∀ u v : ℝ, a < u → u < v → v < b →
          (full p s 0 A).arg u v = (lay F (AnnularCut.pathAngle p s) z (G ω) i).arg (f u) (f v)

end IGBlueprint.Lib.N79_1RulOrd
