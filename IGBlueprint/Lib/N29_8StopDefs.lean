import IGBlueprint.Lib.N29_8NameDefs
import IGBlueprint.Lib.N29_8CutsDefs

/-! The stops of the second ray for the cuts of the selected branch (node 29.8):
the record at a stop, the eligible event and the curve time. -/

set_option autoImplicit false

noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N29_8

variable {Ω : Type} [mΩ : MeasurableSpace Ω]

/-- The second ray, in the indexing fixed by the ground ray. -/
def second (γ : Ω → Fin 2 → Ray) (x : Ω) : Ray := (γ x 0).companion (γ x 1)

/-- The record at stop `u`: the whole ground ray, and the second ray stopped at `u`. -/
def stopRecord (γ : Ω → Fin 2 → Ray) (u : ℝ) (x : Ω) : Ray × PlaneRay :=
  ((γ x 0).ground, Ray.atClock ⊤ (second γ x) u)

/-- The logarithmic position of the second ray at original time `u`. -/
def stopPos (p : Seed) (θ : Fin 2 → ℝ) (γ : Ω → Fin 2 → Ray) (u : ℝ) (x : Ω) : ℂ :=
  (sheets p (θ 1) (second γ x) 0).pos u

/-- Stop `u` is eligible: the second ray is then inside the open room of the
named lens, hence after the entry, before the exit and off both walls. -/
def stopSet (p : Seed) (θ : Fin 2 → ℝ) (γ : Ω → Fin 2 → Ray) (i : ℕ) (E : Set Ω)
    (u : ℝ) : Set Ω :=
  {x | x ∈ E ∧ Ray.live ⊤ (second γ x) u ∧
    ∃ l : Lens, Tag p (θ 0) (γ x 0).ground i l ∧ packed (stopPos p θ γ u x) ∈ l.room}

/-- The time of the transit curve at the point reached at stop `u`. -/
def stopCurveTime (p : Seed) (θ : Fin 2 → ℝ) (γ : Ω → Fin 2 → Ray) (i : ℕ)
    (X : Ω → HalfPath) (u : ℝ) (x : Ω) : ℝ≥0 :=
  sInf {s : ℝ≥0 | ∃ l : Lens, Tag p (θ 0) (γ x 0).ground i l ∧
    pt ((X x).η s) = InverseOn l.chart (closure half) (packed (stopPos p θ γ u x))}

end IGBlueprint.Lib.N29_8

end
