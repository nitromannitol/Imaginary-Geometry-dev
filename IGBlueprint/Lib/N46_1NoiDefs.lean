import IGBlueprint.OccupiedStrip
import IGBlueprint.PlaneSwitches
import IGBlueprint.S28GraphData
import IGBlueprint.S24WindowData
import IGBlueprint.DiskWindow

/-!
# Node 46.1, the piece `arc_noise`: the definitions of its statement

Word for word the definitions of the group which owns 46.1.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology
open scoped Real

namespace IGBlueprint.Lib.N46_1Noise

open IGBlueprint

/-- The lower wall as a plane ray, deck-aligned: it is `originRay p (π/2) h`. -/
def wallRay (p : Seed) (h : PlaneField) : PlaneRay :=
  let g := shift h (π/2*p.σ)
  let e := planeVersion p (reduceField p.r g)
  e.addIndex (Classical.epsilon fun j => (e.addIndex j).aligned p g)

/-- The field of the lower wall in its exterior disk chart at capacity time `s`. -/
def wallField (p : Seed) (h : PlaneField) (s : ℝ) : Fld punctured :=
  let e := wallRay p h
  pullAdd punctured (localCoord (e.inv s))
    (fun z => -e.chartTerm p s (localCoord (e.inv s) z)) (shift h (π/2*p.σ))

def wallMean (p : Seed) (h : PlaneField) (s : ℝ) : ℂ → ℝ :=
  ((wallRay p h).lifted p.ρ s).harmonic p.q p.C

/-- A conformal chart of the unit disk at a boundary arc, reflected across it. -/
def ArcChart (r : ℚ) (φ : ℂ → ℂ) : Prop :=
  ∃ ρ : ℝ, (r : ℝ) < ρ ∧ DifferentiableOn ℂ φ (Metric.ball 0 ρ) ∧ InjOn φ (Metric.ball 0 ρ) ∧
    (∀ w ∈ Metric.ball (0 : ℂ) ρ, w.im = 0 → ‖φ w‖ = 1) ∧
    (∀ w ∈ Metric.ball (0 : ℂ) ρ, 0 < w.im → ‖φ w‖ < 1)

end IGBlueprint.Lib.N46_1Noise
