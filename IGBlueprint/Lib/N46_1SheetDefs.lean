import IGBlueprint.Lib.N46_1SheetReading
import IGBlueprint.Lib.N40_2RepOrg
import IGBlueprint.Lib.N40_2RepStaC
import IGBlueprint.Lib.N4_6FieldCompose
import IGBlueprint.Lib.N27_1TotalField
import IGBlueprint.Lib.N29_1PullScale
import IGBlueprint.Lib.N29_1Dyadic
import IGBlueprint.Lib.N28_2P1Bank
import IGBlueprint.Lib.N4_7Inv
import IGBlueprint.Lib.N21_2BanksAll
import IGBlueprint.Lib.N21_2FinChart
import IGBlueprint.Lib.N21_3CenterChart
import IGBlueprint.Lib.N46_2FinLocD
import IGBlueprint.Lib.BankTest

/-! Definitions shared by the pieces of `wall_value` of m.sheet_reading (46.1). -/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology
open scoped Real

namespace IGBlueprint.Lib.N46_1

open IGBlueprint

/-- The lower wall as a plane ray, deck-aligned: it is `originRay p (π/2) h`. -/
def wallRay (p : Seed) (h : PlaneField) : PlaneRay :=
  let g := shift h (π/2*p.σ)
  let e := planeVersion p (reduceField p.r g)
  e.addIndex (Classical.epsilon fun j => (e.addIndex j).aligned p g)

theorem wallRay_sequence (p : Seed) (h : PlaneField) :
    originRay p (π/2) h = wallRay p h := rfl

/-- The field of the lower wall in its exterior disk chart at capacity time `s`. -/
def wallField (p : Seed) (h : PlaneField) (s : ℝ) : Fld punctured :=
  let e := wallRay p h
  pullAdd punctured (localCoord (e.inv s))
    (fun z => -e.chartTerm p s (localCoord (e.inv s) z)) (shift h (π/2*p.σ))

def wallMean (p : Seed) (h : PlaneField) (s : ℝ) : ℂ → ℝ :=
  ((wallRay p h).lifted p.ρ s).harmonic p.q p.C

/-- Sheet `n` of the lower wall. -/
abbrev wallSheet (p : Seed) (h : PlaneField) (n : ℤ) : Passage :=
  sheets p (π/2) (sectorWalls p h).1 n

def subArc (S : Passage) (σ₁ σ₂ : ℝ) : Curve :=
  Curve.ofFun fun t => pt (S.pos (σ₁ + t*(σ₂-σ₁)))

/-- The chart of `bankMark` at the mark `y`. -/
def markChart (c : Curve) (y : ℚ) : ℂ → ℂ := fun z => localCoord c.slitChart (z + (y : ℝ))

/-- The conditions of `bankMark`. -/
def Admissible (c : Curve) (y r : ℚ) : Prop :=
  c.Simple ∧ pole ∉ c.trace ∧ 0 < r ∧ r < |y| ∧
    (∀ z ∈ closure (halfDisk r), c.slitChart (pt (z+(y : ℝ))) ≠ pole) ∧
    InjOn (Complex.exp ∘ markChart c y) (closure (halfDisk r))

/-- The half disk at the mark sees the wall only along the sub-arc, on its real side. -/
def Clear (S : Passage) (c : Curve) (y r : ℚ) (σ₁ σ₂ : ℝ) : Prop :=
  ∀ z ∈ closure (halfDisk r), ∀ t ∈ S.I,
    Complex.exp (markChart c y z) = Complex.exp (S.pos t) → z.im = 0 ∧ t ∈ Icc σ₁ σ₂

/-- A conformal chart of the unit disk at a boundary arc, reflected across it. -/
def ArcChart (r : ℚ) (φ : ℂ → ℂ) : Prop :=
  ∃ ρ : ℝ, (r : ℝ) < ρ ∧ DifferentiableOn ℂ φ (Metric.ball 0 ρ) ∧ InjOn φ (Metric.ball 0 ρ) ∧
    (∀ w ∈ Metric.ball (0 : ℂ) ρ, w.im = 0 → ‖φ w‖ = 1) ∧
    (∀ w ∈ Metric.ball (0 : ℂ) ρ, 0 < w.im → ‖φ w‖ < 1)

/-- The sided secant lift of `f` on the closed half disk, normalised by `arg f'` inside. -/
def SidedLift (f : ℂ → ℂ) (r : ℚ) (L : ℂ → ℂ → ℝ) : Prop :=
  let a : ℂ := r/2*Complex.I
  PairLift (closure (halfDisk r)) f L ∧
    Tendsto (L a) (𝓝[closure (halfDisk r) \ {a}] a) (𝓝 (deriv f a).arg)

end IGBlueprint.Lib.N46_1
