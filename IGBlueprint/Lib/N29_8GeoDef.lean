import IGBlueprint.Lib.N29_8FinGraph
import IGBlueprint.Lib.N29_7FinBanks

/-!
# Node 29.8, part A: how the second ray runs through a lens

`Pair`: what nodes 29.1 and 29.2 say about one sample of two rays. `timesIn`, `posIn`: the times at which
a ray runs through the closed lens (without its two ends), and its position in the chart of the lens.
`RunCross`: the statement of the theorem `N29_8Geo.run_cross`, proved in `N29_8Geo.lean`.
-/

set_option autoImplicit false
noncomputable section
open Set Filter Topology Metric Complex
open scoped NNReal Real

namespace IGBlueprint.Lib.N29_8Geo
open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N29_7Fin IGBlueprint.Lib.N29_8Fin

/-- **One sample of two rays**: both are fine, their projected lines have no common arc (29.1), and the
line of the second ray lies between the line of the first ray and the next sheet of that line (29.2). -/
structure Pair (p : Seed) (θ φ : ℝ) (e₁ e₂ : PlaneRay) : Prop where
  old : Fine e₁
  new : Fine e₂
  share : ¬ ((sheets p θ e₁.sequence 0).project 0).sharedAny ((sheets p φ e₂.sequence 0).project 0)
  btw : (sheets p θ e₁.sequence 0).between (sheets p φ e₂.sequence 0) (sheets p θ e₁.sequence 1)

/-- The times at which the line of a ray is in the closed lens, without the two ends of the lens. -/
def timesIn (l : Lens) (e : PlaneRay) : Set ℝ := {t | e.tipLog t ∈ l.liftMap '' (closure H \ {0})}

/-- The position of the ray in the chart of the lens. -/
def posIn (l : Lens) (e : PlaneRay) (t : ℝ) : ℂ := Function.invFunOn l.liftMap (closure H \ {0}) (e.tipLog t)

/-- The statement for one lens. The clock of the half path is `kp`, the time of the ray. -/
structure Runs (p : Seed) (φ : ℝ) (e : PlaneRay) (l : Lens) (I : Set ℝ) (Z : ℝ → ℂ) : Prop where
  run : Run I Z
  cross : Cross e l (runPath I Z) (kp I Z)
  lift : ∀ t ∈ I, l.liftMap (Z t) = e.tipLog t
  curve : hcurve (runPath I Z) = l.transit p φ e.sequence

/-- **The statement of `run_cross`.** -/
def RunCross : Prop := ∀ (p : Seed) (θ φ : ℝ) (e₁ e₂ : PlaneRay), Pair p θ φ e₁ e₂ →
  ∀ l : Lens, l.based p θ e₁.sequence → Runs p φ e₂ l (timesIn l e₂) (posIn l e₂)

/-- The form with existential path and clock. -/
theorem RunCross.exists (h : RunCross) {p : Seed} {θ φ : ℝ} {e₁ e₂ : PlaneRay} (hP : Pair p θ φ e₁ e₂) {l : Lens}
    (hl : l.based p θ e₁.sequence) : ∃ I Z κ, Run I Z ∧ Cross e₂ l (runPath I Z) κ ∧
      (∀ t ∈ I, l.liftMap (Z t) = e₂.tipLog t) ∧
      hcurve (runPath I Z) = l.traversal (sheets p φ e₂.sequence 0).packedLine := by
  have h1 := h p θ φ e₁ e₂ hP l hl
  exact ⟨_, _, _, h1.run, h1.cross, h1.lift, h1.curve⟩

end IGBlueprint.Lib.N29_8Geo
