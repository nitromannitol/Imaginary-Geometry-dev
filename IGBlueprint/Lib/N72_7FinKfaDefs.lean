import IGBlueprint.Lib.N72_7FinKfl
import IGBlueprint.Lib.N72_7FinFlkDefs

/-!
# Node 72.7, `FlankA`: the parts

Law: the path with one mark of the critical weight at the driver `0`. `1 + q` is the greatest real value before the path is at the foot `q`. After its first visit an excursion of the gap begins.

* `Mis` (open; `MisLo` for `K < 8`, `MisHi` for `8 ≤ K`): during this excursion the path is not at `1 + q` again.
* `Lnd` (open; `LandStep`): at the critical weight the gap closes exactly at the mark. So the tip then has the value `1 + q` (gap `0`) or `q` (gap `2π`).
* `Rise` (strong Markov property, proved): when the gap comes to `0`, the path visits accesses just to the right of the driver at once. So the gap does not close at `1 + q`.
* `Leave` (strong Markov property, proved): after a time with gap `2π` the path does not come back to its tip.

The open parts do not use each other. All other parts of `FlankA` are not random (`Bas`: what is used of the path).
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology
open scoped NNReal ENNReal Real

namespace IGBlueprint.Lib.N72_7Fin.Kfa

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N72_3Fin.Roo (cv)
open IGBlueprint.Lib.N23_1Fin (coverStep)

/-- What is used of the path, for all weights. -/
structure Bas (r : Radial) : Prop where
  whole : N47_2Fin.Whole r
  gen : N23_1Fin.AllGen r.W
  cset : r ∈ IGBlueprint.Lib.N21_3.Cset
  rng : ∀ t, r.oneGap t ∈ Icc 0 (2 * π)
  mark : ∀ t, noCollisionTime r.oneGap t ∧ r.V 0 t = r.W 0 + cotInt r.oneGap t

/-- **No return inside an excursion of the gap.** The path is at the real point `y` when the gap is `0`, the line just to its right is free then, and afterwards the gap stays inside `(0, 2π)`.
Then the path is not at this point of the circle again. (A return along the flow of the mark would close the gap; so it would be along another access.) -/
def Mis (r : Radial) : Prop := ∀ (t σ : ℝ≥0) (y : ℝ), t < σ → y ∈ Ioo (0 : ℝ) 1 → cv r t = y → r.oneGap t = 0 → (∃ ε > 0, ∀ φ ∈ Ioo y (y + ε), Flk.Free r t φ) →
  (∀ s ∈ Ioc t σ, r.oneGap s ∈ Ioo 0 (2 * π)) → r.tip σ ≠ r.tip t

/-- **The gap closes at the mark.** The gap is inside `(0, 2π)` on `[u, σ)` and `0` or `2π` at `σ`: then the tip of the time `σ`, seen at the time `u`, is the mark or its copy. -/
def Lnd (r : Radial) : Prop := ∀ u σ : ℝ≥0, u < σ → (∀ s ∈ Ico u σ, r.oneGap s ∈ Ioo 0 (2 * π)) → r.oneGap σ = 0 ∨ r.oneGap σ = 2 * π →
  coverStep r.W u σ (r.W σ : ℂ) = ((r.W u + r.oneGap u - r.oneGap σ : ℝ) : ℂ)

/-- When the gap comes to `0`, accesses just to the right of the driver are visited at once. -/
def Rise (r : Radial) : Prop := ∀ u σ : ℝ≥0, u < σ → (∀ s ∈ Ico u σ, r.oneGap s ≠ 0) → r.oneGap σ = 0 → ∀ δ > 0, ∃ s : ℝ≥0, 0 < s ∧ (s : ℝ) < δ ∧
  ∃ x ∈ Ioo 0 δ, coverStep r.W σ (σ + s) (r.W (σ + s) : ℂ) = ((r.W σ + x : ℝ) : ℂ)

/-- After a time with gap `2π` the path does not come back to its tip. -/
def Leave (r : Radial) : Prop := ∀ u σ : ℝ≥0, u < σ → (∀ s ∈ Ico u σ, r.oneGap s ≠ 2 * π) → r.oneGap σ = 2 * π → ∀ v : ℝ≥0, 0 < v →
  radialTip (RadSew.shiftW r.W σ) v ≠ cis (r.W σ)

/-- **Part 1a** (law), `K < 8`: a given access off the side of the mark is not hit. -/
def MisLo : Prop := N72_2Fin.Open42_2L → ∀ K μ : ℝ, 4 < K → K < 8 → ∀ᵐ r ∂radial K μ (.one 0 0 (crit K)), Mis r

/-- **Part 1b** (law), `8 ≤ K`: no point of the line on the side of the mark cuts the past in two. -/
def MisHi : Prop := N72_2Fin.Open42_2L → ∀ K μ : ℝ, 8 ≤ K → ∀ᵐ r ∂radial K μ (.one 0 0 (crit K)), Mis r

/-- **Part 2** (law). -/
def LandStep : Prop := ∀ K μ : ℝ, 4 < K → ∀ᵐ r ∂radial K μ (.one 0 0 (crit K)), Lnd r

/-- (law, proved in `N72_7FinKfaRis`) -/
def RiseStep : Prop := ∀ K μ : ℝ, 4 < K → ∀ᵐ r ∂radial K μ (.one 0 0 (crit K)), Rise r

/-- (law, proved in `N72_7FinKfaTwo`) -/
def LeaveStep : Prop := ∀ K μ : ℝ, 4 < K → ∀ᵐ r ∂radial K μ (.one 0 0 (crit K)), Leave r

end IGBlueprint.Lib.N72_7Fin.Kfa
