import IGBlueprint.Lib.N72_7FinKfl
import IGBlueprint.Lib.N72_7FinFloDefs

/-!
# Node 72.7, `FlankB`: the foot is visited before its copy, at the critical weight

`Bfo r q`: what is used of the band from the root, in terms of the lifted path only. `Nib`: `Flk.Nic` with the clause `apart` only up to the landing; this holds in the case `B`.
Three facts on the law of the path with the critical weight are used. No one uses another one. `RetC` is proved in `N72_7FinKfbRet`.

* `CutC`: `Flo.CutStep` at the critical weight. (Without the free point on the left this is false for `K < 8`: on the side of the mark the right side of the path is the line, and the left
  side comes back to it. If `e` is free, the points visited are in `(e, e + 1)`, so `1 + y` is not visited.)
* `LeftC`: `Flo.LeftStep` at the critical weight.
* `RetC`: at the first time when no point of the circle is free, the path starts anew; so it does not come back to the tip of this time.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology
open scoped NNReal ENNReal Real

namespace IGBlueprint.Lib.N72_7Fin.Kfb

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N72_3Fin.Roo (cv)
open IGBlueprint.Lib.N72_7Fin.Flk (Free New Fla)
open IGBlueprint.Lib.N72_7Fin.Flo (Lft)
open IGBlueprint.Lib.RadSew (shiftW)

/-- **What is used of the band from the root** at the critical weight, if the foot `q` is visited before `1 + q`. -/
structure Bfo (r : Radial) (q : ℝ) : Prop where
  foot : q ∈ Ioo (-1 : ℝ) 0
  real : ∀ (t : ℝ≥0) (y : ℝ), cv r t = y → y ∈ Icc q 0 ∨ (∃ j : ℕ, 1 ≤ j ∧ y ∈ Ioo ((j : ℝ) - 1) (j + q)) ∨ y ∈ Icc 0 (1 + q)
  fill : ∀ y ∈ Icc 0 (1 + q), ∃ t, cv r t = (y : ℂ)
  first : ∃ t, cv r t = q ∧ ∀ t' < t, cv r t' ≠ ((1 + q : ℝ) : ℂ)

/-- What is used of the path at the landings. -/
structure Nib (r : Radial) : Prop where
  whole : N47_2Fin.Whole r
  gen : N23_1Fin.AllGen r.W
  cset : r ∈ IGBlueprint.Lib.N21_3.Cset
  rng : ∀ t, r.oneGap t ∈ Icc 0 (2 * π)
  mark : ∀ t, noCollisionTime r.oneGap t ∧ r.V 0 t = r.W 0 + cotInt r.oneGap t
  low : ∀ (t : ℝ≥0) (y : ℝ), cv r t = y → -1 < y
  apart : ∀ (t : ℝ≥0) (y : ℝ), New r t y → ∀ t' ≤ t, ∀ n : ℤ, cv r t' = y + n → n = 0

/-- No point on the left of the root cuts the past in two, as long as a point `e` further to the left is free. (The text of `Flo.Cut`.) -/
def CutL (r : Radial) : Prop := ∀ (t : ℝ≥0) (e y : ℝ), -1 < e → e < y → y < 0 → Free r t e → IsPreconnected (r.trace t \ {cis (r.W 0 + 2 * π * y)})

/-- At a return to the least real value so far the path visits accesses just to the left of the driver. -/
def LeftL (r : Radial) : Prop := ∀ (t u σ : ℝ≥0) (y : ℝ), t ≤ u → u < σ → cv r t = y → cv r σ = y → (∀ s ≤ σ, ∀ y' : ℝ, cv r s = y' → y ≤ y') →
  (∀ s ∈ Ico u σ, cv r s ≠ y) → Lft (shiftW r.W σ)

/-- After the first time when no point of the circle is free the path does not come back to the tip of this time, if the gap is `0` then. -/
def RetL (r : Radial) : Prop := ∀ t : ℝ≥0, (∀ φ : ℝ, ¬ Free r t φ) → (∀ s < t, ∃ φ : ℝ, Free r s φ) → r.oneGap t = 0 → ∀ v : ℝ≥0, 0 < v →
  radialTip (shiftW r.W t) v ≠ cis (r.W t)

/-- **Part 1** (law, from 42.2). -/
def CutC : Prop := N72_2Fin.Open42_2L → ∀ K μ : ℝ, 4 < K → ∀ᵐ r ∂radial K μ (.one 0 0 (crit K)), CutL r

/-- **Part 2** (law). -/
def LeftC : Prop := ∀ K μ : ℝ, 4 < K → ∀ᵐ r ∂radial K μ (.one 0 0 (crit K)), LeftL r

/-- **Part 3** (law). -/
def RetC : Prop := ∀ K μ : ℝ, 4 < K → ∀ᵐ r ∂radial K μ (.one 0 0 (crit K)), RetL r

end IGBlueprint.Lib.N72_7Fin.Kfb
