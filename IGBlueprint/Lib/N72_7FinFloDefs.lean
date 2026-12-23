import IGBlueprint.Lib.N72_7FinFlkDefs

/-!
# Node 72.7, `OnceStep`: the parts

Law: `radial K μ (.one 0 0 c)`, `crit K < c < avoid K`. The least real value `y < 0` of the whole lifted path is taken once. The argument is the same for all `K > 4`.

* `CutStep` (from 42.2): while a point `e` of the circle is free, no point of the circle between `e` and the root, on the side of the root without the force, cuts the past in two.
  (The two sides of a band do not meet on that side.) On the other side this is false for `K < 8`, `c < 0`.
* `LeftStep` (strong Markov property): at a return to the least real value so far, the path visits accesses just to the left of the driver at once.

They do not use each other. `onceStep_of` (`N72_7FinFloAsm`) makes `OnceStep` of them and of the regularity `Nic` of the path.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology
open scoped NNReal ENNReal Real

namespace IGBlueprint.Lib.N72_7Fin.Flo

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N72_3Fin.Roo (cv)
open IGBlueprint.Lib.N72_7Fin.Flk (Free)
open IGBlueprint.Lib.RadSew (shiftW)

/-- **No point on the left of the root cuts the past in two**, as long as a point `e` further to the left is free. -/
def Cut (r : Radial) : Prop := ∀ (t : ℝ≥0) (e y : ℝ), -1 < e → e < y → y < 0 → Free r t e → IsPreconnected (r.trace t \ {cis (r.W 0 + 2 * π * y)})

/-- The path of the driver `W` visits points of the circle to the left of its root at once. -/
def Lft (W : Angle) : Prop := ∀ δ > 0, ∃ s : ℝ≥0, 0 < s ∧ (s : ℝ) < δ ∧ ∃ x ∈ Ioo (-δ) 0, radialTip W s = cis (W 0 + x)

/-- **Part A** (law, from 42.2). -/
def CutStep : Prop := N72_2Fin.Open42_2L → ∀ K c μ : ℝ, 4 < K → crit K < c → c < avoid K → ∀ᵐ r ∂radial K μ (.one 0 0 c), Cut r

/-- **Part B** (law). `σ` is a return to `y`, the least real value on `[0, σ]`; `y` is not visited on `[u, σ)`. -/
def LeftStep : Prop := ∀ K c μ : ℝ, 4 < K → crit K < c → c < avoid K → ∀ᵐ r ∂radial K μ (.one 0 0 c), ∀ (t u σ : ℝ≥0) (y : ℝ), t ≤ u → u < σ →
  cv r t = y → cv r σ = y → (∀ s ≤ σ, ∀ y' : ℝ, cv r s = y' → y ≤ y') → (∀ s ∈ Ico u σ, cv r s ≠ y) → Lft (shiftW r.W σ)

end IGBlueprint.Lib.N72_7Fin.Flo
