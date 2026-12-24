import IGBlueprint.Lib.N79_1FogTxt
import IGBlueprint.Lib.N79_1FomTxt

/-!
# Node 79.1, second line: the open parts of `ForePathStep`

The second line, read in the disc by the chart of the stub, is a curve `c` in the closed disc from `cis v` to `0`.

* `GeoStep`: it is a proper traversal: the domains of `0` decrease strictly, and at a dense set of times the future is a limit of curves in the domain (29.5: the lines do not cross).
* `DriveStep`: such a curve has a continuous radial driver, which is measurable in the curve (45.1).
* `ThinStep`: at rational times the points of the circle to which the line comes back are a null set. This needs the LAW of the lines: a curve that touches a fat Cantor set of the
  circle and makes only tiny excursions in between has a continuous driver, but its marks do not solve `V = v + cotInt`; a singular term is left.
* `EdgeStep`: for a driver with null contacts, the two marks which start at the driver solve the angle equation. The mark between them is `N79_1Fol.exists_between`.
* `FlowMeasStep`: the solution of the angle equation is measurable in the driver.

`N79_1FoaTop` proves `ForePathStep` from them.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N79_1Foa

open IGBlueprint IGBlueprint.Lib.N79_1Fog
open IGBlueprint.Lib.N79_1Fom (Flow)

/-- The domain of `0` which the curve leaves in the disc. -/
def left (c : ℝ → ℂ) (t : ℝ) : Set ℂ := connectedComponentIn (D \ c '' Icc 0 t) 0

/-- A proper traversal of the disc from `cis v` to `0`. It may touch the circle and its own past. -/
structure Inner (v : ℝ) (c : ℝ → ℂ) : Prop where
  cont : ContinuousOn c (Ici 0)
  start : c 0 = cis v
  mem : ∀ t, 0 ≤ t → ‖c t‖ ≤ 1 ∧ c t ≠ 0
  lim : Tendsto c atTop (𝓝 0)
  strict : ∀ s t, 0 ≤ s → s < t → left c t ⊂ left c s
  near : ∀ a b, 0 ≤ a → a < b → ∃ t ∈ Ioo a b, ∀ u > t, ∀ ε : ℝ, 0 < ε → ∃ γ : ℝ → ℂ, ContinuousOn γ (Icc t u) ∧
    MapsTo γ (Icc t u) (left c t) ∧ ∀ r ∈ Icc t u, dist (γ r) (c r) < ε

variable (p : PairParameters) (v : ℝ) (k : Smp p)

/-- The chart of the stub carries `c` to the second line, up to a change of the clock. -/
def Reads (c : ℝ → ℂ) : Prop :=
  ∃ T : ℝ → ℝ, ContinuousOn T (Ioi 0) ∧ StrictMonoOn T (Ioi 0) ∧ ∀ t, 0 < t → c t ∈ D \ {0} → chart p v k (c t) = (two p k).η (T t)

/-- `W` is the radial driver of the curve `c`. -/
structure Driven (v : ℝ) (c : ℝ → ℂ) (W : Angle) : Prop where
  cont : Continuous W
  start : W 0 = v
  gen : ∀ t, diskGenerated W t
  tip : Continuous (radialTip W)
  eq : ∃ σ : ℝ≥0 → ℝ, Continuous σ ∧ StrictMono σ ∧ σ 0 = 0 ∧ ∀ t, radialTip W t = c (σ t)

/-- After the time `s` the line comes back to a null set of the circle (in the disc of the time `s`). -/
def Thin (W : Angle) (s : ℝ≥0) : Prop :=
  volume {θ : ℝ | θ ∈ Ioo (W s) (W s + 2 * π) ∧ ∃ r : ℝ≥0, 0 < r ∧ radialTip (fun u => W (s + u)) r = cis θ} = 0

/-- **Open part 1: the curve in the disc.** -/
def GeoStep : Prop :=
  ∀ p : PairParameters, p.good → ∀ v : ℝ, ∃ c : Smp p → ℝ → ℂ, (∀ t, Measurable fun k => c k t) ∧
    ∀ᵐ k ∂wpField (ps p).r, gap p k ∈ Ioo 0 (2 * π) ∧ Inner v (c k) ∧ Reads p v k (c k)

/-- **Open part 2: the driver** (deterministic, with measurability). -/
def DriveStep : Prop :=
  ∀ {T : Type} [MeasurableSpace T] (μ : Measure T) [IsFiniteMeasure μ] (v : ℝ) (c : T → ℝ → ℂ), (∀ t, Measurable fun x => c x t) → (∀ᵐ x ∂μ, Inner v (c x)) →
    ∃ W : T → Angle, (∀ t, Measurable fun x => W x t) ∧ ∀ᵐ x ∂μ, Driven v (c x) (W x)

/-- **Open part 3: the contacts are null** (the law of the lines). -/
def ThinStep : Prop :=
  ∀ p : PairParameters, p.good → ∀ v : ℝ, ∀ᵐ k ∂wpField (ps p).r, ∀ c : ℝ → ℂ, ∀ W : Angle, Inner v c → Reads p v k c → Driven v c W →
    ∀ s : ℚ≥0, Thin W (s : ℝ≥0)

/-- **Open part 4: the two marks at the driver** (deterministic). -/
def EdgeStep : Prop :=
  ∀ W : Angle, Continuous W → (∀ t, diskGenerated W t) → Continuous (radialTip W) → (∀ s : ℚ≥0, Thin W (s : ℝ≥0)) →
    (∃ V, ∀ T, Flow W V (W 0) T) ∧ ∃ V, ∀ T, Flow W V (W 0 + 2 * π) T

/-- **Part 5: the marks are measurable in the driver** (proved: `flowMeasStep`, `N79_1FoaMea`). -/
def FlowMeasStep : Prop :=
  ∀ {T : Type} [MeasurableSpace T] (μ : Measure T) [IsFiniteMeasure μ] (W : T → Angle) (x : T → ℝ), (∀ t, Measurable fun z => W z t) → Measurable x →
    (∀ᵐ z ∂μ, Continuous (W z) ∧ ∃ V, ∀ T, Flow (W z) V (x z) T) →
    ∃ V : T → Angle, (∀ t, Measurable fun z => V z t) ∧ ∀ᵐ z ∂μ, ∀ T, Flow (W z) (V z) (x z) T

end IGBlueprint.Lib.N79_1Foa
