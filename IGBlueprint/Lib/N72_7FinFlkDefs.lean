import IGBlueprint.Lib.N72_7FinFnrPar
import IGBlueprint.Lib.N72_2FinDefs

/-!
# Node 72.7, `FlankStep`: the parts

All parts speak of the path with one mark `c` at the driver `0` (law `radial K μ (.one 0 0 c)`), or of one path (`Nic`: what is used of it).
A landing (`New`): the lifted path is at the real point `y < 0` and all earlier real points are to the right of `y`.

* `DenseStep` (law): at a dense set of times before a point `φ` of the circle is cut off, the lifted past has no dead end (`Thru`); from the bands of 72.5.
* `InjStep` (one path): so at a landing the map `em` of the cover is injective on the CLOSED half-plane.
* `MarkStep` (one path): if `em` is injective at a landing, the mark is at a distance in `(0, 2π)` from the tip, and the arc between its copy and the tip is the free line.
* `OnceStep` (law): the foot is visited once.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology
open scoped NNReal ENNReal Real

namespace IGBlueprint.Lib.N72_7Fin.Flk

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N72_3Fin.Roo (cv)
open IGBlueprint.Lib.N72_3Fin.Lap (em)

/-- What is used of the path. The last two clauses are read off the band from the root above the critical weight. -/
structure Nic (r : Radial) : Prop where
  whole : N47_2Fin.Whole r
  gen : N23_1Fin.AllGen r.W
  cset : r ∈ IGBlueprint.Lib.N21_3.Cset
  rng : ∀ t, r.oneGap t ∈ Icc 0 (2 * π)
  mark : ∀ t, noCollisionTime r.oneGap t ∧ r.V 0 t = r.W 0 + cotInt r.oneGap t
  low : ∀ (t : ℝ≥0) (y : ℝ), cv r t = y → -1 < y
  apart : ∀ (t t' : ℝ≥0) (y : ℝ) (n : ℤ), y < 0 → cv r t = y → cv r t' = y + n → n = 0

/-- **A landing** at `y`. -/
def New (r : Radial) (t : ℝ≥0) (y : ℝ) : Prop := y < 0 ∧ cv r t = y ∧ ∀ t' < t, ∀ y' : ℝ, cv r t' = y' → y < y'

/-- The point `φ` of the circle, in turns from the root, is not cut off at the time `t`. -/
def Free (r : Radial) (t : ℝ≥0) (φ : ℝ) : Prop := cis (r.W 0 + 2 * π * φ) ∈ closure (r.dom t) \ r.trace t

/-- **The lifted past at the time `v` has no dead end**: an open bounded set whose boundary, up to one point `z`, is in the lifted domain, contains no point of the past
if it contains neither the root nor, up to its boundary, the tip. -/
def Thru (r : Radial) (v : ℝ≥0) : Prop := ∀ (G : Set ℂ) (z : ℂ), IsOpen G → Bornology.IsBounded G →
  (∀ w ∈ frontier G, w = z ∨ cis (r.W 0) * Complex.exp (2 * π * Complex.I * w) ∈ r.dom v) → 0 ∉ G → cv r v ∉ closure G → ∀ s ≤ v, cv r s ∉ G

/-- Such times are dense as long as a point of the circle is not cut off. -/
def Dense (r : Radial) : Prop := ∀ φ : ℚ, (φ : ℝ) ∈ Ioo (-1 : ℝ) 0 → ∀ s t : ℝ≥0, s < t → Free r t φ → ∃ v ∈ Ioo s t, Thru r v

/-- **Part 1.** -/
def DenseStep : Prop := N72_2Fin.Open42_2L → ∀ K c μ : ℝ, 4 < K → crit K ≤ c → c < avoid K → ∀ᵐ r ∂radial K μ (.one 0 0 c), Dense r

/-- **Part 2** (not random). -/
def InjStep : Prop := ∀ r, Nic r → Dense r → ∀ t y, New r t y → InjOn (em r.W t) {z | 0 ≤ z.im}

/-- **Part 3** (not random). -/
def MarkStep : Prop := ∀ r, Nic r → ∀ t y, New r t y → InjOn (em r.W t) {z | 0 ≤ z.im} → r.oneGap t / fullTurn ∈ Ioo (0 : ℝ) 1 ∧
  ∃ ν : ℝ → ℝ, StrictMonoOn ν (Ioc (r.oneGap t / fullTurn - 1) 0) ∧ ∀ θ ∈ Ioc (r.oneGap t / fullTurn - 1) 0,
    em r.W t θ = r.W 0 + 2 * π * ν θ ∧ ν θ ∈ Ioo (-1 : ℝ) 0

/-- **Part 4.** The least real value of the whole path is taken once. -/
def OnceStep : Prop := ∀ K c μ : ℝ, 4 < K → crit K < c → c < avoid K → ∀ᵐ r ∂radial K μ (.one 0 0 c), ∀ (t : ℝ≥0) (y : ℝ), y < 0 → cv r t = y →
  (∀ (t' : ℝ≥0) (y' : ℝ), cv r t' = y' → y ≤ y') → ∀ t' > t, cv r t' ≠ y

/-- The conclusion for one path. -/
def Fla (r : Radial) : Prop := Continuous r.oneGap ∧ ∀ s ∈ Ioo (-1 : ℝ) 0, ∀ t, Fnr.Lan r s t → Fnr.Flank r t (r.oneGap t / fullTurn)

end IGBlueprint.Lib.N72_7Fin.Flk
