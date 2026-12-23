import IGBlueprint.Lib.N72_7FinFnrDefs
import IGBlueprint.Lib.N72_3FinRooDefs
import IGBlueprint.Lib.N72_3FinLapUni

/-!
# Node 72.7, `SpotStep`: the parts

The picture at the foot starts at a landing: the first time `t` at which the lifted path `cv` is on the line at or beyond a level `s < 0` (`Lan`). Such times go to the visit of the
foot. At a landing the left side of the tip is the free line, the right side is the outer side of the past.

* `FlankStep` (path): at a landing the map `Et` of the cover is injective up to the line, on a strip about the tip whose width is the gap of the mark, and it is the line on the left.
* `StartStep` (law, no landing): a pair with ONE mark at a distance `≥ δ` from its driver is, near its start, a bare sample in a fixed chart. The good pairs contain ONE measurable
  set, which does not depend on the distance `x`: else the null sets for each `x` could not be put together at a landing, where `x` is random.
* `MarkovStep` (law): the strong Markov property at the landings of the levels in `ℚ`.
* `GlueStep` (not random): `φ = Et ∘ m` is the picture at the foot.
* `SpotCrit`: `SpotStep` at the critical weight, where there is no landing with the mark away from the foot.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N72_7Fin.Fnr

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N72_3Fin (Fit T)
open IGBlueprint.Lib.N72_3Fin.Roo (cv)
open IGBlueprint.Lib.N72_4Fin (fut Fut Sees)
open IGBlueprint.Lib.N72_7Fin.Fot (bp)
open QuantumZipper (H)

/-- **The map of the cover at the time `t`**, in turns: from the half-plane with the tip at `0` to the half-plane with the root at `0`. -/
def Et (r : Radial) (t : ℝ≥0) : SphereMap := fun y =>
  if y = pole then pole else pt ((N72_3Fin.Lap.em r.W t (value y) - r.W 0) / fullTurn)

/-- `t` is the first time at which the lifted path is on the line at or beyond the level `s`. -/
def Lan (r : Radial) (s : ℝ) (t : ℝ≥0) : Prop :=
  (∃ y : ℝ, y ≤ s ∧ cv r t = y) ∧ ∀ t' < t, ∀ y : ℝ, cv r t' = y → s < y

/-- The pair after the time `t`. -/
def aft (p : ConeProfile) (u : DiskPair) (t : ℝ≥0) : DiskPair :=
  (u.1.rest t, u.1.rechart (p.circular.strength p.K) (chi p.K) (-p.b) t u.2)

/-- The strip about the tip up to the mark at `x` and its copy at `x - 1`. -/
def Strip (x : ℝ) : Set Sph := {z | ∃ ζ : ℂ, z = pt ζ ∧ 0 ≤ ζ.im ∧ ζ.re ∈ Ioo (x - 1) x}

/-- **The two sides of the tip at a landing**; `x` is the gap of the mark, in turns. `tip`: the tip is seen once. `once`: the last new point of the line is visited once. -/
structure Flank (r : Radial) (t : ℝ≥0) (x : ℝ) : Prop where
  gap : x ∈ Ioo (0 : ℝ) 1
  inj : InjOn (Et r t) (Strip x)
  tip : ∀ ζ : ℂ, 0 ≤ ζ.im → Et r t (pt ζ) = Et r t (pt 0) → ζ = 0
  once : (∀ (t' : ℝ≥0) (y : ℝ), cv r t' = y → (cv r t).re ≤ y) → ∀ t' > t, cv r t' ≠ cv r t
  line : ∃ ν : ℝ → ℝ, StrictMonoOn ν (Ioc (x - 1) 0) ∧ ∀ θ ∈ Ioc (x - 1) 0, Et r t (realPt θ) = realPt (ν θ) ∧ ν θ ∈ Ioo (-1 : ℝ) 0

/-- **The start of a pair as a bare sample**, in the chart `m`, which has size at most `δ` and sees all points up to `ρ`. The point `0` is the tip, `κ` the size of the part of the
half-plane which is used. -/
structure Start (p : ConeProfile) (δ ρ : ℝ) (u : DiskPair) (g : HField) (m : SphereMap) (e : ℂ → ℝ) (V : Window) (O : Region) (κ : ℝ) : Prop where
  ext : Extended m half (m '' half)
  inj : InjOn m (closure half)
  sub : m '' half ⊆ half
  small : m '' closure half ⊆ pt '' Metric.ball 0 δ
  zero : m (pt 0) = pt 0
  pos : 0 < κ
  real : ∃ μ : ℝ → ℝ, StrictMonoOn μ (Icc (-κ) κ) ∧ ∀ y ∈ Icc (-κ) κ, m (realPt y) = realPt (μ y)
  near : ∀ z ∈ closure half, ∀ c : ℂ, ‖c‖ < ρ → m z = pt c → ∃ ζ : ℂ, z = pt ζ ∧ ‖ζ‖ < κ
  onto : ∀ c : ℂ, 0 ≤ c.im → ‖c‖ < ρ → pt c ∈ m '' closure half
  upper : (bp p.K g).trace ⊆ closure half
  neg : ∀ ε > 0, ∃ v ∈ Ioo (0 : ℝ) ε, ∃ y < 0, (bp p.K g).run v = realPt y
  path : ∀ t : ℝ≥0, 0 < t → (∀ s ≤ t, ‖cv u.1 s‖ < ρ) → ∃ α : ℝ≥0 → ℝ, ContinuousOn α (Icc 0 t) ∧ StrictMonoOn α (Icc 0 t) ∧ α 0 = 0 ∧ α t < 1 ∧
    ∀ s ∈ Icc 0 t, m ((bp p.K g).run (α s)) = pt (cv u.1 s)
  turn : Lift H (localCoord (m ∘ exchange)) e
  flat : ∀ y ∈ Ioo (-κ) 0, Tendsto e (𝓝[H] ((-y⁻¹ : ℝ) : ℂ)) (𝓝 0)
  opn : IsOpen O
  win : onSphere V = O ∩ half
  here : ∀ y ∈ Ioo (-κ) 0, realPt (-y⁻¹) ∈ O
  field : restrictField V (centeredOut (dual p.K) g) = restrictField V (rootField p (u.1.W 0) u.2 (localCoord (m ∘ exchange)) e)

/-- There is such a chart, with a sample in `𝒢`. -/
def Starts (p : ConeProfile) (𝒢 : Set HField) (δ ρ : ℝ) (u : DiskPair) : Prop :=
  ∃ g ∈ 𝒢, ∃ m e V O κ, Start p δ ρ u g m e V O κ

/-- `𝒜` is seen almost surely for each driver `w` and each mark at a distance `≥ δ` from it. -/
def Usual (p : ConeProfile) (δ : ℝ) (𝒜 : Set DiskPair) : Prop :=
  ∀ w : ℝ, ∀ x ∈ Icc δ (2 * π - δ), ∀ᵐ u ∂diskK p.K (-p.b) p.C (.one w (w + x) p.c), u ∈ 𝒜

/-! ### The parts -/

/-- **The sides of the tip at the landings after the collision.** The mark `V 0` has the gap `oneGap`. Only above the critical weight: at `p.c = crit p.K` the last landing on the line,
at the foot, can be exactly at the mark (`N72_5Fin.land_law`); then the whole circle has been visited and the gap is `2π`. -/
def FlankStep : Prop := ∀ p, Fit p → crit p.K < p.c → ∀ᵐ x ∂markedLaw p, x.1.fullFusion (markedWord p) (T p x.1) → Continuous (fut p x).1.oneGap ∧
  ∀ s ∈ Ioo (-1 : ℝ) 0, ∀ t, Lan (fut p x).1 s t → Flank (fut p x).1 t ((fut p x).1.oneGap t / fullTurn)

/-- **The start of a pair with one mark away from the driver.** -/
def StartStep : Prop := ∀ p, Fit p → ∀ 𝒢 : Set HField, (∀ᵐ g ∂(Word.bare).field p.K, g ∈ 𝒢) → ∀ δ > 0, ∃ ρ > 0, ∃ 𝒜 : Set DiskPair,
  MeasurableSet 𝒜 ∧ Usual p δ 𝒜 ∧ ∀ u ∈ 𝒜, Starts p 𝒢 δ ρ u

/-- **The strong Markov property at the landings.** -/
def MarkovStep : Prop := ∀ p, Fit p → ∀ δ > 0, ∀ 𝒜 : Set DiskPair, MeasurableSet 𝒜 → Usual p δ 𝒜 →
  ∀ᵐ x ∂markedLaw p, x.1.fullFusion (markedWord p) (T p x.1) → ∀ s : ℚ, (s : ℝ) ∈ Ioo (-1 : ℝ) 0 → ∀ t, Lan (fut p x).1 s t →
    (fut p x).1.oneGap t ∈ Icc δ (2 * π - δ) → Sees (· ∈ 𝒜) (aft p (fut p x) t)

/-- **From the starts at the landings to the picture at the foot** (not random). -/
def GlueStep : Prop := ∀ p, Fit p → ∀ (𝒢 : Set HField) (x : DiskPair), N72_3Fin.Good p x.1 → ∀ d : ConeCollision, Fut p (fut p x) d →
  Continuous (fut p x).1.oneGap →
  (∀ s ∈ Ioo (-1 : ℝ) 0, ∀ t, Lan (fut p x).1 s t → Flank (fut p x).1 t ((fut p x).1.oneGap t / fullTurn)) →
  (∀ n : ℕ, ∃ ρ > 0, ∀ s : ℚ, (s : ℝ) ∈ Ioo (-1 : ℝ) 0 → ∀ t, Lan (fut p x).1 s t →
    (fut p x).1.oneGap t ∈ Icc (1 / ((n : ℝ) + 1)) (2 * π - 1 / ((n : ℝ) + 1)) → Starts p 𝒢 (1 / ((n : ℝ) + 1)) ρ (aft p (fut p x) t)) →
  ∀ N ∈ 𝓝 (realPt d.foot), ∃ g ∈ 𝒢, ∃ (φ : SphereMap) (e : ℂ → ℝ) (V : Window) (O : Region) (q v₀ v₁ σ₀ σ₁ : ℝ),
    Spot p ((fut p x).1.W 0) d g φ e V O q v₀ v₁ σ₀ σ₁ ∧ φ '' closure half ⊆ N

/-- **`SpotStep` at the critical weight.** -/
def SpotCrit : Prop := ∀ p, Fit p → p.c = crit p.K → ∀ 𝒢 : Set HField, (∀ᵐ g ∂(Word.bare).field p.K, g ∈ 𝒢) →
  ∀ᵐ x ∂markedLaw p, x.1.fullFusion (markedWord p) (T p x.1) → ∀ d : ConeCollision, Fut p (fut p x) d → ∀ N ∈ 𝓝 (realPt d.foot),
    ∃ g ∈ 𝒢, ∃ (φ : SphereMap) (e : ℂ → ℝ) (V : Window) (O : Region) (q v₀ v₁ σ₀ σ₁ : ℝ),
      Spot p (x.1.W (T p x.1)) d g φ e V O q v₀ v₁ σ₀ σ₁ ∧ φ '' closure half ⊆ N

end IGBlueprint.Lib.N72_7Fin.Fnr
