import IGBlueprint.Lib.N72_7FinFkrDefs
import IGBlueprint.Lib.N72_8FinRayDefs

/-!
# Node 72.8: the stages at the foot and at its copy, at the critical weight. Texts

* `StgS`: a stage which comes at an inner time to the point `y` of its right line, with a chart `f` of a half disc at `y` only (`Ftr.Stg` asks for a chart of the whole half-plane).
* `ArrivesL`: the mirror image of `Fot.Arrives`: a program reaches the line below `-m` first at `q`.
* **`BackTurn`** (one program; no path, no cone): on the line below `-m` the program has the reading `-2`, so its last strand ends at `q`. Seen from the target `-m` the weight there is
  `k - 4`: a strand of the program with this target comes to `q` at an inner time.
* `Rode`: what such a stage gives in the plane of the banks.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology Metric
open scoped NNReal ENNReal Real

namespace IGBlueprint.Lib.N72_8Fin.Fsc

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N72_7Fin.Fot (up cu)
open Goi (plane)

/-- **The stage `Z` comes at the time `r₁` to the point `y`** of the right line, where its word has the weight `k - 4`. The chart `f` of a half disc at `y`, with the diagonal turn `η`,
goes to the plane of the field `h`; it is real and increasing on the line and takes `y` to `q`. Before `r₁` the image of the path is on the end of `P`. -/
structure StgS (k θ : ℝ) (h : HField) (w : Word) (Z : Stage) (G : HField) (f : ℂ → ℂ) (η : ℂ → ℝ) (y q ρ r₁ : ℝ) (P : Curve) : Prop where
  simple : Z.path.Simple
  sub : Z.path.trace ⊆ closure half
  time : r₁ ∈ Ioo (0 : ℝ) 1
  tip : Z.path.run r₁ = realPt y
  rad : 0 < ρ
  pos : ρ < y
  read : ∀ v ∈ Icc (y - ρ) (y + ρ), w.cum .right |v| = k - 4
  cont : ContinuousOn f {z | 0 ≤ z.im ∧ ‖z - y‖ ≤ ρ}
  inj : InjOn f {z | 0 ≤ z.im ∧ ‖z - y‖ ≤ ρ}
  hol : DifferentiableOn ℂ f (H ∩ ball (y : ℂ) ρ)
  lift : Lift (H ∩ ball (y : ℂ) ρ) f η
  up : ∀ z ∈ H, ‖z - y‖ ≤ ρ → f z ∈ H
  fld : ∀ U : Window, points U ⊆ H ∩ ball (y : ℂ) ρ → restrictField U G = coordField U f η (chi k) (shift h (θ * chi k))
  real : ∀ v ∈ Icc (y - ρ) (y + ρ), ∃ u : ℝ, f (v : ℂ) = u
  mono : ∀ v ∈ Icc (y - ρ) (y + ρ), ∀ v' ∈ Icc (y - ρ) (y + ρ), v < v' → (f (v : ℂ)).re < (f (v' : ℂ)).re
  at_ : f (y : ℂ) = q
  tail : ∀ r' ∈ Ico (0 : ℝ) 1, ∀ᶠ r in 𝓝[<] r₁, pt (f (value (Z.path.run r))) ∈ P.run '' Icc r' 1

/-- The program `u`, then `θ`, reaches the line below `-m` first at `q`, after the end of `u`. -/
def ArrivesL (k : ℝ) (b : Steps) (u : BoundaryPlan) (θ : ℝ) (s : Side) (h : HField) (m c q : ℝ) : Prop :=
  let L := cu k b (up u θ s) h
  L.Simple ∧ L.finish = pole ∧ q < -m ∧ L.run c = realPt q ∧ (∃ c₀ ∈ Ico (0 : ℝ) c, L.part 0 c₀ = cu k b u h) ∧ c < 1 ∧
    ∀ t ∈ Ico (0 : ℝ) c, L.run t ≠ pole ∧ ∀ y : ℝ, L.run t = realPt y → -m < y

/-- **The change of the target at a wall of the weight `-2`**: a strand of the same program, seen from the target `-m`, comes to `q` at an inner time, where its weight is `k - 4`. The strand
lies in any given full set. Seen from the new target the readings beyond `-m`
are at least `3 k / 2 - 6`. So the program is permitted for `2 < k`; for `8 / 3 < k`, that is `K < 6`, they are above `-2`. -/
def BackTurn : Prop := ∀ (k : ℝ) (b : Steps) (u : BoundaryPlan) (θ : ℝ) (s : Side) (m : ℝ), flowing k → 8 / 3 < k → b.valid → (up u θ s).valid → b.permits k (up u θ s) →
  (∀ i ∈ u, θ - π < i.θ) → 0 < m → (∀ y : ℝ, y ≤ -m → y ∉ b.changes ∧ b.reading k θ .left y = -2) →
  ∀ E : Set (Word × (Stage × HField)), MeasurableSet E → (∀ w : Word, w.ready → ∀ᵐ q ∂coupled k w, (w, q) ∈ E) →
    ∀ᵐ h ∂b.law, ∀ c q : ℝ, ArrivesL k b u θ s h m c q →
      ∃ w Z G f η y ρ r₁, (w, (Z, G)) ∈ E ∧ StgS k θ h w Z G f η y q ρ r₁ ((cu k b (up u θ s) h).part 0 c)

/-- **The stage in the plane of the banks.** The base goes to the piece `u` of the line of the chart `Φ` near `y₀`, in increasing order. -/
structure Rode (p : ConeProfile) (x : DiskPair) (Φ : SphereMap) (θ y₀ ε : ℝ) (X : Curve) (t : ℝ) (w : Word) (Z : Stage) (g : HField) (R : Receiver) (W : Window) (l : ℝ)
    (σ u : ℝ → ℝ) : Prop where
  side : R.s = .right
  rad : 0 < R.radius
  read : OpenReading w R.s R.base (dual p.K - 4)
  cont : ContinuousOn R.F R.rim
  inj : InjOn R.F R.rim
  diff : DifferentiableOn ℂ (localCoord R.F) (points R.cap)
  lift : Lift (points R.cap) (localCoord R.F) R.arg
  up : points W ⊆ H
  proj : InjOn (localCoord coneProjection) (points W)
  fld : R.transports (dual p.K) θ (plane p x W) ⟨w, fun _ => 0, g, Z⟩
  time : 0 < l ∧ l < t
  clk : ContinuousOn σ (Icc l t)
  mono : StrictMonoOn σ (Icc l t)
  maps : MapsTo σ (Icc l t) (Ioo 0 1)
  at_ : Z.path.run (σ t) = realPt R.center
  run : ∀ v ∈ Icc l t, Z.path.run (σ v) ∈ R.rim ∧ R.F (Z.path.run (σ v)) = X.run v
  uc : ContinuousOn u R.base
  um : StrictMonoOn u R.base
  u0 : u R.center = y₀
  ui : MapsTo u R.base (Ioo (y₀ - ε) (y₀ + ε))
  line : ∀ v ∈ R.base, R.F (realPt v) = Φ (realPt (u v))

end IGBlueprint.Lib.N72_8Fin.Fsc
