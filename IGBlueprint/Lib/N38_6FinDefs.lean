import IGBlueprint.PlaneGrowth
import IGBlueprint.Lib.N23_1FinFlow

/-!
# Node 38.6: the steps and the assembly

The visits are counted by times of the two paths themselves: `Vis W k z` for the disk process with driver `W`, `VisP e k z`
for the plane ray. `Mul W m` is the disk statement for `M = m + 1`.

* `OccStep` (deterministic): the tip of a generated radial path is on the circle only for a null set of times.
* `FreshStep`: at a fixed cut the plane tip is a first visit (from `OccStep`, stationarity and Fubini).
* `AccessStep` (deterministic): a first visit has one access.
* `DiskCount`, `PlaneCount` (deterministic): the visits of the completed curves are visits of the paths.
* `InwardStep`: the disk statement for the reciprocal path of the stationary ray at the cut `0`.
* `GapStep`: the disk statement for almost every initial gap.
* `StartStep`: from every initial gap there are arbitrarily early times after which the disk statement holds.
* `BackStep` (deterministic): the disk statement passes from arbitrarily early later parts to the whole path.

No step uses 38.3 or 24.4.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real

namespace IGBlueprint.Lib.N38_6Fin

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N23_1Fin (AllGen)
open IGBlueprint.Lib.RadSew (shiftW)

/-- The disk process with driver `W` is at `z` at `k` different times. -/
def Vis (W : Angle) (k : ℕ) (z : ℂ) : Prop := ∃ t : Fin k → ℝ≥0, StrictMono t ∧ ∀ i, radialTip W (t i) = z

/-- The plane ray is at `z` at `k` different times. -/
def VisP (e : PlaneRay) (k : ℕ) (z : ℂ) : Prop := ∃ t : Fin k → ℝ, StrictMono t ∧ ∀ i, e.η (t i) = z

/-- The disk statement for the maximal number `m + 1` of interior visits. -/
structure Mul (W : Angle) (m : ℕ) : Prop where
  upper : ∀ z ∈ D, z ≠ 0 → ¬ Vis W (m + 2) z
  reach : ∃ z ∈ D, z ≠ 0 ∧ Vis W (m + 1) z
  rim : ∀ z ∈ circle, z ≠ cis (W 0) → ¬ Vis W (m + 1) z

/-- The plane statement for the maximal number `m + 1` of visits off the two ends. -/
structure MulP (e : PlaneRay) (m : ℕ) : Prop where
  upper : ∀ z, z ≠ 0 → ¬ VisP e (m + 2) z
  reach : ∃ z, z ≠ 0 ∧ VisP e (m + 1) z

/-- The frozen `diskMultiplicity`, written out. -/
def DiskMul (r : Radial) (M : ℕ) : Prop :=
  ((∀ x ∈ disc \ {pt 0}, r.path.visits x ≤ M) ∧ ∃ x ∈ disc \ {pt 0}, r.path.visits x = M) ∧
    ∀ z ∈ unitCircle, z ≠ cpt (r.W 0) → r.path.visits z ≤ (↑(M-1 : ℕ) : ℕ∞)

/-- The frozen `planeMultiplicity`, written out. -/
def PlaneMul (a : PlaneRay) (M : ℕ) : Prop :=
  (∀ x ∈ (({pt 0,pole} : Region)ᶜ), a.path.visits x ≤ M) ∧ ∃ x ∈ (({pt 0,pole} : Region)ᶜ), a.path.visits x = M

/-- **The tip is on the circle only for a null set of times.** -/
def OccStep : Prop := ∀ W : Angle, AllGen W → volume {t : ℝ | 0 ≤ t ∧ radialTip W t.toNNReal ∈ circle} = 0

/-- **At a fixed cut the tip is a first visit.** -/
def FreshStep : Prop := ∀ q ρ μ : ℝ, 0 < q → -2 < ρ → ∀ s, ∀ᵐ a ∂wpLaw q ρ μ, a.η s ≠ 0 ∧ a.η s ∉ a.η '' Iio s

/-- **A first visit has one access.** -/
def AccessStep : Prop := ∀ e : PlaneRay, e.generated → ∀ s, e.η s ≠ 0 → e.η s ∉ e.η '' Iio s →
  accesses (e.inv s) (pt (e.η s)) = {cpt (e.w s)}

/-- **The counts for the disk process.** -/
def DiskCount : Prop := ∀ r : Radial, AllGen r.W → Tendsto r.tip atTop (𝓝 0) → ∀ m, Mul r.W m → DiskMul r (m + 1)

/-- **The counts for the plane ray.** -/
def PlaneCount : Prop := ∀ e : PlaneRay, e.generated → Tendsto e.η atTop (Bornology.cobounded ℂ) → (∀ t, e.η t ≠ 0) →
  ∀ M, PlaneMul e M → ∃ m, M = m + 1 ∧ MulP e m

/-- **The disk statement at the cut `0` of the stationary ray.** -/
def InwardStep : Prop := ∀ (q ρ μ : ℝ) (m : ℕ), 0 < q → -2 < ρ → (∀ᵐ a ∂wpLaw q ρ μ, MulP a m) →
  ∀ᵐ a ∂wpLaw q ρ μ, Mul (a.inward 0).W m

/-- **The disk statement for almost every initial gap.** -/
def GapStep : Prop := ∀ (q ρ μ : ℝ) (m : ℕ), 0 < q → -2 < ρ → (∀ᵐ a ∂wpLaw q ρ μ, Mul (a.inward 0).W m) →
  ∀ᵐ x ∂volume.restrict (Ioo 0 (2 * π)), ∀ w, ∀ᵐ r ∂OneRadial q ρ (-μ) w x, Mul r.W m

/-- **Early restarts from a good gap.** -/
def StartStep : Prop := ∀ (q ρ μ : ℝ) (m : ℕ), 0 < q → -2 < ρ →
  (∀ᵐ x ∂volume.restrict (Ioo 0 (2 * π)), ∀ w, ∀ᵐ r ∂OneRadial q ρ μ w x, Mul r.W m) →
  ∀ w, ∀ x ∈ Icc 0 (2 * π), ∀ᵐ r ∂OneRadial q ρ μ w x, ∀ ε > 0, ∃ τ < ε, Mul (shiftW r.W τ) m

/-- **From later parts to the whole path.** -/
def BackStep : Prop := ∀ W : Angle, AllGen W → ∀ m, (∀ ε > 0, ∃ τ < ε, Mul (shiftW W τ) m) → Mul W m

end IGBlueprint.Lib.N38_6Fin
