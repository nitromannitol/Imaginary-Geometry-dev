import IGBlueprint.S56CircleData
import IGBlueprint.Lib.N55_1FinDefs
import IGBlueprint.Lib.N38_6FinDefs

/-!
# Node 56.1: high-variance original-circle spectrum: the steps

The only open input is the first clause of 46.3 (`Inw`). 46.1 is not used; of 55.1 only its proved steps are used.

`Dk r`: at a collision of the force with the driver (`Col`) the disk path is at no point of the original circle which it visits twice, and it
visits only countably many points of the original circle twice. `Pl e`: the statement on the plane ray which gives `Dk` for the reciprocal path.

The steps; each of them stands alone:
* `BandStep`: the projected strip path visits the walls at most twice, no point more than three times, countably many points three times.
* `ColStep` (deterministic): at a collision time the ray is on the projected walls.
* `PlaneStep`: from these two to the law of the plane ray.
* `InStep` (deterministic): from the ray to its reciprocal path at the cut `0`.
* `GapStep`: `Dk` for almost every initial gap. `StartStep`: arbitrarily early restarts with `Dk` from every initial gap.
* `BackStep` (deterministic): `Dk` passes from early restarts to the whole path.
* `MirStep`: 38.3 for both sided starts.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N56_1Fin

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N55_1Fin (Wl wa wc Pj)
open IGBlueprint.Lib.N38_6Fin (Vis VisP)
open IGBlueprint.Lib.N23_1Fin (AllGen)

/-- The statement of node 56.1. -/
def Shared56_1 : Prop := ∀ K ρ μ : ℝ, 8 ≤ K → crit K < ρ → highCircle K ρ μ

/-- **The open input**: the first clause of 46.3. -/
def Inw : Prop := ∀ (K : ℝ) (p : Seed), 8 ≤ K → p.sector K → inwardGraph K p (highStrip K p)

/-- A collision of the force with the driver. It does not depend on the turn in which the force is counted. -/
def Col (r : Radial) (t : ℝ≥0) : Prop := cis (r.V 0 t) = cis (r.W t)

/-- **The disk statement.** -/
structure Dk (r : Radial) : Prop where
  col : ∀ t, Col r t → r.tip t ∈ circle → r.tip t ≠ cis (r.W 0) → ¬ Vis r.W 2 (r.tip t)
  cnt : {z ∈ circle | z ≠ cis (r.W 0) ∧ Vis r.W 2 z}.Countable

/-- **The plane statement.** -/
structure Pl (e : PlaneRay) : Prop where
  max : planeMultiplicity e 3
  col : ∀ t, e.X t = 0 ∨ e.X t = fullTurn → e.path.visits (pt (e.η t)) ≤ 2
  cnt : {z : ℂ | z ≠ 0 ∧ 3 ≤ e.path.visits (pt z)}.Countable

/-- The counts of the projected strip path `Y`. -/
structure Bk (a c : Passage) (Y : Curve) : Prop where
  max : Y.maxVisits (({pt 0, pole} : Region)ᶜ) 3
  wal : ∀ u ∈ Wl a c, Y.visits (pt (Complex.exp u)) ≤ 2
  cnt : {z : ℂ | z ≠ 0 ∧ 3 ≤ Y.visits (pt z)}.Countable

/-- What 38.3 gives at a sided start. -/
def First (K ρ : ℝ) (r : Radial) : Prop :=
  (avoid K ≤ ρ → r.firstCircle true = ∅) ∧ (ρ < avoid K → dimH (r.firstCircle true) = ENNReal.ofReal (forcedDim K ρ)) ∧
    hasArc (r.firstCircle false) ∧ ∃ z ∈ r.firstCircle false, 2 ≤ r.path.visits (pt z)

/-! ### The steps -/

/-- **Step 1.** -/
def BandStep : Prop := ∀ (K : ℝ) (p : Seed), 8 ≤ K → p.sector K → period p.q / 2 < p.r → conicalTraceLaw K p (conicalPath K p) →
  (∃ ρ, crit K < ρ ∧ p.r = (ρ + 2) * lam K) → ∀ᵐ x ∂wpField p.r, Bk (wa p x.rep) (wc p x.rep) (Pj K p x.rep)

/-- **Step 2.** -/
def ColStep : Prop := ∀ (a c : Passage) (Y : Curve) (e : PlaneRay), N48_4Fin.Str a c → Y.trace ⊆ pt '' N29_5Fin.Adm a.pos c.pos →
  e.marksInward Y → ∀ s, e.X s = 0 ∨ e.X s = fullTurn → ∃ u ∈ Wl a c, (e.η s)⁻¹ = Complex.exp u

/-- **Step 3.** -/
def PlaneStep : Prop := BandStep → ColStep → Inw → ∀ K ρ μ : ℝ, 8 ≤ K → crit K < ρ → ∀ᵐ e ∂wpLaw K ρ μ, Pl e

/-- **Step 4.** -/
def InStep : Prop := ∀ e : PlaneRay, e.generated → Tendsto e.η atTop (Bornology.cobounded ℂ) → (∀ t, e.η t ≠ 0) → Pl e → Dk (e.inward 0)

/-- **Step 5.** -/
def GapStep : Prop := ∀ q ρ μ : ℝ, 0 < q → -2 < ρ → (∀ᵐ a ∂wpLaw q ρ μ, Dk (a.inward 0)) →
  ∀ᵐ x ∂volume.restrict (Ioo 0 (2 * π)), ∀ w, ∀ᵐ r ∂OneRadial q ρ (-μ) w x, Dk r

/-- **Step 6.** -/
def StartStep : Prop := ∀ q ρ μ : ℝ, 0 < q → -2 < ρ → (∀ᵐ x ∂volume.restrict (Ioo 0 (2 * π)), ∀ w, ∀ᵐ r ∂OneRadial q ρ μ w x, Dk r) →
  ∀ w, ∀ x ∈ Icc 0 (2 * π), ∀ᵐ r ∂OneRadial q ρ μ w x, ∀ ε > 0, ∃ τ < ε, Dk (r.rest τ)

/-- **Step 7.** -/
def BackStep : Prop := ∀ r : Radial, AllGen r.W → (∀ ε > 0, ∃ τ < ε, Dk (r.rest τ)) → Dk r

/-- **Step 8.** -/
def MirStep : Prop := ∀ K ρ μ w v : ℝ, 8 ≤ K → crit K < ρ → sidedStart v → ∀ᵐ r ∂OneRadial K ρ μ w v, First K ρ r

end IGBlueprint.Lib.N56_1Fin
