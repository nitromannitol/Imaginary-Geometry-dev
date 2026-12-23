import IGBlueprint.Lib.N19_3Fin

/-!
# Node 38.1: the steps

`Vis c δ k z`: the curve `c` visits `z` at `k` ordered times, and between two consecutive ones it goes to a distance at
least `δ` from `z`. `Many c k z`: this holds for some `δ > 0`, that is, `c` has at least `k` visits to `z`.
`Good ε B c`: the counts at the scale `ε`, relative to the boundary `B` of the domain of `c`.

* `CountStep`: `Many c k z ↔ k ≤ c.visits z` (deterministic).
* `ChartStep`: the visits are the same in a chart (deterministic).
* `SingleStep`: a fixed boundary point has a single visit, also at a mark (19.1 in the form `LawStep`, 15.1).
* `CutStep`: the refinement at the cut point `-1`: from level `m` to level `m + 1`.
* `GoodStep`: all counts at the scale `ε` in the half-plane (induction on the level).
* `DenseStep`: the double points are dense on both shores (15.1: no simple arc).
* `TripleStep`: there is an interior point with three visits.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology

namespace IGBlueprint.Lib.N38_1Fin

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N17_2Moves (Moves)
open IGBlueprint.Lib.N19_3Fin (Nice)

attribute [-instance] curveTopology

/-- `k` ordered visits of `z`, separated by moves to a distance `δ`. -/
def vis (f : RawCurve) (δ : ℝ) (k : ℕ) (z : Sph) : Prop :=
  ∃ t : ℕ → unitInterval, Monotone t ∧ (∀ i, i < k → f (t (2 * i)) = z) ∧
    ∀ i, i + 1 < k → δ ≤ sdist z (f (t (2 * i + 1)))

def Vis (c : Curve) (δ : ℝ) (k : ℕ) (z : Sph) : Prop := vis c.rep δ k z

/-- At least `k` visits. -/
def Many (c : Curve) (k : ℕ) (z : Sph) : Prop := ∃ δ > 0, Vis c δ k z

/-- The counts of visits at the scale `ε`, relative to the boundary `B`. -/
structure Good (ε : ℝ) (B : Set Sph) (c : Curve) : Prop where
  edge : ∀ z ∈ B, ¬ Vis c ε 3 z
  edgeFin : {z | z ∈ B ∧ Vis c ε 2 z}.Finite
  all : ∀ z, ¬ Vis c ε 4 z
  allFin : {z | Vis c ε 3 z}.Finite

/-- **The counts and the visits.** -/
def CountStep : Prop := ∀ c : Curve, c.start ≠ c.finish → ∀ (k : ℕ) (z : Sph), Many c k z ↔ (k : ℕ∞) ≤ c.visits z

/-- **The counts in a chart.** -/
def ChartStep : Prop := ∀ (f : SphereMap) (c : Curve), ContinuousOn f (closure half) → InjOn f (closure half) →
  c.trace ⊆ closure half → ∀ z ∈ closure half, ∀ k, Many (c.map f) k (f z) ↔ Many c k z

/-- **A fixed boundary point has a single visit.** -/
def SingleStep : Prop := ∀ K, 8 ≤ K → ∀ w : Word, w.filling K → w.nonneg → ∀ z ∈ frontier half,
  ∀ᵐ c ∂chordal K w, ¬ Many c 2 z

/-- The refinement has reached the level `m`. -/
def Level (K ε : ℝ) (m : ℕ) : Prop := ∀ w : Word, w.filling K → w.nonneg → ∀ g, Nice g →
  ∀ᵐ c ∂inChart g (chordal K w), Moves c (ε / 32) m ∨ Good ε (g '' frontier half) c

/-- **The refinement at the cut point `-1`.** -/
def CutStep : Prop := SingleStep → ∀ K, 8 ≤ K → ∀ ε > 0, ∀ m, Level K ε m → ∀ w : Word, w.filling K → w.nonneg →
  ∀ g, Nice g → ε / 32 ≤ sdist (g (realPt (-1))) (g (pt 0)) → ε / 32 ≤ sdist (g (realPt (-1))) (g pole) →
    ∀ᵐ c ∂inChart g (chordal K w), Moves c (ε / 32) (m + 1) ∨ Good ε (g '' frontier half) c

/-- **The counts at every scale.** -/
def GoodStep : Prop := CutStep → SingleStep → ∀ K, 8 ≤ K → ∀ w : Word, w.filling K → w.nonneg → ∀ ε > 0,
  ∀ᵐ c ∂chordal K w, Good ε (frontier half) c

/-- **The double points are dense on both shores.** -/
def DenseStep : Prop := ∀ K, 8 ≤ K → ∀ w : Word, w.filling K → ∀ᵐ c ∂chordal K w, ∀ s : Side,
  s.physicalRay ⊆ closure ({z | Many c 2 z} ∩ s.physicalRay)

/-- **A triple point.** -/
def TripleStep : Prop := DenseStep → ∀ K, 8 ≤ K → ∀ w : Word, w.filling K → w.nonneg →
  ∀ᵐ c ∂chordal K w, ∃ z ∈ half, Many c 3 z

end IGBlueprint.Lib.N38_1Fin
