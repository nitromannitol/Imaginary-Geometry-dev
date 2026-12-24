import IGBlueprint.S74ReversalData
import IGBlueprint.Lib.N53_5Fin
import IGBlueprint.Lib.N74_0Fin

/-!
# Node 74.3: reversal from the two source banks: the statement and its steps

`Statement` is the frozen statement; the text and the definitions below it are the same on the shared main. Of the listed inputs only two
are needed: the law of the projection in 53.5 (`N53_5Fin.Shared53_5`, second clause) and 74.0. Nodes 46.1 and 74.2 are not used, and the
hypothesis of the second clause of the statement is not used either (74.0 gives the reversal of one ray for every force above `-2`).

The path in the occupied strip is projected to the plane; `prs p x` are the two projected walls. `Low K x ν`, `High K x ν` say that `ν` is the
law of the projected path between the walls with the projections `x`: independent critical chords in the lenses between two lifts, joined
in the order of the walls (`K < 8`), or one critical chord in the one lens (`8 ≤ K`). The steps, each of which stands alone:

* `ChordStep`: the critical chord is reversible.
* `PairStep`: the pair of projected walls is invariant under inversion with reversal and exchange (from 74.0).
* `KerStep`: given the walls, the projected path has the law `Low` or `High`.
* `UniqStep`: the two projected walls determine this law.
* `SymStep`: the half turn of the logarithmic plane, with reversal, keeps this property.
* `ConjStep`: conjugation changes the sign of the drift.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped Real

namespace IGBlueprint.Lib.N74_3Fin

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N48_4Fin (Str Run strip)
open IGBlueprint.Lib.N77_1Fin (curveAt)
open IGBlueprint.Lib.N40_4Fin (walls)
open IGBlueprint.Lib.N77_2Fin (E)

/-- **The statement of node 74.3.** -/
def Statement : Prop :=
  ∀ K ρ μ : ℝ, 4 < K ∧ K ≤ 8 →
    (0 ≤ ρ → ordinaryReverse K ρ μ) ∧
    (K < 8 → K/2-4 ≤ ρ → ρ < 0 →
      let r := (ρ+2)*lam K
      ordinaryReverse (dual K) (r/lam (dual K)-2)
        (Real.sqrt K * μ / Real.sqrt (dual K)) → ordinaryReverse K ρ μ)

/-- The critical chord. -/
abbrev crl (K : ℝ) : Measure Curve := chordal K (criticalPair K)

/-- The two projected walls. -/
def prs (p : Seed) (x : WPField p.r) : DirectedPair := (curveAt p (π/2) x.rep,curveAt p (3*π/2) x.rep)

/-- The projected path. -/
def prj (K : ℝ) (p : Seed) (x : WPField p.r) : Curve := (conicalPath K p x.rep).map expPacked

open Classical in
/-- A family of chords on `T`, extended by a constant. -/
def ext (T : Set Lens) (b : T → Curve) (l : Lens) : Curve := if h : l ∈ T then b ⟨l,h⟩ else default

/-- Independent critical chords. -/
abbrev fam (K : ℝ) (T : Set Lens) : Measure (T → Curve) := Measure.infinitePi fun _ : T => crl K

/-- `y` is the projection of a path through the lenses `T` along the chords `b`. -/
def Joins (a c : Passage) (T : Set Lens) (b : Lens → Curve) (y : Curve) : Prop := ∃ φ S, Run a c T b φ S ∧ y = (strip S).map expPacked

/-- The projection of the joined path. -/
def phys (a c : Passage) (T : Set Lens) (b : T → Curve) : Curve := Classical.epsilon (Joins a c T (ext T b))

/-- **The law between two walls below eight.** -/
def Low (K : ℝ) (x : DirectedPair) (ν : Measure Curve) : Prop :=
  ∃ (a c : Passage) (T : Set Lens), a.lifts x.1 ∧ c.lifts x.2 ∧ (∀ l ∈ T, l.scaled) ∧ AEMeasurable (phys a c T) (fam K T) ∧
    (∀ᵐ b ∂fam K T, ∃ y, Joins a c T (ext T b) y) ∧ ν = (fam K T).map (phys a c T)

/-- The projection of a chord in one lens. -/
def one (l : Lens) (b : Curve) : Curve := (b.map (l.chart ∘ exchange)).map expPacked

/-- **The law between two walls from eight on.** -/
def High (K : ℝ) (x : DirectedPair) (ν : Measure Curve) : Prop :=
  ∃ (a c : Passage) (l : Lens), a.lifts x.1 ∧ c.lifts x.2 ∧ Str a c ∧ l.incident a c ∧ l.scaled ∧ IsConnected (a.gapRegion c) ∧
    AEMeasurable (one l) (crl K) ∧ ν = (crl K).map (one l)

/-- Both regimes. -/
def Law (K : ℝ) (x : DirectedPair) (ν : Measure Curve) : Prop := (K < 8 → Low K x ν) ∧ (8 ≤ K → High K x ν)

/-! ### The steps -/

def ChordStep : Prop := ∀ K : ℝ, 4 < K → K ≤ 8 → (crl K).map E = crl K

def PairStep : Prop := IGBlueprint.Lib.N74_0Fin.Goal → ∀ (K : ℝ) (p : Seed), p.sector K →
  AEMeasurable (prs p) (wpField p.r) ∧ ((wpField p.r).map (prs p)).map swapReversed = (wpField p.r).map (prs p)

def KerStep : Prop := ∀ (K : ℝ) (p : Seed), p.sector K → AEMeasurable (prj K p) (wpField p.r) →
  ∃ κ, Given (wpField p.r) (walls p) (prj K p) κ ∧ ∀ᵐ x ∂wpField p.r, Law K (prs p x) (κ (walls p x))

def UniqStep : Prop := ∀ (K : ℝ) (x : DirectedPair) (ν ν' : Measure Curve), 4 < K → Law K x ν → Law K x ν' → ν = ν'

def SymStep : Prop := ∀ (K : ℝ) (x : DirectedPair) (ν : Measure Curve), 4 < K → K ≤ 8 → Law K x ν →
  Law K (swapReversed x) (ν.map invertedReverse)

def ConjStep : Prop := ∀ q ρ μ : ℝ, 0 < q → -2 < ρ → (wpTrace q ρ μ).map conjugateCurve = wpTrace q ρ (-μ)

/-- The projection is invariant under inversion with reversal. -/
def ProjStep : Prop := IGBlueprint.Lib.N74_0Fin.Goal → ∀ (K : ℝ) (p : Seed), p.sector K → K ≤ 8 → AEMeasurable (prj K p) (wpField p.r) →
  ((wpField p.r).map (prj K p)).map invertedReverse = (wpField p.r).map (prj K p)

end IGBlueprint.Lib.N74_3Fin
