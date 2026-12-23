import IGBlueprint.S42OccupiedData
import IGBlueprint.Lib.N40_4FinDefs

/-!
# Node 42.4: strict words through all occupied disks: the statement and its steps

`Stm42_4` is the statement of node 42.4 in the wording of the shared repository. The only difference below it is `HeldRay.change`,
which reads the radial path from `jointDisk` there; `run`, `dense` (`Lib/N40_2RepDefs.lean`) and `line` (`Lib/N40_4FinDefs.lean`) are the
copies with this text.

`gchord K g` is the chord of the statement in the half-plane, for the field `g` of a gap. The steps; each of them stands alone:
* `InStep`: in every gap, the lines of the offered plans run on the chord.
* `OutStep`: in every gap, the points of the chord are limits of points of the lines of the offered plans.
* `LawStep`: an almost sure property of the field with the plain heights holds for the field of every gap.
* `ChordStep`: the chord is in the closed half-plane, its inner points are dense, and for `8 ≤ K` it has all inner points.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N42_4Fin

export IGBlueprint (strictRanges strictPhysical)

open IGBlueprint
open IGBlueprint.StrictPlan (run)
open IGBlueprint.PlaneDictionary (dense)
open IGBlueprint.StrictPlan (line)
open IGBlueprint.Lib.N40_4Fin (walls)

/-! ### The statement -/

/-- The shared statement of node 42.4. -/
def Stm42_4 : Prop :=
  ∀ (K : ℝ) (p : Seed) (D : PlaneDictionary), p.sector K → dense D p rationalAngles →
    ∀ᵐ x ∂wpField p.r,
      let h := sectorField p x
      let R := gapRanges K p h
      strictRanges D p h = R ∧ strictPhysical D p h = expPacked '' R ∧
      (8 ≤ K → R = packedSector p (sectorWalls p h))

/-! ### The steps -/

/-- The chord of a gap, in the half-plane. -/
def gchord (K : ℝ) (g : HField) : Curve :=
  (graphPath K (criticalPair K) (signedIn (dual K) (shift g (π * chi (dual K))))).map exchange

/-- **The lines run on the chords.** -/
def InStep : Prop := ∀ (K : ℝ) (p : Seed) (D : PlaneDictionary), p.sector K → dense D p rationalAngles →
  ∀ᵐ x ∂wpField p.r, ∀ l : Lens, l.occupied p (walls p x) → l.scaled → ∀ u, D.offers rationalAngles u →
    ∀ s : ℚ, ∀ w ∈ H, l.liftMap w = (line u p (sectorField p x)).pos s →
      pt w ∈ (gchord K (l.field p 0 (sectorField p x))).trace

/-- **The lines exhaust the chords.** -/
def OutStep : Prop := ∀ (K : ℝ) (p : Seed) (D : PlaneDictionary), p.sector K → dense D p rationalAngles →
  ∀ᵐ x ∂wpField p.r, ∀ l : Lens, l.occupied p (walls p x) → l.scaled →
    ∀ w ∈ H, pt w ∈ (gchord K (l.field p 0 (sectorField p x))).trace → ∀ ε > 0,
      ∃ u, D.offers rationalAngles u ∧ ∃ s : ℚ, ‖l.liftMap w - (line u p (sectorField p x)).pos s‖ < ε

/-- **The fields of all gaps at once.** -/
def LawStep : Prop := ∀ (K : ℝ) (p : Seed) (Φ : HField → Prop), p.sector K → (∀ᵐ g ∂(gapHeights p.q).law, Φ g) →
  ∀ᵐ x ∂wpField p.r, ∀ l : Lens, l.occupied p (walls p x) → l.scaled → Φ (l.field p 0 (sectorField p x))

/-- What the assembly uses about the chord of one field. -/
structure ChordOK (K : ℝ) (q : Curve) : Prop where
  half : q.trace ⊆ closure half
  dense : q.trace ⊆ closure (q.trace ∩ pt '' H)
  full : 8 ≤ K → ∀ w ∈ H, pt w ∈ q.trace

/-- **The chord.** -/
def ChordStep : Prop := ∀ K : ℝ, 4 < K → ∀ᵐ g ∂(gapHeights (dual K)).law, ChordOK K (gchord K g)

end IGBlueprint.Lib.N42_4Fin
