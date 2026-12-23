import IGBlueprint.S46Strip
import IGBlueprint.S42Occupied

/-! # Words of the band order of node 46.1, shared by its pieces -/

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

noncomputable section

namespace IGBlueprint.Lib.N46_1

open IGBlueprint

/-- The lens of the occupied strip of a field. -/
def stripLens (p : Seed) (h : PlaneField) : Lens := occupiedStrip p (sectorWalls p h)

/-- The chord in the half plane of the lens chart. -/
def chartChord (K : ℝ) (p : Seed) (h : PlaneField) : Curve :=
  graphPath K (criticalPair K)
    (signedIn (dual K) (shift ((stripLens p h).field p 0 h) (π * chi (dual K))))

/-- The two arms from `u`, in the packed strip. -/
def armsTrace (p : Seed) (h : PlaneField) (u : ℂ) : Set Sph :=
  (regularArms p h u).1.packedArc.trace ∪ (regularArms p h u).2.packedArc.trace

/-- The chart arm `L` is the arm `a` up to the time `T`, at which `a` first meets the walls, on the wall `w`. -/
def ChartSide (F : SphereMap) (p : Seed) (d : Walls) (a : OffRay) (w : Passage) (L : Curve) (T : ℝ) : Prop :=
  0 < T ∧ F '' L.trace = packed '' (a.u '' Icc 0 T) ∧ F L.finish = packed (a.u T) ∧
    (∀ t ∈ Ico 0 T, a.u t ∈ sectorInterior p d) ∧ a.u T ∈ w.pos '' w.I

/-- From its first contact with the walls on, if that is on the wall `w`, the arm `a` runs forward along `w`. -/
def WallFrom (p : Seed) (d : Walls) (a : OffRay) (w : Passage) : Prop :=
  ∀ T : ℝ, 0 < T → (∀ t ∈ Ico 0 T, a.u t ∈ sectorInterior p d) → a.u T ∈ w.pos '' w.I →
    ∃ σ : ℝ → ℝ, MonotoneOn σ (Ici T) ∧ Tendsto σ atTop atTop ∧ ∀ t ≥ T, σ t ∈ w.I ∧ a.u t = w.pos (σ t)

end IGBlueprint.Lib.N46_1
