import IGBlueprintAudit.IV1_16_19.Defs.IGBlueprint.S46DualData
import IGBlueprintAudit.IV1_16_19.Defs.IGBlueprint.S36JordanData
import IGBlueprintAudit.IV1_16_19.Defs.IGBlueprint.S42OccupiedData
import IGBlueprintAudit.IV1_16_19.Defs.IGBlueprint.HighSlit

/-! Copies from `IGBlueprint/LowConcat.lean`: the declarations which the statement uses. -/

set_option autoImplicit false

section

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint

def Curve.onLog (X : Curve) := packed ⁻¹' X.trace

def sectorFrontiers (p : Seed) (d : Walls) (X : Curve) :=
  let b := wallLines p d
  let A := X.onLog
  X.start = pt 1 ∧ X.finish = pt (-1) ∧
  X.openTrace ⊆ range packed ∧ X.trace ⊆ packedSector p d ∧
  IsComp Aᶜ b.1.below ∧ IsComp Aᶜ b.2.above ∧
  frontier b.1.below = range b.1.pos ∧ frontier b.2.above = range b.2.pos ∧
  BackwardsOn X b.1.packedLine ∧ BackwardsOn X b.2.packedLine ∧
  (X.map expPacked).start = pole ∧ (X.map expPacked).finish = pt 0 ∧
  Disjoint (X.map expPacked).openTrace {pt 0,pole}

def Lens.inward (l : Lens) (X : Curve) := X.between l.exit l.entry

def Lens.signedGap (l : Lens) (p : Seed) (h : PlaneField) :=
  signedIn p.q (shift (l.field p 0 h) (π*chi p.q))

def Lens.gapGraph (l : Lens) (K : ℝ) (p : Seed) (h : PlaneField) :=
  let g := l.signedGap p h
  (graphPath K (criticalPair K) g,g)

def Lens.inInterval (l : Lens) (X : Curve) :=
  Icc (X.firstTime {l.exit}) (X.firstTime {l.entry})

/-- On the closed contact set use reverse bank order. The actual
traversal of every complementary interval is specified, including
which access is used at the two ends. -/
def tiledLifts (p : Seed) (d : Walls) (X : Curve) :=
  let b := wallLines p d
  let Z := b.1.packedLine.trace ∩ b.2.packedLine.trace
  (∀ z ∈ Z, X.visits z = 1) ∧
  (∀ l : Lens, l.occupied p d →
    X.precedes l.exit l.entry ∧ (l.inward X).trace ⊆ closure l.room ∧
      (l.inward X).trace ∩ l.room ≠ ∅) ∧
  (∀ z ∈ X.trace \ Z, ∃! U, ∃ l : Lens, l.occupied p d ∧ points l.dom = U ∧
    z ∈ closure l.room ∧ X.times z ⊆ l.inInterval X) ∧
  ∀ s t : ℝ, 0 ≤ s → s < t → t ≤ 1 →
    ∃ l : Lens, l.occupied p d ∧ (Ioo s t ∩ l.inInterval X).Nonempty

def concatenates (K : ℝ) (p : Seed) (h : PlaneField) (X : Curve) :=
  let d := sectorWalls p h
  sectorShape K p d ∧ sectorFrontiers p d X ∧ tiledLifts p d X ∧
    ∀ l : Lens, l.occupied p d → l.scaled → l.inward X = l.gapChord K p h

def lowStrip (K : ℝ) (p : Seed) (h : PlaneField) :=
  Classical.epsilon (concatenates K p h)

def occupiedKernels (K : ℝ) (p : Seed) (d : Walls) (J : Measure PlaneField) :=
  let B := fun l : Lens => l.occupied p d ∧ l.scaled
  AcrossLenses J B (fun l => l.gapGraph K p) ∧
  (∀ l, B l → HasLawOn J (l.gapGraph K p) (paired K (criticalPair K))) ∧
  ∀ᵐ h ∂J, sectorWalls p h = d ∧ concatenates K p h (lowStrip K p h)

def occupiedLow (K : ℝ) (p : Seed) :=
  let P := wpField p.r
  let F := sectorField p
  let W := sectorWalls p ∘ F
  Conditional P W F (occupiedKernels K p) ∧
  Recovers P id (fun h : WPField p.r => lowStrip K p h.rep) ∧
  (∀ᵐ h ∂P, ∀ j : ℤ,
    let g := shift h.rep (j*p.r)
    concatenates K p g (lowStrip K p g) ∧
    (∀ Y, concatenates K p g Y → Y = lowStrip K p g) ∧
    (lowStrip K p g).map expPacked = (lowStrip K p h.rep).map expPacked)

end IGBlueprint

end

end
