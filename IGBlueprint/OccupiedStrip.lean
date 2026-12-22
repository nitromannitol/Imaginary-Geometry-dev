import IGBlueprint.RegularPair
import IGBlueprint.S44OrderData

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint
/-! One occupied strip with both end accesses. All sets of
physical points below include their possible limit at infinity. -/

def closedCode (A : Region) := fun z => sInf {r | ∃ p ∈ A, r = sdist z p}

def occupiedStrip (p : Seed) (d : Walls) :=
  Classical.epsilon fun l : Lens => l.occupied p d ∧ l.scaled

def highStrip (K : ℝ) (p : Seed) (h : PlaneField) :=
  (occupiedStrip p (sectorWalls p h)).gapChord K p h

def highProjection (K : ℝ) (p : Seed) (h : PlaneField) :=
  (highStrip K p h).map expPacked

def highChordKernel (K : ℝ) (p : Seed) (d : Walls) (J : Measure PlaneField) :=
  let l := occupiedStrip p d
  let k := dual K
  let g := fun h => signedIn k (shift (l.field p 0 h) (π*chi k))
  l.occupied p d ∧ l.scaled ∧ points l.dom = sectorInterior p d ∧
    HasLawOn J (fun h => (graphPath K (criticalPair K) (g h),g h))
      (paired K (criticalPair K)) ∧
    (∀ᵐ h ∂J, highStrip K p h = l.gapChord K p h ∧
      (highStrip K p h).trace = packedSector p d)

def Curve.meetTimes (a b : Curve) :=
  {q : ℝ × ℝ | q.1 ∈ Ioc 0 1 ∧ q.2 ∈ Ioc 0 1 ∧ a.run q.1 = b.run q.2}

/-- The two outward paths determine the loop, stopping each at
the first common point after the seed, possibly at physical infinity. -/
def loopAtZero (a b : Curve) (U : Region) :=
  JordanDisk U ∧ pt 0 ∈ U ∧
  ∃ q, IsLeast (a.meetTimes b) q ∧
    let l := a.part 0 q.1
    let r := b.part 0 q.2
    l.Simple ∧ r.Simple ∧ frontier U = l.trace ∪ r.trace ∧
      l.trace ∩ r.trace = {a.start,l.finish}

def zeroComponent (A : Region) := connectedComponentIn Aᶜ (pt 0)

def stripPrefix (K : ℝ) (p : Seed) (u : ℂ) (h : PlaneField) :=
  (highStrip K p h).through {packed u}

def stripInside (p : Seed) (u : ℂ) (h : PlaneField) :=
  u ∈ sectorInterior p (sectorWalls p h)

def stripReadout (K : ℝ) (p : Seed) (u : ℂ) (h : PlaneField) :=
  let B := (stripPrefix K p u h).trace
  let Y := expPacked '' B
  let U := zeroComponent Y
  (closedCode B,closedCode Y,closedCode Uᶜ)

def stripAtVisit (K : ℝ) (p : Seed) (u : ℂ) (h : PlaneField) :=
  let Z := regularArms p h u
  let a := Z.1
  let b := Z.2
  let X := highProjection K p h
  let B := (stripPrefix K p u h).trace
  let Y := expPacked '' B
  let z := pt (Complex.exp u)
  (∃! t, t ∈ X.times z) ∧ (X.through {z}).trace = Y ∧
  a.toInfinity ∧ b.toInfinity ∧
  a.u 0 = u ∧ b.u 0 = u ∧
  (∃ G : Region, JordanDisk G ∧ B = closure G ∧
    frontier G = a.packedArc.trace ∪ b.packedArc.trace) ∧
  loopAtZero a.physical b.physical (zeroComponent Y)

def stripFromPair (K : ℝ) (p : Seed) (u : ℂ) :=
  let P := wpField p.r
  let F := fun h : WPField p.r => regularPair p h.rep u
  let E := fun h : WPField p.r => stripInside p u h.rep
  Recovers P F (fun h => decide (E h)) ∧
    Recovers (P.restrict {h | E h}) F (fun h => stripReadout K p u h.rep) ∧
    (∀ᵐ h ∂P, E h → stripAtVisit K p u h.rep)

end IGBlueprint
