import IGBlueprint.S40ProgramsData
import IGBlueprint.Switches
import IGBlueprint.ContourCells

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint
/-! The lower and upper sides of a sector. Choose one common section
once, from the lower wall at capacity zero. -/

def sectorField (p : Seed) (h : WPField p.r) :=
  (lowerWall p h.rep).sequence.groundField p h.rep

def sectorWalls (p : Seed) (h : PlaneField) : Walls :=
  ((lowerWall p h).sequence,(upperWall p h).sequence)

def wallLines (p : Seed) (d : Walls) :=
  (sheets p (π/2) d.1 0, sheets p (3*π/2) d.2 0)

def Lens.occupied (l : Lens) (p : Seed) (d : Walls) :=
  let b := wallLines p d
  l.incident b.1 b.2 ∧ l.calibrated b.1 b.2

def sectorInterior (p : Seed) (d : Walls) :=
  let b := wallLines p d
  b.1.gapRegion b.2

def sectorClosed (p : Seed) (d : Walls) :=
  let b := wallLines p d
  closure b.1.above ∩ closure b.2.below

def gapHeights (k : ℝ) : Steps :=
  ⟨fun x => (if x < 0 then lp k else -lp k) - π*chi k,{0}⟩

def gapWeights (k θ : ℝ) :=
  Word.adjacent ((3*π/2-θ)*chi k/lam k-2) ((θ-π/2)*chi k/lam k-2)

def atBothEnds (Z : Set ℂ) :=
  (∀ b : ℝ, ∃ z ∈ Z, z.re < b) ∧ (∀ b : ℝ, ∃ z ∈ Z, b < z.re)

def sectorShape (K : ℝ) (p : Seed) (d : Walls) :=
  let b := wallLines p d
  let G := sectorInterior p d
  let Z := range b.1.pos ∩ range b.2.pos
  b.1.line ∧ b.2.line ∧ G.Nonempty ∧ InjOn Complex.exp G ∧
  (∀ U, IsComp G U → ∃ l : Lens, l.occupied p d ∧ l.scaled ∧ points l.dom = U) ∧
  (8 ≤ K → Z = ∅ ∧ IsConnected G) ∧
  (K < 8 → atBothEnds Z ∧ ∀ U, IsComp G U → IsCompact (closure U))

def visitsGaps (p : Seed) (d : Walls) (c : Curve) :=
  let a := (wallLines p d).1.packedLine
  (∀ l : Lens, l.occupied p d → l.crosses c) ∧
    ∀ l j : Lens, l.occupied p d → j.occupied p d →
      a.precedes l.exit j.entry → c.precedes l.exit j.entry

namespace StrictPlan

def angle (u : StrictPlan) (n : ℕ) :=
  ((u.changes.take n).getLast?.map Prod.snd).getD u.first

def beforeGap (u : StrictPlan) (p : Seed) (l : Lens) (h : PlaneField) :=
  let c := u.run p h
  let v := u.line p h
  if l.entry = pt (-1) then none else
    let s := Classical.epsilon fun t => packed (v.pos t) = l.entry
    some (s,c.e.index s,c.observedTo s)

/-- The actual positive pieces after entry. Compare every switching
prefix and run the final letter to closure. A switch at entry belongs
to the outgoing side, a switch at closure to the next traversal. -/
def follows (u : StrictPlan) (p : Seed) (l : Lens) (h : PlaneField) (T : ℕ → OwnTest) :=
  let k := p.q
  let t := u.line p h
  let q := t.packedLine
  let stops := (u.run p h).stages.map fun x => packed (t.pos x.2)
  let n := (stops.filter (fun z => decide (q.precedes z l.entry))).length
  let marks := stops.filter fun z => decide (z ∈ (q.between l.entry l.exit).openTrace)
  let d := SwitchState.start k (gapHeights k) 0 (l.field p 0 h)
  let parts := fun j => (List.range j).map fun i => (u.angle (n+i), T i)
  let atStep := fun j => d.run k (parts j)
  (∀ i : Fin marks.length,
    let L := q.between l.entry (marks.get i)
    let r := atStep (i.val+1)
    r.done = false ∧ r.past = L.map (InverseOn l.chart (closure half))) ∧
  let last := atStep (marks.length+1)
  last.done = true ∧ last.past = l.traversal q

def throughGap (u : StrictPlan) (p : Seed) (l : Lens) (J : Measure PlaneField) :=
  Conditional J (u.beforeGap p l) id fun _ μ =>
    HasLawOn μ (l.field p 0) (gapHeights p.q).law ∧
    ∃ T : ℕ → OwnTest, (∀ n, (T n).valid) ∧ ∀ᵐ h ∂μ, u.follows p l h T

end StrictPlan

def gapGraphs (p : Seed) (C : Set StrictPlan) (d : Walls) (J : Measure PlaneField) :=
  let B := fun l : Lens => l.occupied p d
  AcrossLenses J B (fun l => l.field p 0) ∧
    ∀ l, B l → HasLawOn J (l.field p 0) (gapHeights p.q).law ∧
      ∀ u ∈ C, u.throughGap p l J

end IGBlueprint
