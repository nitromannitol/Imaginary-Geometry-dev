import IGBlueprint.S32WallsData
import IGBlueprint.S33AreaData

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint
/-! Incident disks. Direct a side outwards also in the past,
so its physical traversal in contour order is then reversed. -/

abbrev Walls := Ray × Ray

def incidentPair (k : ℝ) (d : Walls) (e : Side) :=
  let p := Seed.flow k 0 0
  let A := sheets p (π/2) d.1
  let B := sheets p (-π/2) d.2
  e.select (A 0,B 1) (B 0,A 0)

namespace Lens

def atWalls (l : Lens) (k : ℝ) (d : Walls) (e : Side) :=
  let b := incidentPair k d e
  l.incident b.1 b.2 ∧ l.calibrated b.1 b.2

def window (l : Lens) (z : ℂ) := win ((fun x => x+z) '' l.physical)

def chartAt (l : Lens) (z : ℂ) : SphereMap := translate z ∘ expPacked ∘ l.chart

/-- Marked conformal chart including both banks, and the additive
reading of the derivative lift. -/
def chartCode (l : Lens) :=
  (l.dom,(fun x => if x ∈ closure half then l.chart x else pole),l.argument Complex.I)

def unsigned (l : Lens) (k : ℝ) (z : ℂ) (h : PlaneField) :=
  l.field (.flow k 0 0) 0 (moveField ⊤ z 0 h)

def hits (l : Lens) (z : ℂ) (a : Curve) :=
  {s ∈ unitInterval | a.run s ∈ onSphere (l.window z)}

def block (l : Lens) (z : ℂ) (a : Curve) :=
  a.part (sInf (l.hits z a)) (sSup (l.hits z a))

def inCoordinates (l : Lens) (z : ℂ) (a : Curve) (b : Curve) :=
  b.start = pt 0 ∧ b.finish = pole ∧ b.trace = closure half ∧
  b.map (l.chartAt z) = l.block z a

def orderedBlock (l : Lens) (z : ℂ) (a : Curve) :=
  (l.hits z a).Nonempty ∧
  closure (l.hits z a) = Icc (sInf (l.hits z a)) (sSup (l.hits z a)) ∧
  (l.block z a).trace = closure (onSphere (l.window z)) ∧
  ∃! b, l.inCoordinates z a b

def traversalOf (l : Lens) (z : ℂ) (a : Curve) :=
  Classical.epsilon (l.inCoordinates z a)

end Lens

def diskAt (k : ℝ) (d : Walls) (e : Side) (w : ℂ) :=
  Classical.epsilon fun l : Lens => l.atWalls k d e ∧ l.scaled ∧ w ∈ l.physical

namespace Contour

def outward (c : Contour) (z : ℂ) (e : Side) :=
  let a := c.side z e
  e.select a.rev a

def onDisks (c : Contour) (k : ℝ) (d : Walls) (z : ℂ) (e : Side) :=
  let V := points (c.openSide z e)
  let b := incidentPair k d e
  let G := b.1.gapRegion b.2
  BijOn (fun u => Complex.exp u + z) G V ∧
  (∀ U, IsComp V U →
    ∃ l : Lens, l.atWalls k d e ∧ l.scaled ∧ points (l.window z) = U) ∧
  ∀ l : Lens, l.atWalls k d e →
    IsCompact (closure (points l.dom)) ∧
    ChordChart (l.chartAt z) (onSphere (l.window z))
      (translate z (expPacked l.entry)) (translate z (expPacked l.exit)) ∧
    IsComp V (points (l.window z)) ∧ l.orderedBlock z (c.outward z e)

def singleDisk (c : Contour) (k : ℝ) (d : Walls) (z : ℂ) :=
  let a := c.side z .right
  let V := c.openSide z .right
  (∃ l : Lens, l.atWalls k d .right ∧ l.scaled) ∧
  ∀ l : Lens, l.atWalls k d .right →
    l.window z = V ∧ StripChart (l.chartAt z) (onSphere V) (pt z) pole ∧
    l.orderedBlock z a ∧ l.block z a = a ∧ (l.traversalOf z a).noHoles

end Contour

def plainHeights (K : ℝ) : Steps := ⟨fun x => if x < 0 then lam K else -lam K,{0}⟩

def offDisk (l : Lens) (z : ℂ) (h : PlaneField) : Patch :=
  let B := win (closure (points (l.window z)))ᶜ
  ⟨B,restrictField B h⟩

def cellLaw {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) (k : ℝ) (z : ℂ)
    (Z : Ω → Walls) (h : Ω → PlaneField) (c : Ω → Contour) :=
  ∀ w : ℂ,
    let J := P.restrict {x | w ∈ points ((c x).openSide z .right)}
    let l := fun x => diskAt k (Z x) .right (w-z)
    let B := fun x => (l x).chartCode
    let F := fun x => (l x).unsigned k z (h x)
    let T := fun x => (l x).traversalOf z ((c x).side z .right)
    Recovers J Z B ∧ Recovers J (fun x => (B x,F x)) T ∧
    Given J (fun x => (Z x,(c x).side z .left,offDisk (l x) z (h x))) F
      (fun _ => (plainHeights (dual k)).law)


end IGBlueprint
