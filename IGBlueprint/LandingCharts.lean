import IGBlueprint.S62JumpsData

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint
/-! Work in unshifted hydrodynamic coordinates first. The seam
is the common starting access of the two directed terminal pieces.
For an eastern launch translate the eastern access to 0. For a
western launch also reflect, with field negation. -/

namespace Arrival

def bankArc (a : Arrival) (p : ℝ) (s : Side) :=
  (linePiece p (a.port s)).map a.stem.hydroChart

def atSeam (a : Arrival) (p : ℝ) :=
  p ∈ Ioo a.corners.1 a.corners.2 ∧
    ∀ s, (a.bankArc p s).suffixOf a.stem ∧
      InjOn a.stem.hydroChart (realPt '' uIoo p (a.port s))

def seam (a : Arrival) := Classical.epsilon a.atSeam
def width (a : Arrival) := a.corners.2 - a.corners.1
def record (a : Arrival) := (a.stem,a.index,a.seam)

def oldVertex (a : Arrival) (v : ℝ) :=
  Classical.epsilon fun t : ℝ => a.stem.hydroChart (realPt t) = realPt v

def slitData (a : Arrival) : Steps :=
  ⟨fun t =>
    if t < a.corners.1 ∨ a.corners.2 < t then
      a.angleData.value (value (a.stem.hydroChart (realPt t))).re
    else arriveHeight a.k a.index (if t < a.seam then .left else .right),
   insert a.corners.1 (insert a.seam (insert a.corners.2
     (a.angleData.changes.image a.oldVertex)))⟩

def entry (a : Arrival) (s : Side) := translate (a.port s) ∘ s.toRight

def place (a : Arrival) (s : Side) := a.stem.hydroChart ∘ a.entry s

def viewed (a : Arrival) (s : Side) :=
  let f := moveField hWin (a.port s) 0 a.unzipped
  s.select (flipField f) f

def viewedData (a : Arrival) (s : Side) : Steps :=
  let b := a.slitData
  ⟨fun x => s.sign * b.value (a.port s + s.sign*x),
    b.changes.image fun x => s.sign*(x-a.port s)⟩

def chosen (a : Arrival) := if a.index ≤ 0 then Side.right else Side.left
def turns (a : Arrival) := if a.index ≤ 0 then (-a.index).toNat else (a.index-1).toNat
def tilt (a : Arrival) (j : ℕ) := (a.turns-j : ℕ)*period a.k

/-- Change the target to the far port for an intermediate chord.
The hydrodynamic opening becomes a separated genuine mark at r. -/
def intermediate (k r : ℝ) (b : Steps) : Steps :=
  ⟨fun x => b.value (value (targetMap (-r) (realPt x))).re -
    (if r < x then period k else 0),
    insert r ((b.changes.erase (-r)).image (fun x => r*x/(x+r)))⟩

def data (a : Arrival) (j : ℕ) :=
  let b := (a.viewedData a.chosen).withHeight (a.tilt j)
  if j < a.turns then intermediate a.k a.width b else b

def layer (a : Arrival) (j : ℕ) :=
  let f := shift (a.viewed a.chosen) (a.tilt j)
  if j < a.turns then targetField a.k (-a.width) f else f

def word (a : Arrival) (j : ℕ) := (a.data j).word a.k 0 0

def chord (a : Arrival) (j : ℕ) := jointGraph ((a.k,a.word j),a.layer j)

def inSlit (a : Arrival) (j : ℕ) :=
  if j < a.turns then (a.chord j).map (targetMap (-a.width)) else a.chord j

def copy (a : Arrival) (j : ℕ) := (a.inSlit j).map (a.place a.chosen)

def completed (a : Arrival) :=
  ((List.range (a.turns+1)).map a.copy).foldl Curve.join a.stem

/-- A single-corner prescription uses only the actual slit field.
A threshold forces a genuine interval before any later launch. -/
def singleData (a : Arrival) (s : Side) :=
  (a.viewedData s).withHeight (s.sign*a.cornerShift s)

def singleWord (a : Arrival) (s : Side) := (a.singleData s).word a.k 0 0

def attempt (a : Arrival) (s : Side) :=
  let b := a.singleData s
  let h := shift (a.viewed s) (s.sign*a.cornerShift s)
  let v := a.singleWord s
  if v.legal then jointGraph ((a.k,v),h) else
    (Outward.result a.k b [foreverTurn 0 .right] h).state.past

def singleArc (a : Arrival) (s : Side) := (a.attempt s).map (a.place s)
def singleCompletion (a : Arrival) (s : Side) := a.stem.join (a.singleArc s)

end Arrival

end IGBlueprint
