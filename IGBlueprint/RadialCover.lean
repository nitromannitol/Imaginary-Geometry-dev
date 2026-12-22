import IGBlueprint.S47HighData
import IGBlueprint.S57CutsData

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint
/-! Use the uniformized cover ℍ of §59.2. The directed walk runs
from 0 to infinity. The raw radial lift runs in the opposite
direction. In disk coordinates p(v) = exp(i w₀-i/v). The real
opening coordinate ℓ = -1/(2πv) thus has period one. The value
assigned at v = 0 is used only for limits in the negative end. -/

def coverTurn (v : ℂ) := -Complex.I/v
def coverLap (v : ℝ) := -1/(fullTurn*v)

def coverShift (n : ℤ) : SphereMap :=
  exchange ∘ translate (fullTurn*n) ∘ exchange

def coverDisk (u : ℂ) (x : Sph) :=
  if x = pt 0 then pt 0 else pt (cis (2*u.arg)*Complex.exp (coverTurn (value x)))

def coverOut (u : ℂ) := toOut u ∘ coverDisk u
def coverIn (u : ℂ) := diskToHalf u ∘ coverDisk u

def coverArgument (v : ℂ) :=
  π - 2*v.arg + (coverTurn v).im - 2*(1-Complex.exp (coverTurn v)).arg

def Curve.liftsFrom (X : Curve) (u : ℂ) (A : Curve) :=
  A.start = cpt (2*u.arg) ∧ X.start = pole ∧
  X.trace ⊆ closure half ∧ pt 0 ∉ X.openTrace ∧
  ContinuousOn (coverDisk u) X.trace ∧ X.map (coverDisk u) = A

def coverTrace (u : ℂ) (A : Curve) := Classical.epsilon fun X : Curve => X.liftsFrom u A

def fullLift (K : ℝ) (w : Word) (u : ℂ) (g : HField) :=
  coverTrace u (radialPath K w u g)

def Fusion.old (d : Fusion) := coverTrace d.u (d.r.arc d.time)

def coverFill (A : Region) := (connectedComponentIn Aᶜ (north (-1)))ᶜ

def Curve.interiorStart (c : Curve) :=
  ∃ a ∈ Ioo (0 : ℝ) 1, c.run '' Ioc 0 a ⊆ half

def BankPair.encloses (Z : BankPair) (X : Curve) :=
  Z.ordered X ∧ Z.closed = coverFill X.trace ∧ Z.closed ⊆ closure half ∧
    ∀ C ∈ Z.disks, C.U ⊆ half

def BankPair.occupiedAt (Z : BankPair) (u : ℂ) (X : Curve) :=
  let F := coverDisk u
  Z.encloses X ∧ ContinuousOn F Z.closed ∧
    InjOn F Z.occupied ∧
    (∀ C ∈ Z.disks, IsComp (disc \ F '' Z.rim) (F '' C.U)) ∧
    (∀ z ∈ Z.contacts, z ≠ X.start → z ≠ X.finish →
      X.times z = {X.firstTime {z}}) ∧
    (∀ s, (Z s).interiorStart) ∧
    ∀ t ∈ Ioo (0 : ℝ) 1, ((Z .left).run '' Ioo 0 t ∩ Z.contacts).Nonempty

/-- Both exterior directions have the designated access. The
maps C → C.image F alone would lose data at multiple visits. -/
def properShape (K : ℝ) (w : Word) (u : ℂ) (g : HField) (Z : BankPair) :=
  let A := radialPath K w u g
  let X := fullLift K w u g
  X.liftsFrom u A ∧ X.finish = pt 0 ∧ X.times (pt 0) = {1} ∧
  (∀ Y : Curve, Y.liftsFrom u A → X = Y) ∧ Z.occupiedAt u X

def geometricBanks (K : ℝ) (w : Word) (u : ℂ) (g : HField) :=
  Classical.epsilon (properShape K w u g)

def liftedGeometry (K : ℝ) (w : Word) (u : ℂ) :=
  let B := geometricBanks K w u
  AEMeasurable B (w.field K) ∧ AEMeasurable (fullLift K w u) (w.field K) ∧
  ∀ᵐ g ∂w.field K, properShape K w u g (B g) ∧
    ∀ Z, properShape K w u g Z → Z = B g

end IGBlueprint
