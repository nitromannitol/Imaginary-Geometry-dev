import IGBlueprint.S64Turn
import IGBlueprint.S63Gap

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint
/-! In the intrinsic half-plane cover conjugate by reflection
if the fused force is on the left. All letters indexing a color
in this normalized picture are relative to the matching one. -/

def Side.orient (s e : Side) := s.select e.opp e

def lapAt (w : ℝ) := exchange (realPt (fullTurn*w))
def lapOf (x : Sph) := coverLap (value x).re

def Curve.lapContacts (A : Curve) := {t ∈ Ioo (0 : ℝ) 1 | A.run t ∈ frontier half}
def Curve.number (A : Curve) (t : ℝ) := lapOf (A.run t)

def Curve.trueGap (A : Curve) (k : ℝ) (e : Side) (t b : ℝ) :=
  let Y := boundaryPassage k 0 A
  let x := A.run t
  let c := nativeHeight k (e.θ+π) .right
  x ∈ frontier half \ {pt 0,pole} ∧
  coverOut Complex.I x ∈ range realPt ∧
  ∀ᶠ u in 𝓝[<] t,
    Y.arriving k u t .left + chi k*coverArgument (value x) - c = b

namespace Fusion

def rootedArm (d : Fusion) (e : Side) :=
  (d.intrinsic (d.side.orient e)).map d.side.toRight

def intrinsicMap (d : Fusion) := d.chart ∘ coverOut Complex.I ∘ d.side.toRight
def matchTime (d : Fusion) := (d.rootedArm .right).firstTime (lapAt '' Icc (-1) 0)
def foot (d : Fusion) := (d.rootedArm .right).run d.matchTime

def beforeFoot (d : Fusion) (e : Side) := e.select 1 d.matchTime

def forwardGap (d : Fusion) (e : Side) (w : ℝ) :=
  ((1 : ℝ) + ⌊w⌋ - e.select (1/2) 0)*period (dual d.K)

def forwardMarks (d : Fusion) (e : Side) :=
  let A := d.rootedArm e
  let B := A.lapContacts ∩ Iio (d.beforeFoot e)
  StrictAntiOn A.number B ∧
  ∀ t ∈ B, let w := A.number t
           let b := d.forwardGap e w
           0 < w ∧ 0 < b ∧ A.recordAt t .left ∧ A.trueGap (dual d.K) e t b

def footRecord (d : Fusion) :=
  let A := d.rootedArm .right
  let O := d.rootedArm .left
  let q := d.matchTime
  let E := A.lapContacts ∩ {t | A.number t < 0}
  q ∈ A.lapContacts ∧ A.number q ∈ Ioo (-1) 0 ∧
  d.intrinsicMap d.foot ∈ half ∧ A.recordAt q .right ∧
  A.trueGap (dual d.K) .right q 0 ∧
  IsLeast E q ∧ StrictMonoOn A.number E ∧ (∀ e, d.forwardMarks e) ∧
  (6 ≤ d.K → IsLeast A.lapContacts q ∧ E = A.lapContacts ∧
    ∀ t ∈ O.lapContacts, O.number t ∈ Ioo 0 1)

end Fusion

/-- 64.4. Strict decrease at the forward encounters refers to
the lifted perimeter. The projected point can have other lifts. -/
theorem n64_4 (K : ℝ) (w : Word) (u : ℂ)
    (hK : narrow K) (hw : w.branching K) (hu : u ∈ H) :
    ∀ᵐ g ∂w.field K, (fusedAt K w g u).footRecord := by
  sorry

end IGBlueprint
