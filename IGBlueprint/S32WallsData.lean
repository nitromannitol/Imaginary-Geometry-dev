import IGBlueprint.S32ContourData
import IGBlueprint.LensFields

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint
namespace Contour

/-- The past is directed from infinity toward z. No absolute time
is part of this observation. -/
def side (c : Contour) (z : ℂ) (e : Side) :=
  let a := Curve.ofFun fun u => if u < 1 then
    pt (c.η (c.through z + e.sign*u/(1-u))) else pole
  e.select a.rev a

def openSide (c : Contour) (z : ℂ) (e : Side) := win (c.side z e).finiteTrace

def commonBoundary (c : Contour) (z : ℂ) (A B : Curve) :=
  let S := insert pole (A.trace ∪ B.trace)
  c.atMark z ∧ (∀ e, frontier (c.side z e).trace = S) ∧
    (c.side z .left).trace ∩ (c.side z .right).trace = S

end Contour

def wallSplit {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω)
    (Z : Ω → Ray × Ray) (h : Ω → PlaneField) (c : Ω → Contour) (z : ℂ) :=
  let A := fun x e => (c x).openSide z e
  let S := fun x e => (c x).side z e
  let B := fun x => points (A x .left) ∪ points (A x .right)
  (∀ e, Recovers P Z (fun x => A x e)) ∧
  ∃ M : Ω → PlaneField, GreenGiven P (readSigma P Z) h M B ∧
    (∀ᵐ x ∂P, HarmonicDist (M x) (B x)) ∧
    ∀ e : Side,
      let R := fun x => (Z x, (⟨A x e, restrictField (A x e) (h x)⟩ : Patch))
      Recovers P R (fun x => S x e) ∧
      ∀ φ : PlaneTest, ∀ᵐ x ∂P, tsupport φ ⊆ points (A x e.opp) →
        condExp (readSigma P (fun y => (R y,S y e))) P (fun y => cis ((h y - M y) φ)) x =
          charGaussian 0 (greenCov (points (A x e.opp)) φ φ)

end IGBlueprint
