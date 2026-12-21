import IGBlueprint.S32Contour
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

/-- 32.3. Full directed paths on both walls, including through
repeated visits. Each half uses only its components after the
two marked walls are given. -/
theorem n32_3 {Ω : Type} [MeasurableSpace Ω] (k : ℝ) (P : Measure Ω)
    (z : ℂ) (h : Ω → PlaneField) (L R : Ω → Ray) (hk : flowing k)
    (hp : IsProbabilityMeasure P)
    (hl : ordinarySample P (.plane (period k)) k z (π/2) h L)
    (hr : ordinarySample P (.plane (period k)) k z (-π/2) h R) :
    let H₀ := reduceField (period k) ∘ h
    let c := planeContour k ∘ H₀
    let Z := fun x => ((L x).ground,(L x).companion (R x))
    let H₁ := fun x => (L x).groundField (.flow k 0 0) (h x)
    (∀ᵐ x ∂P, (c x).commonBoundary z (planeBranch z (L x)) (planeBranch z (R x))) ∧
    Recovers P (fun x => (c x).side z .left)
      (fun x => (planeBranch z (L x), planeBranch z (R x))) ∧
    Recovers P H₀ c ∧ Recovers P c H₀ ∧ wallSplit P Z H₁ c z := by
  sorry

end IGBlueprint
