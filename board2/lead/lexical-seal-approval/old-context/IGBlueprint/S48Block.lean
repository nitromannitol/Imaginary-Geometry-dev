import IGBlueprint.S36Jordan
import IGBlueprint.S42Occupied
import IGBlueprint.HighSlit

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint
/-! Use signed fields for both profiles. The map from the
ordinary filling to its paired reverse is an involution. Changing
back to unsigned gives H ∘ J + χ(2 arg − π), as in 48.1. -/

def reverseSigned (K : ℝ) (g : HField) := -centeredOut (dual K) g

def pairedFill (K : ℝ) (g : HField) :=
  ((plainFill K (reverseSigned K g)).map exchange).rev

def realCritical (K : ℝ) :=
  let v := criticalPair K
  let P := v.field K
  let T := reverseSigned K
  (∀ s : Side, ∀ x ∈ s.ray, -v.heights K x = -s.sign*(1+crit K)*lam K) ∧
  HasLawOn (Word.bare.field K) T P ∧ HasLawOn P T (Word.bare.field K) ∧
  (∀ᵐ g ∂P, T (T g) = g ∧ -g = exchangeField (dual K) (-T g)) ∧
  Recovers P id (pairedFill K) ∧ Recovers P (pairedFill K) id

namespace Lens

def lowerField (l : Lens) (k : ℝ) (z : ℂ) (h : PlaneField) :=
  signedIn k (shift (l.unsigned k z h) (π*chi k))

def lowerBlock (l : Lens) (z : ℂ) (c : Contour) :=
  (l.traversalOf z (c.outward z .left)).rev.map exchange

/-- A physical Jordan disk with no other incidences of either
wall along its side. The opposite color visits both ends. -/
def cleanLower (l : Lens) (k : ℝ) (z : ℂ) (d : Walls) :=
  let f := l.chartAt z
  let W := fun s : Side => planeBranch z (s.select d.2 d.1)
  l.atWalls k d .left ∧ l.scaled ∧ InjOn f (closure half) ∧
    ∀ s, (∀ x ∈ f '' closure s.physicalRay, (W s).visits x = 1) ∧
      Disjoint (bank f s) (W s.opp).trace

end Lens

def lowerLaw {Ω : Type} [MeasurableSpace Ω] (K : ℝ) (P : Measure Ω) (z : ℂ)
    (Z : Ω → Walls) (h : Ω → PlaneField) (c : Ω → Contour) :=
  let k := dual K
  let J := (criticalPair K).field K
  (∀ᵐ x ∂P, ∀ l : Lens, l.atWalls k (Z x) .left → l.scaled →
    l.orderedBlock z ((c x).outward z .left) ∧
      l.lowerBlock z (c x) = pairedFill K (l.lowerField k z (h x))) ∧
  (∀ w : ℂ, let Q := P.restrict {x | w ∈ points ((c x).openSide z .left)}
            let l := fun x => diskAt k (Z x) .left (w-z)
            Recovers Q Z (fun x => (l x).chartCode) ∧
            Given Q (fun x => (Z x,(c x).side z .right,offDisk (l x) z (h x)))
              (fun x => ((l x).lowerField k z (h x),(l x).lowerBlock z (c x)))
              (fun _ => J.map fun g => (g,pairedFill K g))) ∧
  ∃ w : ℂ, 0 < P {x | w ∈ points ((c x).openSide z .left) ∧
    (diskAt k (Z x) .left (w-z)).cleanLower k z (Z x)}

/-- 48.1. The reference section is fixed on the lower lift.
All disk labels use the walls alone. Intrinsic colors of the
reversed block are those of the exchanged unweighted field. -/
theorem n48_1 {Ω : Type} [MeasurableSpace Ω] (K : ℝ) (P : Measure Ω)
    (z : ℂ) (h : Ω → PlaneField) (L R : Ω → Ray)
    (hk : narrow K) (hp : IsProbabilityMeasure P)
    (hl : ordinarySample P (.plane (period (dual K))) (dual K) z (π/2) h L)
    (hr : ordinarySample P (.plane (period (dual K))) (dual K) z (-π/2) h R) :
    realCritical K ∧
    lowerLaw K P z (wallData L R) (wallSection (dual K) L h) (ordinaryContour (dual K) ∘ h) := by
  sorry

end IGBlueprint
