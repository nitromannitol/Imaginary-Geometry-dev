import Mathlib.MeasureTheory.Measure.Stieltjes
import IGBlueprint.S70RangeData
import IGBlueprint.S53DualData
import IGBlueprint.S44OrderData
import IGBlueprint.S68OrderData
import IGBlueprint.HydroCuts

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint
def correctedFill (K : ℝ) (w : Word) : HGraph :=
  if K < 8 then treeFill K w else highFill K w

def actualAreaReverse (K : ℝ) (w : Word) (U : Window) (f : SphereMap) :=
  let j := w.complement K
  HasLawOn (w.field K) (exchangeSigned K) (j.field K) ∧
    ∀ᵐ g ∂w.field K,
      let A := correctedFill K w g
      let B := correctedFill K j (exchangeSigned K g)
      B.map exchange = A.rev ∧
        EqOn (areaPath U (B.map (f ∘ exchange)))
          (fun t => areaPath U (A.map f) (areaLength U-t)) (Icc 0 (areaLength U))

def areaPrefix (U : Window) (f : SphereMap) (A : Curve) (t : ℝ) :=
  Curve.ofFun fun s => InverseOn f (closure half) (areaPath U (A.map f) (s*t))

def projectionValue (A : Curve) (u : Sph) :=
  if u ∈ half then
    -Real.log (Classical.epsilon fun r =>
      InteractingSLE.IsConformalRadius (pt ⁻¹' A.survivor half u 1) (value u) r)
  else
    let B := if u = pole then A else A.map (targetMap (-(value u).re))
    B.halfCut.cap 1

def oppositeBank (Z : BankPair) : BankPair :=
  fun s => if s = .left then (Z .right).map (coverShift 1) else Z .left

def doublePeriodSeed : Seed :=
  ⟨dual 8, (4*π*chi (dual 8))/lam (dual 8)-2, 0⟩

def withZeroJumps : Word := ⟨[(0,3),(-1,0)],[(0,3),(1,0)]⟩

end IGBlueprint
