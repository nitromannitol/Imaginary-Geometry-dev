import IGBlueprint.Capacity
import IGBlueprint.S25Germ
import IGBlueprint.S25Fields

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint
def halfWin := ballWin 0 (1/2)
def halfExit (p : Seed) := exitJoint p 0 halfWin dWin
def halfCurve (x : ExitPair dWin) := x.1.exitPath halfWin
def halfIndex (x : ExitPair dWin) := x.1.index (x.1.exitTime halfWin)

def NormalAt (μ : Measure ℝ) (m v : ℝ) :=
  IsProbabilityMeasure μ ∧ 0 ≤ v ∧ ∀ t : ℝ,
    (∫ x, cis (t*x) ∂μ) = charGaussian (t*m) (t^2*v)

def normal (μ : Measure ℝ) := ∃ m v, NormalAt μ m v

/-- Coordinates are both negated on passing from the signed model
to the positive-χ counterflow convention. -/
def HiddenIndex (p : Seed) (negate : Bool) :=
  let d : ℤ := if negate then -1 else 1
  let gOK := fun g => plateau (Metric.closedBall 0 (1/2)) dWin g 1
  (∃ g, gOK g) ∧
  ∀ g, gOK g →
    let Y := fun x : ExitPair dWin => (d : ℝ) * x.2 (asTest dWin (negLap g))
    Conditional (halfExit p) halfCurve (fun x => (d*halfIndex x,Y x)) fun z ν =>
      let c := capacity dWin z.finiteTrace
      0 < c ∧ Disjoint (tsupport (negLap g)) z.finiteTrace ∧
      ¬ normal (ν.map Prod.snd) ∧
      ∃ B, ν.map Prod.fst = discreteLaw p.r B c ∧
        ∀ i : ℤ, 0 < ν {y | y.1 = i} ∧
          NormalAt ((normalize (ν.restrict {y | y.1 = i})).map Prod.snd)
            (B + p.r*c*i) (plateVar dWin z.finiteTrace g)

/-- Observing that an extra label was requested selects the integer
zero, even if one displays only the extra geometric exit. -/
def selectZero (p : Seed) :=
  let J := halfExit p
  (0 < J {x | halfIndex x = 0}) ∧ (0 < J {x | halfIndex x ≠ 0}) ∧
  ∀ {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω)
      (X : Ω → ExitPair dWin) (other : Ω → Curve),
    HasLawOn P X J → AEMeasurable other P →
    (∀ᵐ x ∂P, Disjoint (other x).finiteTrace (Metric.closedBall 0 (1/2))) →
    Conditional P (fun x => (halfCurve (X x),
      if halfIndex (X x) = 0 then some (other x) else none))
      (halfIndex ∘ X) (fun z μ => z.2 ≠ none → μ = Measure.dirac 0)

/-- 26.4. The seed germ is trivial, hence adjoining it to the
geometric observation leaves the same mixture. -/
theorem n26_4 (k : ℝ) (hk : flowing k) :
    let p := Seed.flow k 0 0
    HiddenIndex p false ∧ selectZero p ∧
    TrivialAt (halfExit p) (germ (.proper dWin 0) (halfExit p) Prod.snd
      (fun _ => ()) (fun _ => punctured)) := by
  sorry

/-- 26.5. The signed zero force at six. No thin-set hypothesis. -/
theorem n26_5 :
    let p := Seed.counter 6 (-2*chi (dual 6)) 0
    p.ρ = 0 ∧ p.r = 2*lam 6 ∧ HiddenIndex p true := by
  sorry

end IGBlueprint
