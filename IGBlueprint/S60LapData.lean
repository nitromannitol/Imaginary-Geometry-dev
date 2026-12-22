import IGBlueprint.S60ShoreData

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint
namespace Fusion

def perimeter (d : Fusion) (s : Side) :=
  Curve.ofFun fun t => if t ∈ Ioo (0 : ℝ) 1 then
    d.chart (realPt (-s.sign*Real.tan (π*(t-1/2)))) else d.past.finish

def perimeterWord (d : Fusion) (s : Side) (T : Curve) :=
  let B := radialComparisons d.K d.w d.u
  let I := d.perimeter s
  d.marked ∧ JordanDisk d.cell ∧ InjOn d.chart (closure half) ∧
    I.trace = frontier d.cell ∧ InjOn I.run (Ico (0 : ℝ) 1) ∧
    (pt 0 ∈ I.trace → d.past.finish = pt 0) ∧
    T.start = d.past.finish ∧ T.finish = pt 0 ∧
    (∀ t ∈ Ioo (0 : ℝ) 1, ∃ c ∈ B, d.before c ∧
      ((I.part t 1).join T).suffixOf (c.originalArm d.K d.w d.g s)) ∧
    ∀ p ∈ Ioo (0 : ℝ) 1, ∀ q ∈ Ioo p 1, (I.part p q).openTrace ∩ half ≠ ∅

def Γ (d : Fusion) :=
  {v ∈ closure half \ {pt 0} | coverIn d.u v ∈ frontier d.cell}

def oldShape (d : Fusion) (Z : BankPair) :=
  d.oneTurn ∧ Z.encloses d.old ∧
    (∀ s, (Z s).start = d.rPlus ∧ (Z s).finish = pole) ∧
    ContinuousOn (coverIn d.u) Z.closed

def oldBanks (d : Fusion) := Classical.epsilon d.oldShape

/-- For each comparison take the branch of the logarithm fixed
by the opening. Agreement in a neighborhood retains the outside
access also at contacts between the two sides. -/
def lateSides (d : Fusion) (B : Set Candidate) :=
  let Z := d.oldBanks
  ∀ s, ∀ t ∈ Ioo (0 : ℝ) 1,
    let A := (Z s).part t 1
    ∀ᶠ r in 𝓝[<] d.time, ∀ c ∈ B, c.represents d.K d.w d.u d.g r →
      let X := coverTrace d.u (d.r.arc r)
      ∃ W : BankPair, W.encloses X ∧
        W.projected (coverDisk d.u) = c.banks d.K d.w d.u d.g ∧
        A.suffixOf (W s) ∧
        ∃ V, IsOpen V ∧ A.trace ⊆ V ∧ W.closed ∩ V = Z.closed ∩ V

def oldLap (d : Fusion) (s : Side) (I T : Curve) :=
  d.oldShape d.oldBanks ∧
  d.perimeterWord s (T.map (coverIn d.u)) ∧
  I.start = d.rPlus ∧ I.finish = d.rMinus ∧ T.start = d.rMinus ∧ T.finish = pole ∧
    I.map (coverIn d.u) = d.perimeter s ∧
    d.oldBanks s = I.join T ∧ I.Simple ∧ d.old.trace ∩ d.Γ = I.trace

end Fusion

end IGBlueprint
