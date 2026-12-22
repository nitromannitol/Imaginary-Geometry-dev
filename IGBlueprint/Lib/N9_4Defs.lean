import IGBlueprint.S09Data
import IGBlueprint.S08Data
import IGBlueprint.Updates

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

/-! Shared definitions of the eight pieces of node 9.4. -/

namespace IGBlueprint.Lib.N9_4

def Good (k : ℝ) (p : Profile) : Prop :=
  p.finiteTilt k ∧ p.stationary k (p.Q k) ∧
  ∃ J : Measure (Curve × Walks), IsProbabilityMeasure J ∧ J.map Prod.fst = p.Q k ∧
    Given J Prod.fst Prod.snd (p.K k) ∧
    Given J (shields ∘ Prod.snd) Prod.fst (p.redraw k)

def AllGood (k : ℝ) : Prop :=
  ∀ p : Profile, p.valid → p.one = none → Good k p

def Base (k : ℝ) : Prop :=
  ∀ p : Profile, p.valid → p.one = none →
    p.ordinaryCriterion k ∧ (p.endsOK → Good k p)

def partialCut (p : Profile) (lo hi : Side → Bool) (a b : Side → ℝ) : Profile :=
  ⟨fun s =>
     let w := p.wall s
     let v := if lo s = true ∧ w.bottom < 0 then w.changeBottom (a s) else w
     if hi s = true ∧ w.top < 0 then v.changeTop (b s) else v,
   p.one, p.r⟩

def CutLimit (k : ℝ) : Prop :=
  ∀ p : Profile, p.valid → p.one = none → ∀ lo hi a b, p.shrinking a b →
    (∀ n, Good k (partialCut p lo hi (a n) (b n))) →
    p.finiteTilt k ∧
      Setwise atTop (fun n => (partialCut p lo hi (a n) (b n)).Q k) (p.Q k)

def Turn (k : ℝ) : Prop :=
  ∀ p : Profile, p.valid → p.one = none → p.transports k

def Neutral (k : ℝ) : Prop :=
  ∀ u : Wall, u.valid →
    ∀ᵐ c ∂((twoWalls u (.constant 0)).Q k),
      reverseLaw (shieldLaw k .left u c) = shieldLaw k .right u.flip (changeEnds c)

def EachSide (k : ℝ) : Prop :=
  ∀ (s : Side) (u : Wall), u.valid → ∀ c, Middle c →
    reverseLaw (shieldLaw k s u c) = shieldLaw k s.opp u.flip (changeEnds c)

end IGBlueprint.Lib.N9_4
