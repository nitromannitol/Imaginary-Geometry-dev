import IGBlueprint.Seeds

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint
/-! Label coherence in the cut order. We transport only open portions
never hit during the step. The boundary ODE in oldPoint acts on the
observed interval. No differential equation is imposed on X. -/

namespace PlaneRay

def cut (e : PlaneRay) (s : ℝ) := fullTurn - e.X s

/-- Angles x and y measured in (0,2π) relative to the disk driver at
the two ends. g is the absolute angle in the lifted disk. -/
def oldPoint (e : PlaneRay) (s t x y : ℝ) :=
  ∃ g : ℝ → ℝ, g s + e.U s = x ∧ g t + e.U t = y ∧
    ∀ u ∈ Icc s t, g u + e.U u ∈ Ioo 0 fullTurn ∧
      HasDerivWithinAt g (Real.cot ((g u + e.U u)/2)) (Icc s t) u

/-- No bank label changes on an exposed open interval. The derivative
angle there equals the transported angle minus the original angle. -/
def coherentTo (e : PlaneRay) (T : ℝ) :=
  ∀ s t, s < t → t ≤ T → ∀ x y, e.oldPoint s t x y →
    (x < e.cut s → y < e.cut t) ∧ (e.cut s < x → e.cut t < y)

/-- The separator follows its image or, upon loss, the extreme at
the indicated end of the still exposed interval. Only windows with
an old interval are used. -/
def passiveTo (e : PlaneRay) (T : ℝ) :=
  e.coherentTo T ∧ ∀ s t, s < t → t ≤ T →
    let S := {y | ∃ x, e.oldPoint s t x y}
    S.Nonempty → e.cut t ∈ closure S ∧
      (∀ y, e.oldPoint s t (e.cut s) y → e.cut t = y)

def admissibleTo (e : PlaneRay) (T : ℝ) :=
  e.geometricTo T ∧ e.coherentTo T

def canonicalTo (e : PlaneRay) (T : ℝ) :=
  e.geometricTo T ∧ e.passiveTo T

def admissible (e : PlaneRay) := e.normalized ∧ ∀ T, e.admissibleTo T
def canonical (e : PlaneRay) := e.normalized ∧ ∀ T, e.canonicalTo T

end PlaneRay

/-- Use a constant dummy gap if the zero-weight mark was never recorded. -/
def PlanePrescription (p : Seed) (J : Measure (PlanePair p)) :=
  IsProbabilityMeasure J ∧ IsWPField (J.map Prod.snd) ∧
  (∀ᵐ x ∂J, x.1.admissible) ∧
  ∀ τ : PlaneRay → ℝ, RecordStop (J.map Prod.fst) PlaneRay.past τ →
    let H := fun x : PlanePair p => x.1.record p.ρ (τ x.1)
    ∃ M : PlanePair p → PlaneField,
      (∀ᵐ x ∂J, x.1.hasBanks p (τ x.1) ∧
        ∃ n : ℤ, Represents (M x) (x.1.outside (τ x.1))
          (fun z => x.1.mean p (τ x.1) z + n*p.r)) ∧
      ModGreenGiven J (readSigma J H) Prod.snd M (fun x => x.1.outside (τ x.1))

def markless (p : Seed) (x : PlanePair p) : PlanePair p := (x.1.forget,x.2)

end IGBlueprint
