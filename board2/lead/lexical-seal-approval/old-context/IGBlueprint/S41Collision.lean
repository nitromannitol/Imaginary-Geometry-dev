import IGBlueprint.Inward
import IGBlueprint.S31Winding

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint
/-! Invert a named signed entrance with variance K. The exterior
variable X is w-v in the target disk. The one nonempty interval has
the plus sign for X = 0 and minus for X = 2π. -/

def Seed.colliding (p : Seed) :=
  4 < p.q ∧ p.good ∧ p.r ∈ Ico (p.P/2) (2*lam (dual p.q))

def Seed.logOffset (p : Seed) (z : ℂ) :=
  -(p.a+chi (dual p.q))*z.im - p.b*z.re

namespace PlaneRay

def intoTarget (e : PlaneRay) (t : ℝ) := invert ∘ e.inv t

def targetDomain (e : PlaneRay) (t : ℝ) := e.intoTarget t '' disc

def collisionTimes (e : PlaneRay) (s : Side) (n : ℕ) :=
  {t : ℝ | n ≤ t ∧ e.X t = s.select fullTurn 0}

def firstCollision (e : PlaneRay) (s : Side) (n : ℕ) :=
  sInf (e.collisionTimes s n)

def circleWalk (e : PlaneRay) (t : ℝ) :=
  Curve.ofFun fun u => e.intoTarget t (cpt (e.v t + u*fullTurn))

def oneInterval (e : PlaneRay) (p : Seed) (s : Side) (t : ℝ) :=
  let a := e.initial p.ρ t
  let f := e.intoTarget t
  let d := e.circleWalk t
  e.w t - e.v t = s.select fullTurn 0 ∧
    cpt (e.w t) = cpt (e.v t) ∧ a.data.length = 1 ∧
    (∀ x ∈ Ioo (e.v t) (e.v t+fullTurn),
      a.harmonic p.q p.C (cis x) =
        (p.σ-p.a)*x+π*p.σ/2+s.sign*lam p.q) ∧
    ContinuousOn f (closure disc) ∧ d.start = f (cpt (e.w t)) ∧
    d.trace = frontier (e.targetDomain t) ∧ pt 0 ∉ d.trace ∧ d.winds 0 1

def lateCollisions (e : PlaneRay) (p : Seed) (s : Side) :=
  (∀ n, IsLeast (e.collisionTimes s n) (e.firstCollision s n)) ∧
  ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop,
    let t := e.firstCollision s n
    closure (e.targetDomain t) ⊆ pt '' Metric.ball 0 ε ∧
      e.oneInterval p s t

end PlaneRay

/-- 41.1. This uses the signed disk convention of (two banks).
The final display includes the derivative of exp in the physical,
unsigned logarithmic field. The periodic regular term cancels. -/
theorem n41_1 (p : Seed) (hp : p.colliding) :
    p.ρ ∈ Ico (crit p.q) (avoid p.q) ∧
    (∀ s n, RecordStop p.rayLaw PlaneRay.past (fun e => e.firstCollision s n)) ∧
    ExteriorRestart p (entrance p) ∧
    (∀ᵐ x ∂entrance p, ∀ s, x.1.lateCollisions p s) ∧
    ∀ z, p.logOffset (deck 1 z) = p.logOffset z - p.r := by
  sorry

end IGBlueprint
