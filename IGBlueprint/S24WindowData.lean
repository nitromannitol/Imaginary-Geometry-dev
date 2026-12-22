import IGBlueprint.DiskWindow

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint
/-- Shrinking transverse averages. The n-th test only needs to be
supported in the cap for all sufficiently large n. -/
def smoothReal (f : ℝ → ℝ) := ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) f

def bumpIn (A : Set ℝ) :=
  Classical.epsilon fun f : ℝ → ℝ => smoothReal f ∧ HasCompactSupport f ∧
    tsupport f ⊆ A ∧ (∀ x, 0 ≤ f x) ∧ (∫ x, f x) = 1

def bankTest (U : Window) (ψ : ℝ → ℝ) (n : ℕ) :=
  let d := (2 : ℝ)^n
  asTest U (fun z => ψ z.re * d * bumpIn (Ioo (1/2) 1) (d*z.im))

namespace Opening

def interval (o : Opening) :=
  let δ := Classical.epsilon fun d : ℝ => 0 < d ∧
    ∀ y ∈ Icc (o.x-d) (o.x+d), |y| ∈ Ioo (3*o.R/2) (2*o.R) ∧ y ∉ o.word.marks
  Ioo (o.x-δ) (o.x+δ)

def reads (o : Opening) (q : ℝ) (h : Fld (hCap (2*o.R))) :=
  Tendsto (fun n => h (bankTest _ (bumpIn o.interval) n)) atTop (𝓝 (o.word.heights q o.x))

def quotient (o : Opening) (p : Seed) (h : ModField punctured p.r) :=
  h.inChart (hCap (2*o.R)) o.f (o.correction p.q p.b)

def anchored (o : Opening) (p : Seed) (h : ModField punctured p.r) :=
  Classical.epsilon fun k => reduceField p.r k = o.quotient p h ∧ o.reads p.q k

def planeGraph (o : Opening) (p : Seed) (J : Measure (Radial × ModField punctured p.r)) :=
  o.calibration p.q p.b p.C = 0 ∧
  (∀ᵐ x ∂J, ‖o.inv (x.1.tip (o.time x.1))‖ = o.R ∧
    ∃! k, reduceField p.r k = o.quotient p x.2 ∧ o.reads p.q k) ∧
  o.Law p.q (J.map fun x => (o.cut x.1,o.anchored p x.2))

end Opening

def PlaneWindows (p : Seed) :=
  ∀ τ, RecordStop p.rayLaw PlaneRay.past τ →
    Conditional (entrance p) (fun x => x.1.record p.ρ (τ x.1))
      (fun x => (x.1.inward (τ x.1),x.1.rechart p (τ x.1) x.2))
      (fun z J => ∀ o : Opening, o.a = z.2.2 → o.valid → o.unforced → o.planeGraph p J)

end IGBlueprint
