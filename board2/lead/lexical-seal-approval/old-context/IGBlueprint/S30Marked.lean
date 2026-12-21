import IGBlueprint.S30Access
import IGBlueprint.Capacity

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint
/-! Integer coordinates at stopped labelled records. The plane
section always uses the first requested positive cursor. -/

variable {n m : ℕ} {Ω : Type} [MeasurableSpace Ω]

structure SurveyRun (d : Survey n) (m : ℕ) (Ω : Type) where
  h : Ω → Fld d.b.U
  γ : Ω → Fin n → Ray
  s : Ω → Schedule n m

namespace SurveyRun

variable {d : Survey n} (r : SurveyRun d m Ω)

def record (e : Disclosure) (x : Ω) := Schedule.record d.b.U d.z (r.γ x) (r.s x) e
def Z := r.record .geometric
def R := r.record .all
def complement (x : Ω) := Schedule.outside d.b.U d.z (r.γ x) (r.s x)
def positive := {x | Schedule.positive (r.s x)}
def active (x : Ω) (i : Fin m) := (r.s x i).atCut ≠ .seed

def origin (x : Ω) := Request.origin d.b.U d.z (r.γ x) (List.ofFn (r.s x))

def J (x : Ω) (i : Fin m) :=
  if r.active x i then (r.s x i).index d.b.U d.z (r.γ x) - r.origin x else 0

def field (x : Ω) := shift (r.h x) (-(r.origin x : ℝ)*d.p.r)

def geometric (P : Measure Ω) := Schedule.adapted d.b.U d.z P r.γ r.s .geometric

/-- In an integer-dependent schedule the *previous* answers may
be used. The current unfolding is available as geometry. -/
def held (P : Measure Ω) :=
  Schedule.adapted d.b.U d.z P r.γ r.s .all ∧
  ∀ j : Fin m,
    let I := fun x => (r.s x j).label
    let c := fun x => (r.s x j).atCut
    let old := fun x => Request.report d.b.U d.z (r.γ x) ((List.ofFn (r.s x)).take j.val) .all
    let now := fun x t => Request.report d.b.U d.z (r.γ x) [⟨I x,.cut t,false⟩] .geometric
    ∀ t, Known P (observed (fun x => (old x, now x t)))
      {x | (c x).byTime (around d.b.U (d.z (I x))) (r.γ x (I x)) t}

def legal (P : Measure Ω) :=
  d.samples P r.h r.γ ∧ (r.geometric P ∨ r.held P)

def compact (P : Measure Ω) := ∀ᵐ x ∂P, Schedule.noFull (r.s x)

def pairData (i j : Fin m) (x : Ω) :=
  Request.report d.b.U d.z (r.γ x) [r.s x i,r.s x j] .geometric

def commonSeed (P : Measure Ω) :=
  ∀ i j, Recovers P (r.pairData i j) (fun x =>
    if r.active x i ∧ r.active x j ∧ d.z (r.s x i).label = d.z (r.s x j).label
    then r.J x i - r.J x j else 0)

def marked (P : Measure Ω) (M : Ω → Fld d.b.U) :=
  let P₁ := P.restrict r.positive
  let P₀ := P.restrict r.positiveᶜ
  AEMeasurable r.Z P ∧ Recovers P r.Z r.complement ∧
  Recovers P r.R (fun x => (r.Z x,r.J x)) ∧ Recovers P (fun x => (r.Z x,r.J x)) r.R ∧
  Recovers P₁ r.R M ∧ (∀ᵐ x ∂P₁, HarmonicDist (M x) (points (r.complement x))) ∧
  GreenGiven P₁ (readSigma P₁ r.R) r.field M (points ∘ r.complement) ∧
  P₀.map (fun x => (r.R x,r.h x)) = (P₀.map r.R).prod d.b.law

end SurveyRun

/-- 30.2. Only the marked record remains in the Gaussian kernel.
The relative integer for two positive observations from the same
seed is measured even on the geometric record of those two alone. -/
theorem n30_2 {d : Survey n} (P : Measure Ω) (r : SurveyRun d m Ω)
    (hr : r.legal P) (hc : r.compact P) :
    (∃ M, r.marked P M) ∧ r.commonSeed P := by
  sorry

end IGBlueprint
