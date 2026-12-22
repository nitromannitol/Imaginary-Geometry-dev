import IGBlueprint.S24WindowData
import IGBlueprint.Gauges

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint
/-! Joint sampling at prescribed seeds and angles. A ray is stored
in centered coordinates as a consistent sequence of stopped lifts.
Unless explicitly stated, the input field h is the regular field. -/

def around (U : Window) (z : ℂ) :=
  if U = ⊤ then ⊤ else win {w | w+z ∈ points U}

def moveField {U : Window} (V : Window) (z : ℂ) (c : ℝ) (h : Fld U) :=
  pullAdd V (fun w => w+z) (fun _ => c) h

def PlaneRay.addIndex (e : PlaneRay) (i : ℤ) : PlaneRay :=
  ⟨fun s => e.U s + i*fullTurn, e.X, e.η⟩

def PlaneRay.sequence (e : PlaneRay) : Ray :=
  fun i => e.exitRay (exhauster ⊤ i)

/-- Read the bank at time zero of the two-sided clock in the actual
representative. A change by r in that field changes the lift by one. -/
def PlaneRay.aligned (e : PlaneRay) (p : Seed) (h : PlaneField) :=
  let f := localCoord (e.inv 0)
  let k := pullAdd punctured f (fun z => -e.chartTerm p 0 (f z)) h
  let a := e.lifted p.ρ 0
  (∃ o : Opening, o.a = a ∧ o.valid ∧ o.unforced) ∧
  ∀ o : Opening, o.a = a → o.valid → o.unforced →
    o.reads p.q (pullAdd (hCap (2*o.R)) o.f (o.correction p.q p.b) k)

def Background.fits (b : Background) (p : Seed) :=
  b.valid ∧ IsConnected (points b.U) ∧ (b.U = ⊤ → b.gauge = .turns p.r)

variable {Ω ι : Type} [MeasurableSpace Ω]

def RaySample (b : Background) (p : Seed) (P : Measure Ω) (z : ℂ) (θ : ℝ)
    (h : Ω → Fld b.U) (γ : Ω → Ray) :=
  z ∈ points b.U ∧ AEMeasurable γ P ∧
  let c := θ*p.σ
  if b.U = ⊤ then
    let H := fun x => moveField ⊤ z c (h x)
    ∃ e : Ω → PlaneRay,
      HasLawOn P (fun x => (e x,reduceField p.r (H x))) (entrance p) ∧
      ∀ᵐ x ∂P, ∃ i : ℤ, ((e x).addIndex i).aligned p (H x) ∧
        γ x = ((e x).addIndex i).sequence
  else
    let V := around b.U z
    HasLawOn P (fun x => (γ x,moveField V z c (h x)))
      (maximal p V (fun w => b.m (w+z)+c))

def RayFamily (b : Background) (p : Seed) (P : Measure Ω) (z : ι → ℂ) (θ : ι → ℝ)
    (h : Ω → Fld b.U) (γ : Ω → ι → Ray) :=
  b.fits p ∧ IsProbabilityMeasure P ∧ HasLawOn P h b.law ∧
  (∀ i, RaySample b p P (z i) (θ i) h (fun x => γ x i)) ∧ IndependentOver P h γ

def OrdinaryFamily (b : Background) (k : ℝ) (P : Measure Ω) (z : ι → ℂ) (θ : ι → ℝ)
    (h : Ω → Fld b.U) (γ : Ω → ι → Ray) :=
  flowing k ∧ RayFamily b (.flow k 0 0) P z θ h γ

namespace Ray

def endTime (U : Window) (γ : Ray) (n : ℕ) := (γ n).exitTime (exhauster U n)

def live (U : Window) (γ : Ray) (t : ℝ) := ∃ n, t ≤ endTime U γ n

def atClock (U : Window) (γ : Ray) (t : ℝ) :=
  (γ (sInf {n | t ≤ endTime U γ n})).absolute t

def atPoint (U : Window) (z : ℂ) (γ : Ray) (t : ℝ) :=
  (atClock (around U z) γ t).η t + z

def front (U : Window) (z : ℂ) (γ : Ray) (t : ℝ) :=
  ((atClock (around U z) γ t).prefixTo t).map (translate z)

def geometry (U : Window) (z : ℂ) (γ : Ray) : OpenPath :=
  fun i => (code (around U z) γ i).map (translate z)

def rangeAt (U : Window) (z : ℂ) (γ : Ray) :=
  ⋃ i, (geometry U z γ i).finiteTrace

def limitPath (U : Window) (z : ℂ) (γ : Ray) :=
  Classical.epsilon fun c : Curve => directedLimit atTop (geometry U z γ) c

def escapes (U : Window) (z : ℂ) (γ : Ray) :=
  ∀ L ⊆ points U, IsCompact L → ∃ i, ∀ t, live (around U z) γ t →
    endTime (around U z) γ i < t → atPoint U z γ t ∉ L

def addIndex (γ : Ray) (i : ℤ) : Ray := fun n => (γ n).addIndex i

end Ray

end IGBlueprint
