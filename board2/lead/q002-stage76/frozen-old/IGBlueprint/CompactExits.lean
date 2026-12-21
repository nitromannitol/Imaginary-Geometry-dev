import IGBlueprint.S21Entrance
import IGBlueprint.Windows

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint
/-! Compact exits in general domains. The path contains U as an absolute
real lift, with no normalization at time zero. It is frozen at exit. -/

def insideCompactly (V U : Window) :=
  IsCompact (closure (points V)) ∧ closure (points V) ⊆ points U

def properData (U : Window) (m : ℂ → ℝ) :=
  Greenian U ∧ IsConnected (points U) ∧ 0 ∈ points U ∧ U ≠ ⊤ ∧ Harmonic (points U) m

def exitWindow (V U : Window) :=
  0 ∈ points V ∧ IsConnected (points V) ∧ insideCompactly V U

def plateau (K : Set ℂ) (U : Window) (φ : ℂ → ℝ) (c : ℝ) :=
  smooth φ ∧ HasCompactSupport φ ∧ tsupport φ ⊆ points U ∧
  ∃ V : Set ℂ, IsOpen V ∧ K ⊆ V ∧ EqOn φ (fun _ => c) V

abbrev ExitPair (U : Window) := PlaneRay × Fld U

namespace PlaneRay

def exitTime (e : PlaneRay) (V : Window) := sInf {s | e.η s ∉ points V}
def exitRay (e : PlaneRay) (V : Window) := e.absolute (e.exitTime V)
def exitPath (e : PlaneRay) (V : Window) := e.prefixTo (e.exitTime V)

def stoppedAt (e : PlaneRay) (V : Window) :=
  let t := e.exitTime V
  e.η t ∉ points V ∧ (∀ s < t, e.η s ∈ points V) ∧ e.exitRay V = e

def noLift (e : PlaneRay) (t : ℝ) : PlaneRay :=
  ⟨fun s => fracTurn (e.U t) + (e.U (min s t) - e.U t),
    e.X ∘ min t, e.η ∘ min t⟩

def index (e : PlaneRay) (t : ℝ) :=
  Classical.epsilon fun n : ℤ => e.U t = fracTurn (e.U t) + n*fullTurn

/-- Ground only the smooth source away from the trace. negLap
uses the opposite sign to the source in the cutoff formula. -/
def sourceTerm (e : PlaneRay) (p : Seed) (s : ℝ) (m ψ : ℂ → ℝ) : ℂ → ℝ :=
  (e.outside s).indicator (fun z => -negLap (ψ * (e.mean p s - m)) z)

/-- Off the trace this formula tests the prescribed mean. It makes
no assumption on the missing distribution on a drawn interior. -/
def grounded (e : PlaneRay) (p : Seed) {U : Window} (m : ℂ → ℝ) (s : ℝ) (M : Fld U) :=
  let A := points U \ e.trace s
  e.hasBanks p s ∧ ∀ ψ, plateau (e.trace s) U ψ 1 →
    ∀ φ : Test U, tsupport φ ⊆ A →
      M φ = against (m + ψ*(e.mean p s - m)) φ + greenCov A (e.sourceTerm p s m ψ) φ

end PlaneRay

variable {U : Window}

def exitRestrict (V : Window) (x : ExitPair U) : ExitPair U := (x.1.exitRay V,x.2)

def exitStop (V : Window) (J : Measure (ExitPair U)) (τ : PlaneRay → ℝ) :=
  RecordStop (J.map Prod.fst) PlaneRay.absolute τ ∧ ∀ᵐ x ∂J, τ x.1 ≤ x.1.exitTime V

def ExitPrescription (p : Seed) (m : ℂ → ℝ) (V : Window) (J : Measure (ExitPair U)) :=
  GFF J Prod.snd m ∧
  (∀ᵐ x ∂J, let t := x.1.exitTime V;
             x.1.stoppedAt V ∧ x.1.admissibleTo t ∧ (p.ρ = 0 → x.1.passiveTo t)) ∧
  ∀ τ, exitStop V J τ →
    let H := fun x : ExitPair U => (τ x.1,x.1.absolute (τ x.1))
    ∃ M : ExitPair U → Fld U,
      (∀ᵐ x ∂J, x.1.grounded p m (τ x.1) (M x)) ∧
      GreenGiven J (readSigma J H) Prod.snd M (fun x => points U \ x.1.trace (τ x.1))

def exitJoint (p : Seed) (m : ℂ → ℝ) (V U : Window) : Measure (ExitPair U) :=
  Classical.epsilon (ExitPrescription p m V)

def posterior (J : Measure (ExitPair U)) (τ : PlaneRay → ℝ) :=
  let F := fun x : ExitPair U => (τ x.1,x.1.noLift (τ x.1))
  let B := fun x : ExitPair U => x.1.index (τ x.1)
  ∃ (ν : ℝ × PlaneRay → Measure ℤ) (K : (ℝ × PlaneRay) × ℤ → Measure (Fld U)),
    Given J F B ν ∧ Given J (fun x => (F x,B x)) Prod.snd K ∧
    Given J F Prod.snd (fun z => Measure.sum fun i => ν z {i} • K (z,i))

end IGBlueprint
