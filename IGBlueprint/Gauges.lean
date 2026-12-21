import IGBlueprint.S22Data

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint
/-! Common coordinates for joint observations with or without a
height quotient. Storing canonical representatives in Fld U lets
one test equality of restrictions without varying the target type. -/

inductive Gauge
  | absolute
  | constants
  | turns (r : ℝ)
deriving Inhabited

namespace Gauge

def plane : Gauge → Prop
  | absolute => False
  | constants => True
  | turns r => 0 < r

variable {U : Window}

def pin (g : Gauge) (h : Fld U) : Fld U :=
  match g with
  | absolute => h
  | constants => shift h (-h (unitTest U))
  | turns r => (reduceField r h).rep

def localize (g : Gauge) (V : Window) (h : Fld U) := g.pin (restrictField V h)

def properLaw (g : Gauge) (U : Window) (m : ℂ → ℝ) (V : Window) :=
  (gffLaw U m).map (g.localize V)

def planeLaw (g : Gauge) (V : Window) :=
  let r := match g with | turns r => r | _ => 1
  (wpField r).map (fun h => g.localize V h.rep)

def frequencies (g : Gauge) (φ : Test U) :=
  match g with
  | absolute => True
  | constants => mass φ = 0
  | turns r => resonant r φ

end Gauge

structure Background where
  U : Window
  m : ℂ → ℝ
  gauge : Gauge

namespace Background

def proper (U : Window) (m : ℂ → ℝ) : Background := ⟨U,m,.absolute⟩
def plane (r : ℝ) : Background := ⟨⊤,fun _ => 0,.turns r⟩

def valid (b : Background) :=
  (Greenian b.U ∧ b.U ≠ ⊤ ∧ Harmonic (points b.U) b.m ∧ b.gauge = .absolute) ∨
  (b.U = ⊤ ∧ b.m = 0 ∧ b.gauge.plane)

def law (b : Background) : Measure (Fld b.U) :=
  if b.U = ⊤ then b.gauge.planeLaw b.U else gffLaw b.U b.m

/-- Store the relatively closed set by its open complement inside U. -/
def wall (b : Background) (A : Window) := points b.U \ points A

def allowed (b : Background) (A : Window) :=
  A ≤ b.U ∧ (b.U = ⊤ → LQGMetric.ZBAdmissible A)

end Background

variable {Ω : Type} [mΩ : MeasurableSpace Ω] {Y : Type} [MeasurableSpace Y]

def Recorded {X : Type} [MeasurableSpace X] (P : Measure Ω)
    (G : MeasurableSpace Ω) (X₁ : Ω → X) :=
  letI := mΩ
  AEMeasurable X₁ P ∧ ∀ B, MeasurableSet B → Known P G (X₁ ⁻¹' B)

/-- The two mean lifts used in a comparison are consistent when
each residual h-M is an *absolute* grounded field in this same pin.
Only the mean up to the indicated gauge need be known at observation. -/
def SplitMean (b : Background) (P : Measure Ω) (G : MeasurableSpace Ω)
    (h : Ω → Fld b.U) (A : Ω → Window) (M : Ω → Fld b.U) :=
  letI := mΩ
  Recorded P G A ∧ AEMeasurable M P ∧ Recorded P G (b.gauge.pin ∘ M) ∧
  (∀ᵐ x ∂P, HarmonicDist (M x) (points (A x))) ∧
  GreenGiven P G (fun x => h x - M x) (fun _ => 0) (points ∘ A)

def LocalMean (b : Background) (P : Measure Ω) (h : Ω → Fld b.U)
    (A : Ω → Window) (M : Ω → Fld b.U) :=
  SplitMean b P (readSigma P (fun x => (A x,b.gauge.pin (M x)))) h A M

/-- A representation of the joint law. One may use an extension
of the original experiment. -/
def LocalExperiment (b : Background) (P : Measure Ω)
    (h : Ω → Fld b.U) (A : Ω → Window) :=
  ∃ (e : Experiment) (h' M : e.space → Fld b.U) (A' : e.space → Window),
    HasLawOn e.law (fun x => (h' x,A' x)) (P.map (fun x => (h x,A x))) ∧
    LocalMean b e.law h' A' M

/-- Containment is tested on the original law. No renormalization
by the probability of the containment event. -/
def Containment (b : Background) (P : Measure Ω)
    (h : Ω → Fld b.U) (A : Ω → Window) :=
  ∀ O ≤ b.U, ∀ B : Set Window, MeasurableSet B →
    let E := {x | b.wall (A x) ⊆ points O ∧ A x ∈ B}
    let Y := E.indicator (fun _ => (1 : ℝ))
    condExp (readSigma P h) P Y =ᵐ[P]
      condExp (readSigma P (b.gauge.localize O ∘ h)) P Y

def IndependentOver {ι X : Type} [MeasurableSpace X] (P : Measure Ω)
    (h : Ω → Y) (Z : Ω → ι → X) :=
  Conditional P h Z (fun _ ν => iIndepFun (fun i z => z i) ν)

def leaveOpen {ι : Type} (U : Window) (A : ι → Window) :=
  win (points U ∩ ⋂ i, points (A i))

end IGBlueprint
