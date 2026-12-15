import IGBlueprint.Fields

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint

/-! The signed half-plane experiment. Freeze the capacity paths only in
the completed law, after proving existence of limits. -/

variable {Ω : Type} [mΩ : MeasurableSpace Ω]

def SignedCoupling (q : ℝ) (w : Word) (P : Measure Ω) (F : Filtration ℝ≥0 mΩ)
    (X : Ω → Stage) (B : ℝ≥0 → Ω → ℝ) (h : Ω → HField) : Prop :=
  IsProbabilityMeasure P ∧
  InteractingSLE.IsOptionalHullCoupling q w.xL w.xR w.ρL w.ρR P F (fun t ω => (X ω).W t)
    (fun i t ω => (X ω).toDrive.left w i t) (fun i t ω => (X ω).toDrive.right w i t)
    B (fun ω => (X ω).life) h ∧
  ∀ᵐ ω ∂P, InteractingSLE.IsGeneratingTrace (X ω).W (X ω).life (X ω).η

def CompletedCoupling (q : ℝ) (w : Word) (P : Measure Ω)
    (X : Ω → Stage) (h : Ω → HField) : Prop :=
  Measurable X ∧ (∃ F B, SignedCoupling q w P F X B h) ∧
    ∀ᵐ ω ∂P, (X ω).toDrive.frozen w ∧ (X ω).generated

def IsCoupledLaw (q : ℝ) (w : Word) (μ : Measure (Stage × HField)) : Prop :=
  ∃ (e : Experiment) (X : e.space → Stage) (h : e.space → HField),
    CompletedCoupling q w e.law X h ∧ HasLawOn e.law (fun ω => (X ω, h ω)) μ

def coupled (q : ℝ) (w : Word) := Classical.epsilon (IsCoupledLaw q w)

def paired (q : ℝ) (w : Word) : Measure (Curve × HField) :=
  (coupled q w).map fun a => (a.1.path, a.2)

def PathOf (q : ℝ) (w : Word) (P : Measure Ω) (h : Ω → HField) (c : Ω → Curve) : Prop :=
  HasLawOn P (fun ω => (c ω,h ω)) (paired q w)

def FieldGraph (q : ℝ) (w : Word) (G : HField → Curve) : Prop :=
  Measurable G ∧ ∀ᵐ p ∂paired q w, G p.2 = p.1

def graphPath (q : ℝ) (w : Word) : HField → Curve := Classical.epsilon (FieldGraph q w)

def RecordedDrive (w : Word) (X : Ω → Stage) : Prop :=
  InteractingSLE.IsMeasurableKilledDriving (fun t ω => (X ω).W t)
    (fun i t ω => (X ω).toDrive.left w i t)
    (fun i t ω => (X ω).toDrive.right w i t) (fun ω => (X ω).life)

def driveInfo (P : Measure Ω) (w : Word) (X : Ω → Stage) (r : RecordedDrive w X) :=
  InteractingSLE.drivingFiltration P
    (W := fun t ω => (X ω).W t)
    (VL := fun i t ω => (X ω).toDrive.left w i t)
    (VR := fun i t ω => (X ω).toDrive.right w i t)
    (ζ := fun ω => (X ω).life) r

def Announced (P : Measure Ω) (F : Filtration ℝ≥0 mΩ) (T : Ω → ℝ≥0∞) : Prop :=
  ∃ R : ℕ → Ω → ℝ≥0∞, (∀ n, IsStoppingTime F (R n)) ∧
    (∀ᵐ ω ∂P, Monotone (fun n => R n ω) ∧ (∀ n : ℕ, R n ω < T ω ∧ R n ω ≤ n) ∧
      Tendsto (fun n => R n ω) atTop (𝓝 (T ω)))

def Drive.finiteLimits (a : Drive) (w : Word) : Prop :=
  ∀ t : ℝ≥0, 0 < t → (t : ℝ≥0∞) = a.life →
    (∃ l, Tendsto a.W (𝓝[<] t) (𝓝 l)) ∧
    ∀ s i, i < (w.atSide s).length → ∃ l, Tendsto (a.V s i) (𝓝[<] t) (𝓝 l)

def chordPoisson (a : Drive) (t : ℝ≥0) (z : ℂ) : ℝ :=
  if (t : ℝ≥0∞) < a.life ∧ z ∈ H \ a.hull t then -2 * ((a.centered t z)⁻¹).im else 0

def against (f g : ℂ → ℝ) : ℝ := ∫ z, f z * g z

/-- Predictable moving averages, initially 0. Mesh 1/(n+1), horizon n+1.
At a stop τ take each Brownian increment up to τ. -/
def predictableSum (p : Ω → ℝ≥0 → ℝ) (B : ℝ≥0 → Ω → ℝ)
    (τ : Ω → ℝ≥0∞) (n : ℕ) (ω : Ω) : ℝ :=
  let δ := ((n : ℝ)+1)⁻¹
  let Δ := fun i : ℕ => (i : ℝ) * δ
  let b := fun i => B (min (τ ω) (↑(Δ i).toNNReal : ℝ≥0∞)).toNNReal ω
  ∑ i ∈ Finset.range ((n+1)^2),
    ((∫ t in (Δ (i-1))..(Δ i), p ω t.toNNReal) / δ) * (b (i+1) - b i)

/-- The sign in (2) is negative. Bracket tested by polarization. -/
def FieldMartAt {U : Window} (P : Measure Ω) (B : ℝ≥0 → Ω → ℝ) (τ : Ω → ℝ≥0∞)
    (p : Ω → ℝ≥0 → ℂ → ℝ) (m : ℂ → ℝ) (A : Ω → Set ℂ) (M : Ω → Fld U) : Prop :=
  (∀ φ : Test U, TendstoInMeasure P
    (predictableSum (fun ω t => against (p ω t) φ) B τ) atTop
    (fun ω => against m φ - M ω φ)) ∧
  ∀ φ ψ : Test U, ∀ᵐ ω ∂P,
    (∫ t in (0 : ℝ)..(τ ω).toReal, against (p ω t.toNNReal) φ * against (p ω t.toNNReal) ψ) =
      greenCov (points U) φ ψ - greenCov (A ω) φ ψ

def AtChordStop (P : Measure Ω) (G : MeasurableSpace Ω) (q : ℝ) (w : Word)
    (X : Ω → Stage) (h : Ω → HField) (B : ℝ≥0 → Ω → ℝ) (τ : Ω → ℝ≥0∞) : Prop :=
  letI := mΩ
  let K := fun ω => H ∩ (X ω).track (τ ω).toNNReal
  let A := fun ω => H \ K ω
  HLocal P G h K ∧ HLocal P G h (fun ω => (X ω).toDrive.hull (τ ω).toNNReal) ∧
  ProjectionTest P G h (w.mean q) A ∧
  ∃ M : Ω → HField, GreenGiven P G h M A ∧
    FieldMartAt P B τ (fun ω => chordPoisson (X ω).toDrive) (w.mean q) A M

end IGBlueprint
