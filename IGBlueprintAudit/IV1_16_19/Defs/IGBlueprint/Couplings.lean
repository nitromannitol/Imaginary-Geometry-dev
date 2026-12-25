import IGBlueprintAudit.IV1_16_19.Defs.IGBlueprint.Fields

/-! Copies from `IGBlueprint/Couplings.lean`: the declarations which the statement uses. -/

set_option autoImplicit false

section

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint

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

def FieldGraph (q : ℝ) (w : Word) (G : HField → Curve) : Prop :=
  Measurable G ∧ ∀ᵐ p ∂paired q w, G p.2 = p.1

def graphPath (q : ℝ) (w : Word) : HField → Curve := Classical.epsilon (FieldGraph q w)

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

end IGBlueprint

end

end
