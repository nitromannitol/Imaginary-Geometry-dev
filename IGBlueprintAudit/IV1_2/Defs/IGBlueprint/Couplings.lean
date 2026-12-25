import IGBlueprintAudit.IV1_2.Defs.IGBlueprint.Fields

/-! Copies from `IGBlueprint/Couplings.lean`: the declarations which the statement uses. -/

set_option autoImplicit false

section

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint

variable {Ω : Type} [mΩ : MeasurableSpace Ω]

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
