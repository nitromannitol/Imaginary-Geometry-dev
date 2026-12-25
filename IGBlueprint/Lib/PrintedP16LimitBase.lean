import IGBlueprint.Lib.N29_7TerminalGreen

/-! The first three statements of the limit lemma. -/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology QuantumZipper QuantumZipper.K3
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.PrintedIV.Limit

/-- Increasing closed connected sets, the first with two points.  They share a point. -/
def Continua (K : ℕ → Set ℂ) : Prop :=
  (∀ n, IsClosed (K n) ∧ IsConnected (K n)) ∧ Monotone K ∧ (K 0).Nontrivial

/-! ## The limit lemma -/

/-- 1. A vector of all the complements belongs to the complement of the closure of the union. -/
def SynthStmt : Prop :=
  ∀ (D : Set ℂ), IsOpen D → ∀ K : ℕ → Set ℂ, Continua K → ∀ x : GradSpace univ,
    (∀ n, x ∈ gradClosure univ (zeroSpace (D \ K n))) →
    x ∈ gradClosure univ (zeroSpace (D \ closure (⋃ n, K n)))

/-- 2. The Green variances converge. -/
def GreenLimitStmt : Prop :=
  ∀ (D : Set ℂ), IsOpen D → ∀ K : ℕ → Set ℂ, Continua K → ∀ φ : ℂ → ℝ,
    Continuous φ → HasCompactSupport φ →
    Tendsto (fun n => greenCov (D \ K n) φ φ) atTop
      (𝓝 (greenCov (D \ closure (⋃ n, K n)) φ φ))

/-- 3. Gaussian conditional laws along increasing information. -/
def CharLimitStmt : Prop :=
  ∀ (Ω : Type) [mΩ : MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P] (X : Ω → ℝ),
    AEMeasurable X P → ∀ G : ℕ → MeasurableSpace Ω, Monotone G → (∀ n, G n ≤ mΩ) →
  ∀ (Z v : ℕ → Ω → ℝ) (w : Ω → ℝ), (∀ n, AEMeasurable (Z n) P) → (∀ n, AEMeasurable (v n) P) →
    (∀ n x, 0 ≤ v n x) → (∀ᵐ x ∂P, Tendsto (fun n => v n x) atTop (𝓝 (w x))) →
    (∀ (c : ℝ) (n : ℕ), condExp (G n) P (fun x => cis (c * X x)) =ᵐ[P]
      fun x => charGaussian (c * Z n x) (c ^ 2 * v n x)) →
  ∃ z : Ω → ℝ, AEStronglyMeasurable[⨆ n, G n] z P ∧
    (∀ᵐ x ∂P, Tendsto (fun n => Z n x) atTop (𝓝 (z x))) ∧
    ∀ c : ℝ, condExp (⨆ n, G n) P (fun x => cis (c * X x)) =ᵐ[P]
      fun x => charGaussian (c * z x) (c ^ 2 * w x)

end IGBlueprint.PrintedIV.Limit
