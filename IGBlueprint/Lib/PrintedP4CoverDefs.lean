import IGBlueprint.Capacity
import IGBlueprint.HalfRays
import IGBlueprint.Boundary
import IGBlueprint.GateLines
import IGBlueprint.Arrivals
import IGBlueprint.Lib.N27_3ShoreDefs

/-!
# IG IV, P4: the covering of a boundary line by rays from a dense start

`CoverShared` is used both for Theorem 1.8 and for Theorem 1.9, as a premise.
-/

set_option autoImplicit false

noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.PrintedIV

open IGBlueprint
open IGBlueprint.Lib.N27_3 (startField)

/-- Every visit of a boundary line to the domain is joined by a ray from the dense list, which follows
the line. -/
def CoverShared : Prop :=
  ∀ (k x θ : ℝ) (b : Steps) (z : ℕ → ℂ), flowing k → b.valid → (b.word k x θ).ready →
    denseList hWin z →
    ∀ᵐ h ∂b.law, let a := sampleStage (k, b.word k x θ, startField k x θ h)
      ∀ r u v : ℝ≥0, r < u → u < v → (v : ℝ≥0∞) < a.life →
      a.η '' Icc r v ⊆ H → ∀ O ∈ 𝓝 (a.η r + (x : ℂ)),
      ∃ i, ∃ s ∈ Ioo r u, ∃ clk : ℝ → ℝ, ∃ t₁ t₂ : ℝ, t₁ < t₂ ∧
        Iic t₂ ⊆ (Passage.ray hWin (z i) (halfRay k θ b (z i) h) k θ).I ∧
        (∀ t ≤ t₁, (Passage.ray hWin (z i) (halfRay k θ b (z i) h) k θ).pos t ∈ O) ∧
        StrictMonoOn clk (Icc t₁ t₂) ∧ ContinuousOn clk (Icc t₁ t₂) ∧ clk t₁ = s ∧ clk t₂ = v ∧
        ∀ t ∈ Icc t₁ t₂, (Passage.ray hWin (z i) (halfRay k θ b (z i) h) k θ).pos t
          = a.η (clk t).toNNReal + (x : ℂ)

end IGBlueprint.PrintedIV
