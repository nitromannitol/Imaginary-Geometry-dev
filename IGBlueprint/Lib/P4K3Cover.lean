import IGBlueprint.S43Landing
import IGBlueprint.Lib.N27_3ShoreDefs

/-! IG IV, P4, statement (1): the covering of a stretch of a boundary line by one ray
from a dense start, as a stretch shared by the two passages. Statement only; proof to follow. -/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped Real unitInterval NNReal ENNReal

namespace IGBlueprint.Lib.P4K3

open IGBlueprint.Lib.N27_3 (startField)

/-- P4, statement (1): almost surely, before each stretch of the boundary line from `x`
inside the half plane, one ray from a dense start comes from near the beginning of the
stretch and then follows the line. The line is `t ↦ a.η t + x` for the stage `a`. -/
theorem cover_shared (k x θ : ℝ) (b : Steps) (z : ℕ → ℂ) (hk : flowing k) (hb : b.valid)
    (hr : (b.word k x θ).ready) (hz : denseList hWin z) :
    ∀ᵐ h ∂b.law, let a := sampleStage (k, b.word k x θ, startField k x θ h)
      ∀ r u v : ℝ≥0, r < u → u < v → (v : ℝ≥0∞) < a.life →
      a.η '' Icc r v ⊆ H → ∀ O ∈ 𝓝 (a.η r + (x : ℂ)),
      ∃ i, ∃ s ∈ Ioo r u, ∃ clk : ℝ → ℝ, ∃ t₁ t₂ : ℝ, t₁ < t₂ ∧
        Iic t₂ ⊆ (Passage.ray hWin (z i) (halfRay k θ b (z i) h) k θ).I ∧
        (∀ t ≤ t₁, (Passage.ray hWin (z i) (halfRay k θ b (z i) h) k θ).pos t ∈ O) ∧
        StrictMonoOn clk (Icc t₁ t₂) ∧ ContinuousOn clk (Icc t₁ t₂) ∧ clk t₁ = s ∧ clk t₂ = v ∧
        ∀ t ∈ Icc t₁ t₂, (Passage.ray hWin (z i) (halfRay k θ b (z i) h) k θ).pos t
          = a.η (clk t).toNNReal + (x : ℂ) := by
  sorry

end IGBlueprint.Lib.P4K3
