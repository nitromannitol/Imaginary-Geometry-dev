import IGBlueprint.S43Landing

/-! IG IV, P4, statement (1): the covering of a stretch of the boundary line by one ray
from a dense start, as a stretch shared by the two passages. Statement only; proof to follow. -/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped Real unitInterval NNReal ENNReal

namespace IGBlueprint.Lib.P4K3

/-- P4, statement (1): almost surely, before each stretch of the boundary line inside the
half plane, one ray from a dense start comes from near the beginning of the stretch and then
follows the line. -/
theorem cover_shared (k θ : ℝ) (b : Steps) (z : ℕ → ℂ) (hk : flowing k) (hb : b.valid)
    (hr : (b.word k 0 θ).ready) (hz : denseList hWin z) :
    ∀ᵐ h ∂b.law, ∀ r u v : ℝ≥0, r < u → u < v → (v : ℝ≥0∞) < (boundarySample k θ b h).life →
      (boundarySample k θ b h).η '' Icc r v ⊆ H → ∀ O ∈ 𝓝 ((boundarySample k θ b h).η r),
      ∃ i, ∃ s ∈ Ioo r u, ∃ σ : ℝ → ℝ, ∃ t₁ t₂ : ℝ, t₁ < t₂ ∧
        Iic t₂ ⊆ (Passage.ray hWin (z i) (halfRay k θ b (z i) h) k θ).I ∧
        (∀ t ≤ t₁, (Passage.ray hWin (z i) (halfRay k θ b (z i) h) k θ).pos t ∈ O) ∧
        StrictMonoOn σ (Icc t₁ t₂) ∧ ContinuousOn σ (Icc t₁ t₂) ∧ σ t₁ = s ∧ σ t₂ = v ∧
        ∀ t ∈ Icc t₁ t₂, (Passage.ray hWin (z i) (halfRay k θ b (z i) h) k θ).pos t
          = (boundarySample k θ b h).η (σ t).toNNReal := by
  sorry

end IGBlueprint.Lib.P4K3
