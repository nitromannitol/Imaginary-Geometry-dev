import IGBlueprint.Lib.N5_3LiftCompare

/-! Common order supplies the escape path required by the relative-index argument. -/

set_option autoImplicit false

noncomputable section

open Set Topology

namespace IGBlueprint.Lib.N5_3LiftOrder

open IGBlueprint IGBlueprint.Lib.N4_2 IGBlueprint.Lib.N5_3LiftBase IGBlueprint.Lib.N5_3LiftCompare

/-- For two simple round-disk chords visiting their intersection in the same order,
normalized forward-secant arguments agree at every pair of common ordered points.
The future of the first chord from the second common point misses both prefixes. -/
theorem secant_lifts_agree_of_common_order {γ₁ γ₂ : ℝ → ℂ} {a₁ a₂ : ℝ × ℝ → ℝ}
    (hγ₁ : ContinuousOn γ₁ (Icc 0 1)) (hγ₂ : ContinuousOn γ₂ (Icc 0 1))
    (hi₁ : InjOn γ₁ (Icc 0 1)) (hi₂ : InjOn γ₂ (Icc 0 1))
    (h₀₁ : γ₁ 0 = -1) (h₀₂ : γ₂ 0 = -1) (h₁₁ : γ₁ 1 = 1) (h₁₂ : γ₂ 1 = 1)
    (hd₁ : ∀ t ∈ Icc 0 1, ‖γ₁ t‖ ≤ 1) (hd₂ : ∀ t ∈ Icc 0 1, ‖γ₂ t‖ ≤ 1)
    (ha₁ : ContinuousOn a₁ orderedTriangle) (ha₂ : ContinuousOn a₂ orderedTriangle)
    (ha₁' : ∀ p ∈ orderedTriangle, ArgOf (a₁ p) (secant γ₁ p))
    (ha₂' : ∀ p ∈ orderedTriangle, ArgOf (a₂ p) (secant γ₂ p))
    (ha₀₁ : a₁ (0, 1) = 0) (ha₀₂ : a₂ (0, 1) = 0)
    (horder : ∀ u₁ ∈ Icc (0 : ℝ) 1, ∀ u₂ ∈ Icc (0 : ℝ) 1,
      ∀ v₁ ∈ Icc (0 : ℝ) 1, ∀ v₂ ∈ Icc (0 : ℝ) 1,
      γ₁ u₁ = γ₂ u₂ → γ₁ v₁ = γ₂ v₂ → u₁ < v₁ → u₂ < v₂)
    {s₁ t₁ s₂ t₂ : ℝ} (hst₁ : (s₁,t₁) ∈ orderedTriangle) (hst₂ : (s₂,t₂) ∈ orderedTriangle)
    (hs : γ₁ s₁ = γ₂ s₂) (ht : γ₁ t₁ = γ₂ t₂) : a₁ (s₁,t₁) = a₂ (s₂,t₂) := by
  let τ : ℝ → ℝ := fun u => t₁ + (1-t₁)*u
  have hτ (u : ℝ) (hu : u ∈ Icc 0 1) : τ u ∈ Icc t₁ 1 := by
    have ht' : 0 ≤ 1-t₁ := sub_nonneg.2 hst₁.2.2
    change t₁ ≤ t₁ + (1-t₁)*u ∧ t₁ + (1-t₁)*u ≤ 1
    exact ⟨by linarith [mul_nonneg ht' hu.1], by nlinarith [mul_le_mul_of_nonneg_left hu.2 ht']⟩
  have hτ' (u : ℝ) (hu : u ∈ Icc 0 1) : τ u ∈ Icc 0 1 :=
    ⟨hst₁.1.trans (hst₁.2.1.le.trans (hτ u hu).1), (hτ u hu).2⟩
  have hcτ : Continuous τ := by unfold τ; fun_prop
  have hs₁ : s₁ ∈ Icc (0 : ℝ) 1 := ⟨hst₁.1, hst₁.2.1.le.trans hst₁.2.2⟩
  have hs₂ : s₂ ∈ Icc (0 : ℝ) 1 := ⟨hst₂.1, hst₂.2.1.le.trans hst₂.2.2⟩
  refine secant_lifts_agree_of_escape hγ₁ hγ₂ hi₁ hi₂ h₀₁ h₀₂ h₁₁ h₁₂ hd₁ hd₂
    ha₁ ha₂ ha₁' ha₂' ha₀₁ ha₀₂ hst₁ hst₂ hs ht (escape := γ₁ ∘ τ)
    (hγ₁.comp hcτ.continuousOn hτ') ?_ ?_ ?_ ?_
  · simp [τ]
  · simp [τ, show t₁ + (1-t₁) = 1 by ring, h₁₁]
  · intro u hu v hv he
    have hu' : u ∈ Icc (0 : ℝ) 1 := ⟨hu.1, hu.2.trans hs₁.2⟩
    have eq := hi₁ (hτ' v hv) hu' he
    have hlt := hst₁.2.1.trans_le (hτ v hv).1
    linarith [hu.2]
  · intro u hu v hv he
    have hu' : u ∈ Icc (0 : ℝ) 1 := ⟨hu.1, hu.2.trans hs₂.2⟩
    exact (not_lt_of_ge hu.2) (horder s₁ hs₁ s₂ hs₂ (τ v) (hτ' v hv) u hu' hs he
      (hst₁.2.1.trans_le (hτ v hv).1))

end IGBlueprint.Lib.N5_3LiftOrder
