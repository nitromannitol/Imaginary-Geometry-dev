import IGBlueprint.Lib.N21_1PairPathwise
import IGBlueprint.Lib.N21_1PairRadialMarkedCorner

set_option autoImplicit false
noncomputable section

open Set Filter Topology MeasureTheory ProbabilityTheory InteractingSLE
open scoped NNReal ENNReal Real

namespace IGBlueprint.Lib.N21_1Pair

/-- Global pathwise uniqueness for every frozen ordered labelled word.
Both endpoint contact groups and all other marked angles are included. -/
theorem radial_pathwise_same_brownian {Ω : Type} [mΩ : MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {F : Filtration ℝ≥0 mΩ}
    {q μ : ℝ} (hq : 0 < q) {a : CircleWord}
    {X₁ X₂ : Ω → Radial} {B : ℝ≥0 → Ω → ℝ}
    (hB : IsFilteredBrownianReal F B P) (hBc : ∀ ω, Continuous (B · ω)) (hB₀ : ∀ ω, B 0 ω=0)
    (hX₁ : Adapted F (fun t ω => (X₁ ω).past t)) (hX₂ : Adapted F (fun t ω => (X₂ ω).past t))
    (hs₁ : ∀ᵐ ω ∂P, (X₁ ω).solves q μ a (B · ω))
    (hs₂ : ∀ᵐ ω ∂P, (X₂ ω).solves q μ a (B · ω))
    (hnull : ∀ S : Set Ω, MeasurableSet S → P S=0 → MeasurableSet[F 0] S) :
    X₁ =ᵐ[P] X₂ := by
  classical
  by_cases hk : a.killed
  · filter_upwards [hs₁,hs₂] with ω h₁ h₂
    exact radial_eq_of_initial_killing h₁ h₂ (hB₀ ω) hk
  · by_cases hcorner : (∃ i : a.Idx, a.gap i=0) ∧ ∃ j : a.Idx, a.gap j=2*π
    · obtain ⟨⟨i₀,hi₀⟩,i₁,hi₁⟩ := hcorner
      obtain ⟨ω,hω⟩ := hs₁.exists
      have ha := (hω.2 0 (by simp)).1
      rw [radial_atCut_zero hω (hB₀ ω)] at ha
      obtain ⟨τ,hτ,hag⟩ := markedRadial_local_pathwise hq ha hk hi₀ hi₁ hB hBc hB₀ hX₁ hX₂ hs₁ hs₂ hnull
      filter_upwards [hag,hs₁,hs₂] with ω h h₁ h₂
      exact radial_eq_of_local_agreement h₁ h₂ h.1 h.2.1 h.2.2.1 h.2.2.2
    · filter_upwards [hs₁,hs₂] with ω h₁ h₂
      exact radial_pathwise_no_opposite h₁ h₂ (hB₀ ω) hcorner

end IGBlueprint.Lib.N21_1Pair
