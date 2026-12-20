import IGBlueprint.Lib.N4_1AmbientMeanLocalIntegrability

/-! Cancellation of the common reference scalar and the common initial
mean gives the actual tested difference, with the integrable profile
on both the active and sealed portions. -/
set_option autoImplicit false
noncomputable section
open Set MeasureTheory
namespace IGBlueprint.Lib.N4_1

theorem ambient_pair_test_mean {U : Window} (φ : Test U)
    {M₁ M₂ m j : ℝ} {a₁ a₂ d₁ d₂ δ : ℂ → ℝ}
    (ha₁ : Integrable (fun z => a₁ z*φ z)) (ha₂ : Integrable (fun z => a₂ z*φ z))
    (hd₁ : Integrable (fun z => d₁ z*φ z)) (hd₂ : Integrable (fun z => d₂ z*φ z))
    (h₁ : M₁=m-j-against a₁ φ-against d₁ φ)
    (h₂ : M₂=m-j-against a₂ φ-against d₂ φ)
    (hδ : ∀ z∈points U, δ z=a₂ z+d₂ z-(a₁ z+d₁ z)) :
    Integrable (fun z => δ z*φ z) ∧ M₁-M₂=against δ φ := by
  have he : (fun z => δ z*φ z)=fun z => (a₂ z*φ z+d₂ z*φ z)-(a₁ z*φ z+d₁ z*φ z) := by
    funext z
    by_cases hz : z∈points U
    · rw [hδ z hz]
      ring
    · rw [image_eq_zero_of_notMem_tsupport (fun h => hz (φ.tsupport_subset h))]
      ring
  refine ⟨he.symm ▸ ((ha₂.add hd₂).sub (ha₁.add hd₁)),?_⟩
  rw [h₁,h₂]
  unfold against
  rw [he]
  have hh := integral_sub (ha₂.add hd₂) (ha₁.add hd₁)
  change (∫ z,a₂ z*φ z+d₂ z*φ z-(a₁ z*φ z+d₁ z*φ z)) =
    (∫ z,a₂ z*φ z+d₂ z*φ z)-(∫ z,a₁ z*φ z+d₁ z*φ z) at hh
  rw [hh,integral_add ha₂ hd₂,integral_add ha₁ hd₁]
  ring

end IGBlueprint.Lib.N4_1
