import IGBlueprint.Lib.N4_1AmbientInitialMeanDilation

/-! The exact physical test pushes agree in the common reference
normalization, by the actual positive chart scale. -/
set_option autoImplicit false
noncomputable section
open Set MeasureTheory QuantumZipper InteractingSLE
namespace IGBlueprint.Lib.N4_1
open N61_1

theorem ambient_common_reference_test {U : Window} (φ : Test U)
    {f g ψ θ : ℂ → ℂ} (ξ η ξ' η' : HTest)
    (hξ : ∀ u, against u ξ=against (u ∘ f) φ)
    (hη : ∀ u, against u η=against (u ∘ g) φ)
    (hξ' : ∀ u, against u ξ'=against (u ∘ ψ) ξ)
    (hη' : ∀ u, against u η'=against (u ∘ θ) η)
    {c : ℝ} (hc : 0<c)
    (he : EqOn (fun z => θ (g z)/(c:ℂ)) (ψ ∘ f) (points U)) :
    ∀ u, against u ξ'=against (fun z => u (z/(c:ℂ))) η' := by
  intro u
  rw [hξ',hξ,hη',hη]
  unfold against
  apply integral_congr_ae
  filter_upwards with z
  by_cases hz : z∈points U
  · change u (ψ (f z))*φ z=u (θ (g z)/(c:ℂ))*φ z
    have he' : θ (g z)/(c:ℂ)=ψ (f z) := he hz
    rw [he']
  · rw [image_eq_zero_of_notMem_tsupport (fun h => hz (φ.tsupport_subset h)),mul_zero,mul_zero]

theorem ambient_common_reference_initial_mean {q : ℝ} {w v : Word} {c : ℝ} (hc : 0<c)
    (hw : wdil c⁻¹ v=w) (ξ η : HTest)
    (hpair : ∀ u, against u ξ=against (fun z => u (z/(c:ℂ))) η) :
    against (w.mean q) ξ=against (v.mean q) η := by
  rw [hpair]
  unfold against
  apply integral_congr_ae
  filter_upwards with z
  by_cases hz : z∈H
  · rw [←hw,ambient_word_mean_dilation hc q v hz]
  · have hη : η z=0 := image_eq_zero_of_notMem_tsupport (fun h => hz (η.tsupport_subset h))
    rw [hη,mul_zero,mul_zero]

end IGBlueprint.Lib.N4_1
