import IGBlueprint.Lib.N59_2CompositionSobolev
import IGBlueprint.Lib.N59_2SobolevNormalization
import IGBlueprint.RealReadings

set_option autoImplicit false
noncomputable section
open Set Filter Topology MeasureTheory Complex
open scoped SchwartzMap FourierTransform ContDiff
namespace IGBlueprint.Lib.N59_2
open InteractingSLE.Sobolev

/-- The uniform chart composition estimate in the actual real Fourier
convention used by the frozen literal readings. -/
theorem real_weighted_comp_H3 {g ψ : PlaneTest} {f w : ℂ→ℂ} {K U : Set ℂ}
    (hK : IsCompact K) (hU : IsOpen U) (hKU : K⊆U)
    (hS : tsupport ψ⊆K)
    (he : ∀ z∈U, (ψ z:ℂ)=w z*(g (f z):ℂ))
    (hf : ContDiffOn ℝ 3 f U) (hw : ContDiffOn ℝ 3 w U)
    (hi : InjOn f K) {D δ : ℝ} (hD : 1≤D) (hδ : 0<δ)
    (hfD : ∀ z∈K,∀ j : ℕ,1≤j → j≤3 → ‖iteratedFDeriv ℝ j f z‖≤D)
    (hwD : ∀ z∈K,∀ j : ℕ,j≤3 → ‖iteratedFDeriv ℝ j w z‖≤D)
    (hdet : ∀ z∈K,δ≤|(fderiv ℝ f z).det|) :
    IGBlueprint.sobolevSq 3 ψ ≤
      ((2*Real.pi)^8*(81*((48*D^4)^2*4/δ)*(256*(2*Real.pi)^6))) *
      IGBlueprint.sobolevSq 3 g := by
  let G := schwartzCplx g.contDiff g.hasCompactSupport
  let Ψ := schwartzCplx ψ.contDiff ψ.hasCompactSupport
  have hS' : tsupport Ψ⊆K := by
    apply closure_minimal _ hK.isClosed
    intro z hz
    exact hS (subset_tsupport _ (fun hzero => hz (by change (ψ z:ℂ)=0; exact_mod_cast hzero)))
  have he' : EqOn Ψ (fun z => w z*G (f z)) U := he
  have hInt : Integrable (fun ξ : ℂ => (1+‖ξ‖^2)^3*‖(𝓕 G : 𝓢(ℂ,ℂ)) ξ‖^2) := by
    have h := N4_7Reg.integrable_weight g.contDiff g.hasCompactSupport (s:=3) (by norm_num)
    simpa only [G,fourier_cplx_eq g.contDiff g.hasCompactSupport,Real.rpow_natCast,show (3:ℝ)=((3:ℕ):ℝ) by norm_num] using h
  have hb := weighted_comp_H3 hK hU hKU hS' he' hf hw hi hD hδ hfD hwD hdet hInt
  have hg := (sobolev_normalization_three g.contDiff g.hasCompactSupport).1
  have hψ := (sobolev_normalization_three ψ.contDiff ψ.hasCompactSupport).2
  let C := 81*((48*D^4)^2*4/δ)*(256*(2*Real.pi)^6)
  have hC : 0≤C := by dsimp [C]; positivity
  change N4_7.sobIG 3 ψ≤(2*Real.pi)^8*C*N4_7.sobIG 3 g
  calc
    _ ≤ (2*Real.pi)^8*(∫ ξ : ℂ,(1+‖ξ‖^2)^3*‖(𝓕 Ψ : 𝓢(ℂ,ℂ)) ξ‖^2) := hψ
    _ ≤ (2*Real.pi)^8*(C*(∫ ξ : ℂ,(1+‖ξ‖^2)^3*‖(𝓕 G : 𝓢(ℂ,ℂ)) ξ‖^2)) :=
      mul_le_mul_of_nonneg_left hb (by positivity)
    _ = (2*Real.pi)^8*C*(∫ ξ : ℂ,(1+‖ξ‖^2)^3*‖(𝓕 G : 𝓢(ℂ,ℂ)) ξ‖^2) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hg (show 0≤(2*Real.pi)^8*C by positivity)

end IGBlueprint.Lib.N59_2
