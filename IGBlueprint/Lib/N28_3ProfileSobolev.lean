import IGBlueprint.Lib.N28_3UniformSobolev

set_option autoImplicit false
noncomputable section
open Set Filter Topology MeasureTheory
open scoped ENNReal ContDiff SchwartzMap
open FourierTransform InteractingSLE.Sobolev

namespace IGBlueprint.Lib.N28_3

/-- Uniform Schwartz seminorm bounds are preserved by Fourier transform.
In particular they give a uniform finite positive H² bound on smooth
profiles; no probabilistic exceptional set is involved. -/
theorem sobolevSq_two_bounded_of_uniform_schwartz (ψ : ℕ → ℂ → ℝ)
    (hs : ∀ n, ContDiff ℝ ∞ (ψ n)) (hc : ∀ n, HasCompactSupport (ψ n))
    (hbound : ∀ k i : ℕ, ∃ C ≥ 0, ∀ n,
      SchwartzMap.seminorm ℝ k i (schwartzCplx (hs n) (hc n)) ≤ C) :
    ∃ B : ℝ≥0∞, B ≠ ⊤ ∧ ∀ n, sobolevSq 2 (ψ n) ≤ B := by
  let f := fun n => schwartzCplx (hs n) (hc n)
  let F : 𝓢(ℂ,ℂ) →L[ℝ] 𝓢(ℂ,ℂ) := FourierTransform.fourierCLM ℝ (𝓢(ℂ,ℂ))
  have hF (k : ℕ) : ∃ C ≥ 0, ∀ n, SchwartzMap.seminorm ℝ k 0 (F (f n)) ≤ C := by
    let q := (SchwartzMap.seminorm ℝ k 0).comp F.toLinearMap
    have hq : Continuous q := by
      change Continuous ((SchwartzMap.seminorm ℝ k 0) ∘ F)
      exact ((schwartz_withSeminorms ℝ ℂ ℂ).continuous_seminorm (k,0)).comp F.continuous
    obtain ⟨s,A,-,hA⟩ := Seminorm.bound_of_continuous (schwartz_withSeminorms ℝ ℂ ℂ) q hq
    have hb (i : ℕ × ℕ) : ∃ C ≥ 0, ∀ n,
        schwartzSeminormFamily ℝ ℂ ℂ i (f n) ≤ C := hbound i.1 i.2
    choose C hC hC' using hb
    let M := ∑ i ∈ s, C i
    have hM : 0 ≤ M := Finset.sum_nonneg fun i _ => hC i
    refine ⟨(A : ℝ)*M,by positivity,fun n => ?_⟩
    have hm : (s.sup (schwartzSeminormFamily ℝ ℂ ℂ)) (f n) ≤ M := by
      refine Seminorm.finset_sup_apply_le hM fun i hi => (hC' i n).trans
        (Finset.single_le_sum (fun j _ => hC j) hi)
    exact (hA (f n)).trans (mul_le_mul_of_nonneg_left hm A.2)
  obtain ⟨C₀,hC₀,hF₀⟩ := hF 0
  obtain ⟨C₄,hC₄,hF₄⟩ := hF 4
  let C := 2*(C₀+C₄)
  have hC : 0 ≤ C := by positivity
  let W := fun ξ : ℂ => ENNReal.ofReal (sobWeight (-2) ξ)
  have hW : (∫⁻ ξ, W ξ) ≠ ⊤ := by
    have h : Integrable (sobWeight (-2)) := by
      unfold sobWeight
      simpa only [show -(4 : ℝ)/2 = -2 by norm_num] using
        (integrable_rpow_neg_one_add_norm_sq (E := ℂ) (r := 4) (μ := volume) (by norm_num))
    exact h.lintegral_lt_top.ne
  refine ⟨ENNReal.ofReal (C^2)*∫⁻ ξ, W ξ,ENNReal.mul_ne_top ENNReal.ofReal_ne_top hW,?_⟩
  intro n
  have hcoe : (F (f n) : ℂ → ℂ) = 𝓕 (cplx (ψ n)) := by
    exact (fourier_cplx_eq (hs n) (hc n)).symm
  unfold sobolevSq
  have hWm : Measurable W := ENNReal.measurable_ofReal.comp (continuous_sobWeight _).measurable
  rw [← lintegral_const_mul _ hWm]
  refine lintegral_mono fun ξ => ?_
  rw [← hcoe,← ENNReal.ofReal_mul (sq_nonneg C)]
  refine ENNReal.ofReal_le_ofReal ?_
  have hf₀ := (SchwartzMap.norm_le_seminorm ℝ (F (f n)) ξ).trans (hF₀ n)
  have hf₄ := (SchwartzMap.norm_pow_mul_le_seminorm ℝ (F (f n)) 4 ξ).trans (hF₄ n)
  have hpoly : (1+‖ξ‖^2)^2 ≤ 2*(1+‖ξ‖^4) := by nlinarith [sq_nonneg (‖ξ‖^2-1)]
  have hmul : (1+‖ξ‖^2)^2*‖F (f n) ξ‖ ≤ C := by
    calc _ ≤ 2*(1+‖ξ‖^4)*‖F (f n) ξ‖ := mul_le_mul_of_nonneg_right hpoly (norm_nonneg _)
      _ = 2*(‖F (f n) ξ‖+‖ξ‖^4*‖F (f n) ξ‖) := by ring
      _ ≤ C := by unfold C; linarith
  have hsquare := pow_le_pow_left₀ (by positivity : 0 ≤ (1+‖ξ‖^2)^2*‖F (f n) ξ‖) hmul 2
  have hpos : 0 < 1+‖ξ‖^2 := by positivity
  have hwpos : sobWeight 2 ξ = (1+‖ξ‖^2)^2 := by simp [sobWeight]
  have hwneg : sobWeight (-2) ξ = ((1+‖ξ‖^2)^2)⁻¹ := by simp [sobWeight]
  rw [hwpos,hwneg,← div_eq_mul_inv]
  apply (le_div_iff₀ (by positivity : 0 < (1+‖ξ‖^2)^2)).2
  nlinarith only [hsquare]

end IGBlueprint.Lib.N28_3
