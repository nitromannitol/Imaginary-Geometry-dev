import IGBlueprint.Lib.N59_2CompositionIntegral

set_option autoImplicit false
noncomputable section
open Set Filter Topology MeasureTheory Complex
open scoped SchwartzMap FourierTransform ContDiff
open LineDeriv
namespace IGBlueprint.Lib.N59_2

/-- The third-order Fourier norm of a Jacobian-weighted chart transform is
bounded by the original third-order Fourier norm, uniformly when the
chart derivatives and inverse Jacobian have uniform bounds. -/
theorem weighted_comp_H3 {g ψ : 𝓢(ℂ,ℂ)} {f w : ℂ→ℂ} {K U : Set ℂ}
    (hK : IsCompact K) (hU : IsOpen U) (hKU : K⊆U)
    (hS : tsupport ψ⊆K) (he : EqOn ψ (fun z => w z*g (f z)) U)
    (hf : ContDiffOn ℝ 3 f U) (hw : ContDiffOn ℝ 3 w U)
    (hi : InjOn f K) {D δ : ℝ} (hD : 1≤D) (hδ : 0<δ)
    (hfD : ∀ z∈K,∀ j : ℕ,1≤j → j≤3 → ‖iteratedFDeriv ℝ j f z‖≤D)
    (hwD : ∀ z∈K,∀ j : ℕ,j≤3 → ‖iteratedFDeriv ℝ j w z‖≤D)
    (hdet : ∀ z∈K,δ≤|(fderiv ℝ f z).det|)
    (hInt : Integrable (fun ξ : ℂ => (1+‖ξ‖^2)^3*‖(𝓕 g : 𝓢(ℂ,ℂ)) ξ‖^2)) :
    (∫ ξ : ℂ,(1+‖ξ‖^2)^3*‖(𝓕 ψ : 𝓢(ℂ,ℂ)) ξ‖^2) ≤
      81*((48*D^4)^2*4/δ)*(256*(2*Real.pi)^6)*
      (∫ ξ : ℂ,(1+‖ξ‖^2)^3*‖(𝓕 g : 𝓢(ℂ,ℂ)) ξ‖^2) := by
  let W := ∫ ξ : ℂ,(1+‖ξ‖^2)^3*‖(𝓕 g : 𝓢(ℂ,ℂ)) ξ‖^2
  let C := (48*D^4)^2*4/δ
  have hC : 0≤C := by dsimp [C]; positivity
  have hW : 0≤W := integral_nonneg fun _ => by positivity
  have hD' (j : ℕ) (hj : j≤3) :
      (∫ z : ℂ,‖iteratedFDeriv ℝ j g z‖^2)≤64*(2*Real.pi)^6*W := by
    have h := iterated_fderiv_le_H3 hj g hInt
    have hpow : (2:ℝ)^(2*j)≤64 := by
      have hh : 2*j≤6 := by omega
      have := pow_le_pow_right₀ (by norm_num : (1:ℝ)≤2) hh
      norm_num at this ⊢
      exact this
    exact h.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hpow (by positivity)) hW)
  have hsum :
      (∑ j : Fin 4,∫ z : ℂ,‖iteratedFDeriv ℝ j.val g z‖^2)≤256*(2*Real.pi)^6*W := by
    calc
      _ ≤ ∑ _j : Fin 4,64*(2*Real.pi)^6*W := Finset.sum_le_sum fun j _ => hD' j.val (by omega)
      _ = _ := by simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_ofNat]; ring
  have hψ (j : ℕ) (hj : j≤3) :
      (∫ z : ℂ,‖iteratedFDeriv ℝ j ψ z‖^2)≤C*(256*(2*Real.pi)^6*W) :=
    (weighted_comp_integral_le hK hU hKU hS he hf hw hi hD hδ hfD hwD hdet hj).trans
      (mul_le_mul_of_nonneg_left hsum hC)
  have hline (m : Fin 3→ℂ) (hm : ∀ j,‖m j‖=1) :
      (∫ z : ℂ,‖∂^{m} ψ z‖^2)≤∫ z : ℂ,‖iteratedFDeriv ℝ 3 ψ z‖^2 := by
    refine integral_mono_of_nonneg (ae_of_all _ fun _ => sq_nonneg _) (iterated_fderiv_sq_integrable ψ 3)
      (ae_of_all _ fun z => ?_)
    change ‖∂^{m} ψ z‖^2≤‖iteratedFDeriv ℝ 3 ψ z‖^2
    rw [SchwartzMap.iteratedLineDerivOp_eq_iteratedFDeriv]
    apply pow_le_pow_left₀ (norm_nonneg _) _ _
    have h := (iteratedFDeriv ℝ 3 ψ z).le_opNorm m
    simpa [hm] using h
  have h0 : (∫ z : ℂ,‖ψ z‖^2)≤C*(256*(2*Real.pi)^6*W) := by
    simpa only [norm_iteratedFDeriv_zero] using hψ 0 (by norm_num)
  have h1 := (hline (fun _ => (1:ℂ)) (fun _ => norm_one)).trans (hψ 3 le_rfl)
  have h2 := (hline (fun _ => I) (fun _ => norm_I)).trans (hψ 3 le_rfl)
  calc
    _ ≤ _ := cubic_weight_integral_le ψ
    _ ≤ 27*(C*(256*(2*Real.pi)^6*W)+C*(256*(2*Real.pi)^6*W)+C*(256*(2*Real.pi)^6*W)) :=
      mul_le_mul_of_nonneg_left (add_le_add (add_le_add h0 h1) h2) (by norm_num)
    _ = _ := by dsimp [C,W]; ring

end IGBlueprint.Lib.N59_2
