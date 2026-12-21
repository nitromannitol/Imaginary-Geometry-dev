import IGBlueprint.Lib.N59_2SobolevFourier
import IGBlueprint.Lib.N59_2CompositionBound
import Mathlib.MeasureTheory.Function.Jacobian

set_option autoImplicit false
noncomputable section
open Set Filter Topology MeasureTheory
open scoped SchwartzMap FourierTransform ContDiff
namespace IGBlueprint.Lib.N59_2

theorem iterated_fderiv_sq_integrable (g : 𝓢(ℂ,ℂ)) (j : ℕ) :
    Integrable (fun z : ℂ => ‖iteratedFDeriv ℝ j g z‖^2) := by
  have h := g.integrable_pow_mul_iteratedFDeriv volume 0 j
  have hi : Integrable (fun z : ℂ => ‖iteratedFDeriv ℝ j g z‖) := by simpa using h
  let C := SchwartzMap.seminorm ℝ 0 j g
  refine (hi.const_mul C).mono' (((g.smooth ⊤).continuous_iteratedFDeriv (by exact_mod_cast le_top)).norm.pow 2).aestronglyMeasurable
    (ae_of_all _ fun z => ?_)
  rw [Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _),sq]
  exact mul_le_mul_of_nonneg_right (SchwartzMap.norm_iteratedFDeriv_le_seminorm ℝ g j z) (norm_nonneg _)

theorem weighted_comp_integral_le {g ψ : 𝓢(ℂ,ℂ)} {f w : ℂ→ℂ} {K U : Set ℂ}
    (hK : IsCompact K) (hU : IsOpen U) (hKU : K⊆U)
    (hS : tsupport ψ⊆K) (he : EqOn ψ (fun z => w z*g (f z)) U)
    (hf : ContDiffOn ℝ 3 f U) (hw : ContDiffOn ℝ 3 w U)
    (hi : InjOn f K) {D δ : ℝ} (hD : 1≤D) (hδ : 0<δ)
    (hfD : ∀ z∈K,∀ j : ℕ,1≤j → j≤3 → ‖iteratedFDeriv ℝ j f z‖≤D)
    (hwD : ∀ z∈K,∀ j : ℕ,j≤3 → ‖iteratedFDeriv ℝ j w z‖≤D)
    (hdet : ∀ z∈K,δ≤|(fderiv ℝ f z).det|)
    {n : ℕ} (hn : n≤3) :
    (∫ z : ℂ, ‖iteratedFDeriv ℝ n ψ z‖^2) ≤
      ((48*D^4)^2*4/δ)*∑ j : Fin 4,∫ z : ℂ,‖iteratedFDeriv ℝ j.val g z‖^2 := by
  let G (z : ℂ) := ∑ j : Fin 4,‖iteratedFDeriv ℝ j.val g z‖^2
  let C := (48*D^4)^2*4/δ
  have hD0 : 0≤D := le_trans zero_le_one hD
  have hC0 : 0≤C := by dsimp [C]; positivity
  have hG (z : ℂ) : 0≤G z := Finset.sum_nonneg (fun _ _ => sq_nonneg _)
  have hGc : Continuous G := continuous_finsetSum _ fun j _ =>
    ((g.smooth ⊤).continuous_iteratedFDeriv (by exact_mod_cast le_top)).norm.pow 2
  have hGi : Integrable G := integrable_finsetSum _ fun j _ => iterated_fderiv_sq_integrable g j.val
  have hd (z : ℂ) (hz : z∈K) : HasFDerivAt f (fderiv ℝ f z) z :=
    ((hf.contDiffAt (hU.mem_nhds (hKU hz))).differentiableAt (by norm_num)).hasFDerivAt
  have hpoint (z : ℂ) (hz : z∈K) : ‖iteratedFDeriv ℝ n ψ z‖^2 ≤
      C* (|(fderiv ℝ f z).det| *G (f z)) := by
    have hez : ψ =ᶠ[𝓝 z] fun y => w y*g (f y) := (hU.eventually_mem (hKU hz)).mono (fun y hy => he hy)
    have hb := weighted_comp_derivative_le hU (hKU hz) (g.smooth 3) hf hw hD (hfD z hz) (hwD z hz) hn
    rw [(hez.iteratedFDeriv ℝ n).eq_of_nhds] 
    have hb2 := pow_le_pow_left₀ (norm_nonneg _) hb 2
    have hc := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin 4))
      (fun j => ‖iteratedFDeriv ℝ j.val g (f z)‖) (fun _ => (1:ℝ))
    simp only [mul_one,one_pow,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_ofNat] at hc
    have h1 : ‖iteratedFDeriv ℝ n (fun y => w y*g (f y)) z‖^2 ≤ (48*D^4)^2*4*G (f z) := by
      rw [mul_pow] at hb2
      refine hb2.trans ?_
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left (by simpa only [G,mul_comm (4:ℝ)] using hc) (sq_nonneg (48*D^4))
    calc
      _ ≤ (48*D^4)^2*4*G (f z) := h1
      _ = C*(δ*G (f z)) := by dsimp [C]; field_simp [hδ.ne'] <;> ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (hdet z hz) (hG _)) hC0
  have hpsi : (∫ z : ℂ, ‖iteratedFDeriv ℝ n ψ z‖^2) =
      ∫ z in K, ‖iteratedFDeriv ℝ n ψ z‖^2 := by
    rw [←integral_indicator hK.measurableSet]
    apply integral_congr_ae (ae_of_all _ fun z => ?_)
    by_cases hz : z∈K
    · rw [indicator_of_mem hz]
    · rw [indicator_of_notMem hz]
      have hzero : iteratedFDeriv ℝ n ψ z=0 := by
        by_contra h
        exact hz (hS (support_iteratedFDeriv_subset n h))
      rw [hzero,norm_zero,zero_pow (by decide : (2:ℕ)≠0)]
  have hder : ContinuousOn (fderiv ℝ f) U :=
    (hf.continuousOn_fderiv_of_isOpen hU (by norm_num))
  have hprod : IntegrableOn (fun z => C*(|(fderiv ℝ f z).det| *G (f z))) K :=
    ((continuousOn_const.mul (((ContinuousLinearMap.continuous_det.continuousOn.comp hder (mapsTo_univ _ _)).abs).mul
      (hGc.continuousOn.comp hf.continuousOn (mapsTo_univ _ _)))).mono hKU).integrableOn_compact hK
  rw [hpsi]
  calc
    _ ≤ ∫ z in K,C*(|(fderiv ℝ f z).det| *G (f z)) :=
      integral_mono_of_nonneg (ae_of_all _ fun z => sq_nonneg _) hprod
        ((ae_restrict_iff' hK.measurableSet).mpr (ae_of_all _ hpoint))
    _ = C*∫ z in f '' K,G z := by
      rw [integral_const_mul,integral_image_eq_integral_abs_det_fderiv_smul volume hK.measurableSet
        (fun z hz => (hd z hz).hasFDerivWithinAt) hi G]
      rfl
    _ ≤ C*∫ z,G z := mul_le_mul_of_nonneg_left (setIntegral_le_integral hGi (ae_of_all _ hG)) hC0
    _ = _ := by rw [show (∫ z,G z)=∑ j : Fin 4,∫ z : ℂ,‖iteratedFDeriv ℝ j.val g z‖^2 from
      integral_finsetSum _ (fun j _ => iterated_fderiv_sq_integrable g j.val)]

end IGBlueprint.Lib.N59_2
