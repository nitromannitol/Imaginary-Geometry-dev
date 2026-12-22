import IGBlueprint.Bands
import IGBlueprint.Lib.N9_2
import IGBlueprint.Lib.N10_1Tail
import IGBlueprint.Lib.N10_1MarkedTail
import IGBlueprint.Lib.N10_2Ext
import IGBlueprint.Lib.N5_4Mirror
import IGBlueprint.Lib.N25_1ZeroOnly
import IGBlueprint.Lib.N25_2Dual
import IGBlueprint.Lib.N17_2Chart
import IGBlueprint.Lib.N9_3_WeakStrip

/-! 9.3/12. Conformal invariance bounds the cutoff energy. -/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N9_3

open IGBlueprint IGBlueprint.Lib

theorem ConformalEnergy {G : ℂ → ℂ} (hG : DifferentiableOn ℂ G Sopen) (hi : InjOn G Sopen)
    {φ : ℂ → ℝ} (hp : ContDiff ℝ 1 φ) (hc : HasCompactSupport φ)
    {u : ℂ → ℝ} (he : EqOn u (φ ∘ G) Sopen) :
    CutoffEnergy SWin u (2 * ∫ z : ℂ, ‖fderiv ℝ φ z‖^2) := by
  have hSm : MeasurableSet Sopen := isOpen_Sopen.measurableSet
  have hGr : ContDiffOn ℝ 1 G Sopen := (hG.contDiffOn isOpen_Sopen).restrict_scalars ℝ
  have hu : ContDiffOn ℝ 1 u Sopen := (hp.comp_contDiffOn hGr).congr he
  set H : ℂ → ℝ := fun z => ‖deriv G z‖^2 * ‖fderiv ℝ φ (G z)‖^2 with hHd
  set g : ℂ → ℝ := fun y => ‖fderiv ℝ φ y‖^2 with hgd
  have hGf : ∀ z ∈ Sopen, HasFDerivAt G (deriv G z • (1 : ℂ →L[ℝ] ℂ)) z := fun z hz =>
    (hG.differentiableAt (isOpen_Sopen.mem_nhds hz)).hasDerivAt.complexToReal_fderiv
  have hle : ∀ z ∈ Sopen, ∀ w : ℂ, ‖w‖ = 1 → (fderiv ℝ u z w)^2 ≤ H z := by
    intro z hz w hw
    have h2 : HasFDerivAt (φ ∘ G)
        ((fderiv ℝ φ (G z)).comp (deriv G z • (1 : ℂ →L[ℝ] ℂ))) z :=
      ((hp.differentiable one_ne_zero) (G z)).hasFDerivAt.comp z (hGf z hz)
    have h3 : u =ᶠ[𝓝 z] φ ∘ G := he.eventuallyEq_of_mem (isOpen_Sopen.mem_nhds hz)
    have h4 : fderiv ℝ u z w = fderiv ℝ φ (G z) (deriv G z * w) := by
      rw [h3.fderiv_eq, h2.fderiv]; simp
    have h5 := (fderiv ℝ φ (G z)).le_opNorm (deriv G z * w)
    rw [norm_mul, hw, mul_one, Real.norm_eq_abs, ← h4] at h5
    have h6 := pow_le_pow_left₀ (abs_nonneg _) h5 2
    rw [sq_abs, mul_pow, mul_comm] at h6
    exact h6
  have hdet : ∀ d : ℂ, |(d • (1 : ℂ →L[ℝ] ℂ)).det| = ‖d‖^2 := by
    intro d
    have e1 : ((d • (1 : ℂ →L[ℝ] ℂ) : ℂ →L[ℝ] ℂ) : ℂ →ₗ[ℝ] ℂ)
        = (d • (LinearMap.id : ℂ →ₗ[ℂ] ℂ)).restrictScalars ℝ := by
      ext <;> simp
    show |LinearMap.det ((d • (1 : ℂ →L[ℝ] ℂ) : ℂ →L[ℝ] ℂ) : ℂ →ₗ[ℝ] ℂ)| = ‖d‖^2
    rw [e1, LinearMap.det_restrictScalars, LinearMap.det_smul, Module.finrank_self, pow_one,
      LinearMap.det_id, mul_one, Algebra.norm_complex_apply, Complex.normSq_eq_norm_sq,
      abs_of_nonneg (sq_nonneg _)]
  have hg : Integrable g := N25_2.integrable_norm_fderiv_sq hp hc
  have hH : IntegrableOn H Sopen := by
    have h := (integrableOn_image_iff_integrableOn_abs_det_fderiv_smul volume hSm
      (fun z hz => (hGf z hz).hasFDerivWithinAt) hi g).1 hg.integrableOn
    refine h.congr_fun (fun z _ => ?_) hSm
    simp only [hdet, smul_eq_mul, hHd, hgd]
  have hchange : ∫ z in Sopen, H z = ∫ y in G '' Sopen, g y := by
    rw [integral_image_eq_integral_abs_det_fderiv_smul volume hSm
      (fun z hz => (hGf z hz).hasFDerivWithinAt) hi g]
    refine setIntegral_congr_fun hSm fun z _ => ?_
    simp only [hdet, smul_eq_mul, hHd, hgd]
  have hcont : ∀ w : ℂ, ContinuousOn (fun z => (fderiv ℝ u z w)^2) Sopen := fun w =>
    ((hu.continuousOn_fderiv_of_isOpen isOpen_Sopen le_rfl).clm_apply continuousOn_const).pow 2
  have hint : ∀ w : ℂ, ‖w‖ = 1 → IntegrableOn (fun z => (fderiv ℝ u z w)^2) Sopen := by
    intro w hw
    refine Integrable.mono' hH ((hcont w).aestronglyMeasurable hSm) ?_
    refine (ae_restrict_iff' hSm).2 (Eventually.of_forall fun z hz => ?_)
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    exact hle z hz w hw
  have h1 : ‖(1 : ℂ)‖ = 1 := norm_one
  refine ⟨_, _, WeakStrip hu 1 (hint 1 h1), WeakStrip hu Complex.I (hint _ Complex.norm_I), ?_⟩
  rw [points_SWin]
  calc ∫ z in Sopen, (fderiv ℝ u z 1)^2 + (fderiv ℝ u z Complex.I)^2
      ≤ ∫ z in Sopen, 2 * H z := by
        refine setIntegral_mono_on ((hint 1 h1).add (hint _ Complex.norm_I))
          (hH.const_mul 2) hSm fun z hz => ?_
        have a := hle z hz 1 h1
        have b := hle z hz _ Complex.norm_I
        linarith
    _ = 2 * ∫ z in Sopen, H z := integral_const_mul _ _
    _ ≤ 2 * ∫ z : ℂ, ‖fderiv ℝ φ z‖^2 := by
        rw [hchange]
        exact mul_le_mul_of_nonneg_left
          (setIntegral_le_integral hg (Eventually.of_forall fun z => sq_nonneg _)) two_pos.le

end IGBlueprint.Lib.N9_3
