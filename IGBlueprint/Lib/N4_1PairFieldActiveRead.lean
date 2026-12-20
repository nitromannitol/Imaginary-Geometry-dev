import IGBlueprint.Lib.N25_2GffLaw
import IGBlueprint.Lib.N4_6FieldCompose
import InteractingSLE.Spec.Sobolev.GFFRegularity

/-! The actual unzipped zero-boundary field and its deterministic active
mean shift have explicit test characters and second moments. -/
set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology Complex LQGMetric
namespace IGBlueprint.Lib.N4_1
open N25_2

/-- Exact Gaussian characters and centered second moments of the
unzipped active field read through its conformal chart. -/
theorem active_field_reads {V : Window} {f : ℂ → ℂ} (hd : DifferentiableOn ℂ f (points V))
    (hi : InjOn f (points V)) (hf : MapsTo f (points V) H)
    (a d : ℂ → ℝ) (hdi : LocallyIntegrableOn d (points V)) :
    let α := ((gffLaw hWin fun _ => 0).map (coordField V f a 0)).map (fun T => T + regular V d)
    ∃ push : Test V → HTest, IsProbabilityMeasure α ∧
      (∀ φ, tsupport (push φ : ℂ → ℝ) ⊆ f '' points V) ∧
      (∀ (u : ℂ → ℝ) (φ : Test V), ∫ y, u y * push φ y = ∫ z, u (f z) * φ z) ∧
      (∀ φ, ∫ T, cis (T φ) ∂α = charGaussian (∫ z, d z * φ z) (greenCov H (push φ) (push φ))) ∧
      (∀ φ, MemLp (fun T => T φ - ∫ z, d z * φ z) 2 α ∧
        (∫ T, (T φ - ∫ z, d z * φ z)^2 ∂α) = greenCov H (push φ) (push φ)) := by
  let μ := gffLaw hWin (fun _ => 0)
  let R₀ : HField → Fld V := coordField V f a 0
  let R (T : HField) := R₀ T + regular V d
  let α := (μ.map R₀).map (fun T => T + regular V d)
  have hZ := isZeroBoundaryGFF_gffLaw_zero (zbAdmissible_of_subset_H (U := hWin) subset_rfl)
  haveI : IsProbabilityMeasure μ := isProbabilityMeasure_gffLaw (zbAdmissible_of_subset_H (U := hWin) subset_rfl) locallyIntegrableOn_zero
  obtain ⟨push,hp,hr,hchange,-⟩ := N4_6FieldCompose.pullAdd_rule (U := hWin)
    hd hi hf (continuousOn_const : ContinuousOn (fun _ => (0 : ℝ)) (points V))
  have hR₀ (T : HField) (φ : Test V) : R₀ T φ = T (push φ) := by
    have he : coordField V f a 0 T = pullAdd V f (fun _ => 0) T := by
      unfold coordField
      simp only [neg_zero,zero_mul]
    rw [show R₀ T = coordField V f a 0 T from rfl,he,hr]
    simp
  have hR₀m : Measurable R₀ := measurable_distOn_iff.2 fun φ => by
    simp only [hR₀]
    exact measurable_distOn_apply _
  have hR (T : HField) (φ : Test V) : R T φ = T (push φ) + ∫ z, d z * φ z := by
    change R₀ T φ + regular V d φ = _
    rw [hR₀,regular_apply hdi]
  have hRm : Measurable R := measurable_distOn_iff.2 fun φ => by
    simp only [hR]
    exact (measurable_distOn_apply _).add_const _
  have hα : α = μ.map R := Measure.map_map (measurable_add_fld _) hR₀m
  have hαprob : IsProbabilityMeasure α := hα.symm ▸ (Measure.isProbabilityMeasure_map_iff hRm.aemeasurable).2 inferInstance
  refine ⟨push,hαprob,hp,hchange,fun φ => ?_,fun φ => ?_⟩
  · change (∫ T, cis (T φ) ∂α) = _
    have hmχ : Measurable (fun T : Fld V => cis (T φ)) := Complex.measurable_exp.comp
      ((Complex.measurable_ofReal.comp (measurable_distOn_apply φ)).mul_const I)
    rw [hα,integral_map hRm.aemeasurable hmχ.aestronglyMeasurable]
    have he (x : HField) : cis (R x φ) = cexp (I * (x (push φ) : ℂ)) *
        cexp (I * ((∫ z, d z * φ z : ℝ) : ℂ)) := by
      rw [hR]
      unfold cis
      push_cast
      rw [add_mul,Complex.exp_add]
      congr 1 <;> ring
    simp_rw [he]
    have hc := InteractingSLE.GFF.integral_exp_I_mul_of_hasGaussianLaw
      (hZ.process.gaussian.hasGaussianLaw_eval (push φ)) (hZ.process.centered (push φ))
    rw [← covariance_self (hZ.process.measurable (push φ)).aemeasurable,hZ.process.covariance_eq] at hc
    have hc' : (∫ x : HField, cexp (I * (x (push φ):ℂ)) ∂μ) =
        ((Real.exp (-(1/2) * greenCov H (push φ) (push φ)) : ℝ) : ℂ) := hc
    rw [integral_mul_const,hc']
    unfold charGaussian
    rw [Complex.ofReal_exp,← Complex.exp_add]
    congr 1
    push_cast
    ring
  · change MemLp (fun T => T φ - ∫ z, d z * φ z) 2 α ∧
      (∫ T, (T φ - ∫ z, d z * φ z)^2 ∂α) = _
    rw [hα]
    have hm : Measurable (fun T : Fld V => T φ - ∫ z, d z * φ z) := (measurable_distOn_apply _).sub_const _
    have he : (fun T : Fld V => T φ - ∫ z, d z * φ z) ∘ R = fun T => T (push φ) := by
      funext T
      simp only [Function.comp_apply,hR,add_sub_cancel_right]
    refine ⟨(memLp_map_measure_iff hm.aestronglyMeasurable hRm.aemeasurable).2 ?_,?_⟩
    · rw [he]
      exact (hZ.process.gaussian.hasGaussianLaw_eval (push φ)).memLp_two
    · rw [integral_map hRm.aemeasurable (hm.pow_const 2).aestronglyMeasurable]
      simp only [hR,add_sub_cancel_right]
      exact InteractingSLE.Sobolev.integral_sq_eq_zeroGFFTestCov hZ (push φ)

end IGBlueprint.Lib.N4_1
