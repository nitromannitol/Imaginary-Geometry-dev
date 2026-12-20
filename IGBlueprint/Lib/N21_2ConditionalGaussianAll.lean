import IGBlueprint.Lib.N21_2ConditionalGaussian
import IGBlueprint.Lib.N21_2DiskCovContinuity
import IGBlueprint.Lib.N21_1DiskJointStop

set_option autoImplicit false
noncomputable section
open Set Filter Topology MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal Real Classical
namespace IGBlueprint.Lib.N21_2
open IGBlueprint IGBlueprint.Lib N21_1Pair LQGMetric

theorem gaussian_eval_char {U : Window} {ν : Measure (Fld U)} {φ : Test U} {m v : ℝ} (hv : 0≤v)
    (h : ν.map (fun g=>g φ)=gaussianReal m v.toNNReal) (c : ℝ) :
    (∫ g,cis (c*g φ)∂ν)=charGaussian (c*m) (c^2*v) := by
  rw [← integral_map (measurable_distOn_apply φ).aemeasurable
    (show AEStronglyMeasurable (fun y : ℝ=>cis (c*y)) (ν.map (fun g=>g φ)) from (continuous_cis.comp (continuous_const.mul continuous_id)).aestronglyMeasurable),h]
  have hh := charFun_gaussianReal (μ:=m) (v:=v.toNNReal) c
  rw [charFun_apply_real] at hh
  simp_rw [← Complex.ofReal_mul] at hh
  change (∫ y,cis (c*y)∂gaussianReal m v.toNNReal)=_ at hh
  rw [Real.coe_toNNReal _ hv] at hh
  rw [hh,charGaussian]
  congr 1
  push_cast
  ring

theorem gaussian_disk_all_of_coords (ν : Measure DiskField) [IsProbabilityMeasure ν]
    (M : DiskField) {O : Set ℂ} (hO : IsOpen O) (hOD : O⊆D)
    (hG : ∀ c : CoordJ,ν.map (fun g=>g (comb dWin c))=
      gaussianReal (M (comb dWin c)) (greenCov O (comb dWin c) (comb dWin c)).toNNReal) :
    ∀ φ : DiskTest,ν.map (fun g=>g φ)=gaussianReal (M φ) (greenCov O φ φ).toNNReal := by
  intro φ
  apply gaussian_of_rational_chars (measurable_distOn_apply φ) _ _ (disk_greenCov_self_nonneg hO hOD φ)
  intro q
  obtain ⟨c,hc⟩ := exists_disk_comb_tendsto φ
  have hL : Tendsto (fun n=>∫ g : DiskField,cis ((q:ℝ)*g (comb dWin (c n)))∂ν) atTop
      (𝓝 (∫ g : DiskField,cis ((q:ℝ)*g φ)∂ν)) := by
    refine tendsto_integral_of_dominated_convergence (fun _=>1) (fun n=>?_) (integrable_const _)
      (fun n=>ae_of_all _ fun _=>(norm_cis _).le) (ae_of_all _ fun g=>?_ )
    · exact (continuous_cis.measurable.comp ((measurable_distOn_apply _).const_mul _)).aestronglyMeasurable
    · exact (continuous_cis.tendsto _).comp ((((g.continuous.tendsto φ).comp hc)).const_mul _)
  have hR : Tendsto (fun n=>charGaussian ((q:ℝ)*M (comb dWin (c n))) ((q:ℝ)^2*greenCov O (comb dWin (c n)) (comb dWin (c n)))) atTop
      (𝓝 (charGaussian ((q:ℝ)*M φ) ((q:ℝ)^2*greenCov O φ φ))) := by
    have hcont : Continuous (fun z : ℝ×ℝ=>charGaussian z.1 z.2) := by unfold charGaussian;fun_prop
    exact (hcont.tendsto _).comp ((((M.continuous.tendsto φ).comp hc).const_mul _).prodMk_nhds
      ((tendsto_disk_residual_covariance hO hOD hc).const_mul _))
  exact tendsto_nhds_unique hL (hR.congr fun n=>(gaussian_eval_char (disk_greenCov_self_nonneg hO hOD _) (hG (c n)) q).symm)

theorem greenGiven_condDistrib_all {Ω X : Type} [MeasurableSpace Ω] [MeasurableSpace X]
    {P : Measure Ω} [IsProbabilityMeasure P] {H : Ω→X} {F M : Ω→DiskField}
    (hH : Measurable H) (hF : AEMeasurable F P)
    {O : Ω→Set ℂ} (hO : ∀ᵐ x∂P,IsOpen (O x) ∧ O x⊆D)
    (hG : GreenGiven P (readSigma P H) F M O) :
    ∀ᵐ x∂P,∀ φ : DiskTest,(condDistrib F H P (H x)).map (fun g=>g φ)=
      gaussianReal (M x φ) (greenCov (O x) φ φ).toNNReal := by
  filter_upwards [ae_all_iff.2 (fun c : CoordJ=>greenGiven_condDistrib_gaussian hH hF hO hG (comb dWin c)),hO] with x hx ho
  exact gaussian_disk_all_of_coords _ _ ho.1 ho.2 hx

theorem greenGiven_mean_unique_disk {Ω X : Type} [MeasurableSpace Ω] [MeasurableSpace X]
    {P : Measure Ω} [IsProbabilityMeasure P] {H : Ω→X} {F M N : Ω→DiskField}
    (hH : Measurable H) (hF : AEMeasurable F P)
    {O : Ω→Set ℂ} (hO : ∀ᵐ x∂P,IsOpen (O x) ∧ O x⊆D)
    (hG : GreenGiven P (readSigma P H) F M O) (hG' : GreenGiven P (readSigma P H) F N O) :
    M=ᵐ[P] N := by
  filter_upwards [ae_all_iff.2 (fun c : CoordJ=>greenGiven_condDistrib_gaussian hH hF hO hG (comb dWin c)),
    ae_all_iff.2 (fun c : CoordJ=>greenGiven_condDistrib_gaussian hH hF hO hG' (comb dWin c))] with x hx hx'
  apply injective_pairJ dWin
  funext c
  have h := congrArg (fun μ : Measure ℝ=>∫ y,y∂μ) ((hx c).symm.trans (hx' c))
  simpa only [integral_id_gaussianReal,pairJ] using h

end IGBlueprint.Lib.N21_2
