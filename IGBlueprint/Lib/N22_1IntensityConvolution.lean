import IGBlueprint.Lib.N22_1GaussianIntensity
import Mathlib.MeasureTheory.Measure.Prod

set_option autoImplicit false
noncomputable section
open Set Filter Topology MeasureTheory ProbabilityTheory
open scoped Real NNReal ENNReal Classical
namespace IGBlueprint.Lib.N22_1

/-- Convolving a real sigma-finite intensity with a nondegenerate
Gaussian can give Lebesgue measure only if the initial intensity was
Lebesgue measure. -/
theorem intensity_eq_volume_of_gaussian_convolution {ν : Measure ℝ} [SigmaFinite ν] {v : ℝ≥0} (hv : v≠0)
    (h : (ν.prod (gaussianReal 0 v)).map (fun z : ℝ×ℝ=>z.1+z.2)=volume) : ν=volume := by
  let f (z : ℝ×ℝ) := gaussianPDF z.1 v z.2
  have hf : Measurable f := measurable_uncurry_gaussianPDF.comp (measurable_fst.prodMk (measurable_const.prodMk measurable_snd))
  let d (x : ℝ) := ∫⁻ y,gaussianPDF x v y∂ν
  have hdm : Measurable d := hf.lintegral_prod_right
  have hsym (x y : ℝ) : gaussianPDF x v y=gaussianPDF y v x := by
    unfold gaussianPDF gaussianPDFReal
    rw [show (y-x)^2=(x-y)^2 by ring]
  have hc : (ν.prod (gaussianReal 0 v)).map (fun z : ℝ×ℝ=>z.1+z.2)=volume.withDensity d := by
    ext S hS
    rw [Measure.map_apply measurable_add hS,Measure.prod_apply (measurable_add hS),withDensity_apply _ hS]
    have hF (y : ℝ) : gaussianReal 0 v (Prod.mk y ⁻¹' ((fun z : ℝ×ℝ=>z.1+z.2) ⁻¹' S))=
        ∫⁻ x in S,gaussianPDF y v x∂volume := by
      have hh := congrArg (fun Q : Measure ℝ=>Q S) (gaussianReal_map_const_add (μ:=0) (v:=v) y)
      have hm : Measurable (fun x : ℝ=>y+x) := measurable_const.add measurable_id
      rw [Measure.map_apply hm hS,zero_add] at hh
      rw [show gaussianReal y v S=(volume.withDensity (gaussianPDF y v)) S from congrArg (fun Q : Measure ℝ=>Q S) (gaussianReal_of_var_ne_zero y hv),withDensity_apply _ hS] at hh
      exact hh
    simp_rw [hF]
    rw [lintegral_lintegral_swap (show AEMeasurable (Function.uncurry fun y x=>gaussianPDF y v x) _ from hf.aemeasurable)]
    apply lintegral_congr
    intro x
    exact lintegral_congr fun y=>(hsym x y).symm
  have hd : volume.withDensity d=volume.withDensity (fun _=>1) := by
    change volume.withDensity d=volume.withDensity 1
    rw [withDensity_one,←hc,h]
  exact intensity_eq_volume hv ((withDensity_eq_iff_of_sigmaFinite hdm.aemeasurable measurable_const.aemeasurable).1 hd)

end IGBlueprint.Lib.N22_1
