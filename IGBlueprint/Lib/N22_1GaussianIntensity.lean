import Mathlib.Probability.Distributions.Gaussian.Real
import Mathlib.Probability.Moments.ComplexMGF
import Mathlib.Probability.Moments.MGFAnalytic
import Mathlib.MeasureTheory.Measure.OpenPos
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

set_option autoImplicit false
noncomputable section
open Set Filter Topology MeasureTheory ProbabilityTheory
open scoped Real NNReal ENNReal Classical
namespace IGBlueprint.Lib.N22_1

/-- Equality almost everywhere of the Laplace transforms of a probability
law and a Gaussian implies equality of their laws. Positivity of the
Gaussian transform and convexity of its integrability domain remove the
exceptional set. -/
theorem eq_gaussian_of_ae_mgf {P : Measure ℝ} [IsProbabilityMeasure P] (m : ℝ) (v : ℝ≥0)
    (h : mgf id P =ᵐ[volume] mgf id (gaussianReal m v)) : P=gaussianReal m v := by
  have hd : Dense {t : ℝ | t∈integrableExpSet id P} := Measure.dense_of_ae (h.mono fun t ht=>by
    change Integrable (fun x=>Real.exp (t*x)) P
    apply (mgf_pos_iff (X:=id) (μ:=P) (t:=t)).1
    rw [ht,mgf_id_gaussianReal]
    exact Real.exp_pos _)
  have hI : ∀ t : ℝ,t∈integrableExpSet id P := by
    intro t
    obtain ⟨a,ha,hat⟩ := hd.exists_between (show t-1<t by linarith)
    obtain ⟨b,hb,htb⟩ := hd.exists_between (show t<t+1 by linarith)
    exact convex_integrableExpSet.ordConnected.out ha hb ⟨hat.2.le,htb.1.le⟩
  have hc : Continuous (mgf id P) := continuous_mgf hI
  have hcg : Continuous (mgf id (gaussianReal m v)) := by rw [mgf_id_gaussianReal];fun_prop
  have he := (hc.ae_eq_iff_eq (μ:=volume) hcg).1 h
  have hstrip : interior (integrableExpSet id P)=univ := by rw [eq_univ_of_forall hI,interior_univ]
  apply Measure.ext_of_complexMGF_id_eq
  funext z
  exact eqOn_complexMGF_of_mgf he (by simp [hstrip])

/-- Pointwise Gaussian density tilting identity used to recover the
Lebesgue intensity of an absolute Brownian center from its convolution. -/
theorem gaussian_pdf_tilt (m : ℝ) {v : ℝ≥0} (hv : v≠0) (t y : ℝ) :
    gaussianPDF m v y * ENNReal.ofReal (Real.exp (t*y))=
      ENNReal.ofReal (Real.exp (m*t+(v:ℝ)*t^2/2))*gaussianPDF (m+(v:ℝ)*t) v y := by
  rw [gaussianPDF_def,gaussianPDF_def,←ENNReal.ofReal_mul (gaussianPDFReal_nonneg _ _ _),
    ←ENNReal.ofReal_mul (Real.exp_pos _).le]
  congr 1
  unfold gaussianPDFReal
  have hv' : (v:ℝ)≠0 := by exact_mod_cast hv
  have he : -(y-m)^2/(2*(v:ℝ))+t*y = -(y-(m+(v:ℝ)*t))^2/(2*(v:ℝ))+(m*t+(v:ℝ)*t^2/2) := by
    field_simp
    ring
  rw [mul_assoc,←Real.exp_add,he,Real.exp_add]
  ring

/-- A sigma-finite intensity whose Gaussian-convolved density is one
almost everywhere is Lebesgue measure. -/
theorem intensity_eq_volume {ν : Measure ℝ} {v : ℝ≥0} (hv : v≠0)
    (h : ∀ᵐ x∂volume,(∫⁻ y,gaussianPDF x v y∂ν)=1) : ν=volume := by
  obtain ⟨m,hm⟩ := h.exists
  let P := ν.withDensity (gaussianPDF m v)
  haveI : IsProbabilityMeasure P := ⟨by
    change (ν.withDensity (gaussianPDF m v)) univ=1
    rw [withDensity_apply _ MeasurableSet.univ,Measure.restrict_univ]
    exact hm⟩
  have hv' : (v:ℝ)≠0 := by exact_mod_cast hv
  have hAff : Measurable (fun t : ℝ=>m+(v:ℝ)*t) := measurable_const.add (measurable_id.const_mul _)
  have hMap : (volume : Measure ℝ).map (fun t=>m+(v:ℝ)*t) ≪ volume := by
    have hAdd : Measurable (fun t : ℝ=>m+t) := measurable_const.add measurable_id
    have hMul : Measurable (fun t : ℝ=>(v:ℝ)*t) := measurable_id.const_mul _
    rw [show (fun t : ℝ=>m+(v:ℝ)*t)=(fun t=>m+t) ∘ (fun t=>(v:ℝ)*t) from rfl,
      ←Measure.map_map hAdd hMul,Real.map_volume_mul_left hv',Measure.map_smul _ hAdd.aemeasurable,
      (measurePreserving_add_left volume m).map_eq]
    exact Measure.AbsolutelyContinuous.rfl.smul_left _
  have hg : ∀ᵐ t∂volume,(∫⁻ y,gaussianPDF (m+(v:ℝ)*t) v y∂ν)=1 :=
    ae_of_ae_map hAff.aemeasurable (hMap.ae_le h)
  have hMGF : mgf id P=ᵐ[volume] mgf id (gaussianReal m v) := by
    filter_upwards [hg] with t ht
    have hlin : ∫⁻ y,ENNReal.ofReal (Real.exp (t*y))∂P=ENNReal.ofReal (Real.exp (m*t+(v:ℝ)*t^2/2)) := by
      have hf : Measurable (fun y : ℝ=>ENNReal.ofReal (Real.exp (t*y))) := by fun_prop
      rw [lintegral_withDensity_eq_lintegral_mul ν (measurable_gaussianPDF m v) hf]
      simp_rw [Pi.mul_apply,gaussian_pdf_tilt m hv t]
      rw [lintegral_const_mul _ (measurable_gaussianPDF _ _),ht,mul_one]
    have hi : Integrable (fun y : ℝ=>Real.exp (t*y)) P := by
      refine ⟨(by fun_prop : Measurable (fun y : ℝ=>Real.exp (t*y))).aestronglyMeasurable,?_⟩
      rw [hasFiniteIntegral_iff_norm]
      simp_rw [Real.norm_eq_abs,abs_of_pos (Real.exp_pos _)]
      rw [hlin]
      exact ENNReal.ofReal_lt_top
    rw [mgf,mgf_id_gaussianReal]
    change (∫ y,Real.exp (t*y)∂P)=Real.exp (m*t+(v:ℝ)*t^2/2)
    rw [integral_eq_lintegral_of_nonneg_ae (ae_of_all _ fun _=>(Real.exp_pos _).le) hi.aestronglyMeasurable,hlin,ENNReal.toReal_ofReal (Real.exp_pos _).le]
  have hP := eq_gaussian_of_ae_mgf m v hMGF
  have hinv (Q : Measure ℝ) : (Q.withDensity (gaussianPDF m v)).withDensity (fun y=>(gaussianPDF m v y)⁻¹)=Q :=
    withDensity_inv_same₀ (measurable_gaussianPDF _ _).aemeasurable
      (ae_of_all _ fun y=>(gaussianPDF_pos m hv y).ne') (ae_of_all _ fun y=>gaussianPDF_ne_top)
  rw [gaussianReal_of_var_ne_zero _ hv] at hP
  have hh := congrArg (fun Q : Measure ℝ=>Q.withDensity (fun y=>(gaussianPDF m v y)⁻¹)) hP
  exact (hinv ν).symm.trans (hh.trans (hinv volume))

end IGBlueprint.Lib.N22_1
