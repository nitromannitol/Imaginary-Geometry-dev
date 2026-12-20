import IGBlueprint.Lib.N21_3BrownianCrossSupport
import Mathlib.Probability.Independence.Integration

set_option autoImplicit false
noncomputable section
open Set Filter Topology MeasureTheory ProbabilityTheory Complex
open scoped NNReal ENNReal Real Classical
namespace IGBlueprint.Lib.N21_3
open IGBlueprint IGBlueprint.Lib InteractingSLE

theorem gaussian_trig_integral {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}
    {n : Ω→ℝ} (hn : Measurable n) {d : ℝ} (hd : 0≤d)
    (hG : P.map n=gaussianReal 0 d.toNNReal) (w : ℝ) :
    (∫ x,Real.sin (w*n x)∂P)=0 ∧
      (∫ x,Real.cos (w*n x)∂P)=Real.exp (-(w^2*d)/2) := by
  haveI : IsProbabilityMeasure (P.map n) := hG.symm ▸ inferInstance
  haveI : IsProbabilityMeasure P := (Measure.isProbabilityMeasure_map_iff hn.aemeasurable).1 inferInstance
  have h := charFun_gaussianReal (μ:=0) (v:=d.toNNReal) w
  rw [← hG,charFun_apply_real,integral_map hn.aemeasurable (by fun_prop),Real.coe_toNNReal _ hd] at h
  have hExp : Integrable (fun x=>cexp ((w:ℂ)*(n x:ℂ)*I)) P :=
    Integrable.of_bound (by fun_prop) 1 (ae_of_all _ fun x=>by simp [Complex.norm_exp,Complex.mul_re,Complex.mul_im])
  have he (x : Ω) : ((w:ℂ)*(n x:ℂ)*I).re=0 := by simp [Complex.mul_re,Complex.mul_im]
  have hm (x : Ω) : ((w:ℂ)*(n x:ℂ)*I).im=w*n x := by simp [Complex.mul_re,Complex.mul_im]
  have hRe : (∫ x,(cexp ((w:ℂ)*(n x:ℂ)*I)).re∂P)= (∫ x,cexp ((w:ℂ)*(n x:ℂ)*I)∂P).re := integral_re hExp
  have hIm : (∫ x,(cexp ((w:ℂ)*(n x:ℂ)*I)).im∂P)= (∫ x,cexp ((w:ℂ)*(n x:ℂ)*I)∂P).im := integral_im hExp
  rw [h] at hRe hIm
  simp_rw [Complex.exp_re,Complex.exp_im,he,hm,Real.exp_zero,one_mul] at hRe hIm
  simp [Complex.exp_re,Complex.exp_im,Complex.mul_re,Complex.mul_im] at hRe hIm
  have hwR : ((w:ℂ)^2).re=w^2 := by norm_cast
  have hwI : ((w:ℂ)^2).im=0 := by rw [← Complex.ofReal_pow];exact Complex.ofReal_im _
  simp only [hwR,hwI,mul_zero,zero_div,Real.sin_zero,Real.cos_zero,neg_zero,mul_zero,mul_one] at hIm hRe
  refine ⟨hIm,?_⟩
  rw [hRe]
  congr 1
  ring

theorem brownian_weighted_trig {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {F : Filtration ℝ≥0 (inferInstance : MeasurableSpace Ω)} {B : ℝ≥0→Ω→ℝ}
    (hB : IsFilteredBrownianReal F B P) {s t : ℝ≥0} (hst : s≤t) {A : Set Ω}
    (hA : MeasurableSet[F s] A) {Y : Ω→ℝ} (hY : Measurable[F s] Y) (w : ℝ) :
    (∫ x in A,Y x*Real.sin (w*(B t x-B s x))∂P)=0 ∧
      (∫ x in A,Y x*Real.cos (w*(B t x-B s x))∂P)=
        Real.exp (-(w^2*((t:ℝ)-s))/2)*(∫ x in A,Y x∂P) := by
  let n (x : Ω) := B t x-B s x
  have hn : Measurable n := ((hB.2.1 t).mono (F.le t) le_rfl).sub ((hB.2.1 s).mono (F.le s) le_rfl)
  obtain ⟨hSin,hCos⟩ := gaussian_trig_integral hn (sub_nonneg.2 (NNReal.coe_le_coe.2 hst)) (filtered_brownian_increment_law hB hst) w
  let Z := A.indicator Y
  have hZ : Measurable[F s] Z := hY.indicator hA
  have hnZ : n ⟂ᵢ[P] Z := indep_of_indep_of_le_right (hB.2.2 s t hst) hZ.comap_le
  have hZm := hZ.mono (F.le s) le_rfl
  have hS : (∫ x, Z x*Real.sin (w*n x)∂P)=0 := by
    have hRead : Measurable[MeasurableSpace.comap n inferInstance] (fun x=>Real.sin (w*n x)) := Real.measurable_sin.comp ((measurable_const (a:=w)).mul (comap_measurable n))
    have hi : Z ⟂ᵢ[P] (fun x=>Real.sin (w*n x)) := indep_of_indep_of_le_right hnZ.symm hRead.comap_le
    have hI := IndepFun.integral_fun_mul_eq_mul_integral hi hZm.aestronglyMeasurable ((Real.measurable_sin.comp (measurable_const.mul hn)).aestronglyMeasurable)
    rw [hI,hSin,mul_zero]
  have hC : (∫ x, Z x*Real.cos (w*n x)∂P)= (∫ x,Z x∂P)*Real.exp (-(w^2*((t:ℝ)-s))/2) := by
    have hRead : Measurable[MeasurableSpace.comap n inferInstance] (fun x=>Real.cos (w*n x)) := Real.measurable_cos.comp ((measurable_const (a:=w)).mul (comap_measurable n))
    have hi : Z ⟂ᵢ[P] (fun x=>Real.cos (w*n x)) := indep_of_indep_of_le_right hnZ.symm hRead.comap_le
    have hI := IndepFun.integral_fun_mul_eq_mul_integral hi hZm.aestronglyMeasurable ((Real.measurable_cos.comp (measurable_const.mul hn)).aestronglyMeasurable)
    rw [hI,hCos]
  have hSm : (fun x=>Z x*Real.sin (w*n x))=A.indicator (fun x=>Y x*Real.sin (w*n x)) := funext fun x=>by by_cases hx:x∈A <;> simp [Z,hx]
  have hCm : (fun x=>Z x*Real.cos (w*n x))=A.indicator (fun x=>Y x*Real.cos (w*n x)) := funext fun x=>by by_cases hx:x∈A <;> simp [Z,hx]
  rw [hSm,integral_indicator (F.le s A hA)] at hS
  rw [hCm,integral_indicator (F.le s A hA),show Z=A.indicator Y from rfl,integral_indicator (F.le s A hA),mul_comm] at hC
  exact ⟨hS,hC⟩

end IGBlueprint.Lib.N21_3
