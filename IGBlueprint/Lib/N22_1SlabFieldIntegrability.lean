import IGBlueprint.Lib.N22_1IntensityTranslate
import IGBlueprint.Lib.N22_1PlaneModel
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Function.L2Space

set_option autoImplicit false
noncomputable section
open Set Filter Topology MeasureTheory ProbabilityTheory
open scoped ENNReal
namespace IGBlueprint.Lib.N22_1
open IGBlueprint IGBlueprint.Lib LQGMetric N25_2

/-- A finite slab whose center evaluation has a second moment also
integrates every other test evaluation. This follows from the product
intensity of the constant mode and each mean-zero mode. -/
theorem slab_integrable_of_product {Ω : Type} [MeasurableSpace Ω]
    {T P : Measure Ω} [IsProbabilityMeasure P] {c : ℝ≥0∞} (hc : c≠∞)
    (hDom : P≤c • T) {Y X : Ω→ℝ} (hY : Measurable Y) (hX : Measurable X)
    {ν : Measure ℝ} [IsProbabilityMeasure ν]
    (hLaw : T.map (fun x=>(Y x,X x))=volume.prod ν)
    (hY2 : Integrable (fun x=>Y x ^ 2) P) (hX2 : Integrable (fun x : ℝ=>x^2) ν) :
    Integrable X P := by
  let f (z : ℝ×ℝ) := (1+z.1^2)⁻¹*z.2^2
  have hf : Measurable f := by unfold f; fun_prop
  have hi : Integrable f (volume.prod ν) :=
    integrable_inv_one_add_sq.smul_prod hX2
  rw [←hLaw] at hi
  have hi' := (integrable_map_measure hf.aestronglyMeasurable (hY.prodMk hX).aemeasurable).1 hi
  have hW : Integrable (fun x=>(1+Y x^2)⁻¹*X x^2) P :=
    Integrable.of_measure_le_smul hc hDom hi'
  have hZ := ((integrable_const (1:ℝ)).add hY2).add hW
  apply hZ.mono' hX.aestronglyMeasurable
  exact ae_of_all _ fun x=>by
    rw [Real.norm_eq_abs]
    have hD : 0<1+Y x^2 := by positivity
    have hh : 2*|X x|≤1+Y x^2+(1+Y x^2)⁻¹*X x^2 := by
      apply (le_of_mul_le_mul_right ?_ hD)
      have hcancel : (1+Y x^2)⁻¹*X x^2*(1+Y x^2)=X x^2 := by
        field_simp [hD.ne']
      rw [add_mul,hcancel]
      nlinarith [sq_nonneg ((1+Y x^2)-|X x|),sq_abs (X x)]
    change |X x|≤1+Y x^2+(1+Y x^2)⁻¹*X x^2
    linarith [abs_nonneg (X x)]

/-- The unpinned additive constant is independent of any fixed
mean-zero test evaluation in the sigma-finite field intensity. -/
theorem unpinned_center_zero_mode {Ω : Type} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {h : Ω→PlaneField} (hh : Measurable h)
    {α φ : PlaneTest} (hα : mass α=1) (hφ : mass φ=0) :
    ((P.prod volume).map (model 1 h)).map (fun g=>(g α,g φ))=
      volume.prod (P.map (fun x=>h x φ)) := by
  let M := model 1 h
  have hm := measurable_model 1 hh
  let b (x : Ω) := h x α
  let g (x : Ω) := h x φ
  have hb := (measurable_distOn_apply α).comp hh
  have hg := (measurable_distOn_apply φ).comp hh
  rw [Measure.map_map ((measurable_distOn_apply α).prodMk (measurable_distOn_apply φ)) hm]
  have he : (fun z : PlaneField=>(z α,z φ))∘M=fun x : Ω×ℝ=>(x.2+b x.1,g x.1) := by
    funext x
    apply Prod.ext
    · simp only [Function.comp_apply,M,model,GFFInv.addConst_apply,one_mul,Prod.fst,b]
      change h x.1 α+mass α*x.2=x.2+h x.1 α
      rw [hα,one_mul,add_comm]
    · simp only [Function.comp_apply,M,model,GFFInv.addConst_apply,one_mul,Prod.snd,g]
      change h x.1 φ+mass φ*x.2=h x.1 φ
      rw [hφ,zero_mul,add_zero]
  rw [he,←Measure.prod_swap (μ:=volume) (ν:=P)]
  let F (x : Ω×ℝ) := (x.2+b x.1,g x.1)
  have hF : Measurable F := (measurable_snd.add (hb.comp measurable_fst)).prodMk (hg.comp measurable_fst)
  change (((volume : Measure ℝ).prod P).map Prod.swap).map F = _
  exact (Measure.map_map hF measurable_swap).trans (volume_translate_joint hb hg)

end IGBlueprint.Lib.N22_1
