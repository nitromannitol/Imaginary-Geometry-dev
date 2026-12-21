import IGBlueprint.Lib.N22_1SlabFieldIntegrability
import IGBlueprint.Lib.N22_1PinnedPlaneSplit
import LQGMetric.Field.CircleAvgAffine

set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory ProbabilityTheory
open scoped ENNReal
namespace IGBlueprint.Lib.N22_1
open IGBlueprint IGBlueprint.Lib LQGMetric N25_2

/-- Once the exterior unit-mass center test has a second moment on a
finite absolute slab, every plane test has an integrable evaluation
on that slab. -/
theorem slab_all_tests_integrable {Ω : Type} [MeasurableSpace Ω]
    {P₀ : Measure Ω} [IsProbabilityMeasure P₀] {h : Ω→PlaneField}
    (hh : IsWholePlaneGFF h P₀)
    {J P : Measure (PlaneRay×PlaneField)} [IsProbabilityMeasure P]
    (hField : J.map Prod.snd=(P₀.prod volume).map (model 1 h))
    {c : ℝ≥0∞} (hc : c≠∞) (hDom : P≤c • J)
    {α : PlaneTest} (hα : mass α=1)
    (hY : MemLp (fun x=>x.2 α) 2 P) (φ : PlaneTest) :
    Integrable (fun x=>x.2 φ) P := by
  let ψ := pinZeroTest α hα φ
  let f (x : Ω) := h x ψ.1
  let ν := P₀.map f
  have hf : Measurable f := (measurable_distOn_apply _).comp hh.measurable
  haveI : IsProbabilityMeasure ν := (Measure.isProbabilityMeasure_map_iff hf.aemeasurable).2 inferInstance
  have hX2 : Integrable (fun x : ℝ=>x^2) ν :=
    (integrable_map_measure (continuous_id.pow 2).aestronglyMeasurable hf.aemeasurable).2
      (CircleAvg.integral_sq_pair hh ψ).1
  have hLaw : J.map (fun x=>(x.2 α,x.2 ψ.1))=volume.prod ν := by
    change J.map ((fun g : PlaneField=>(g α,g ψ.1))∘Prod.snd)=_
    rw [←Measure.map_map ((measurable_distOn_apply α).prodMk (measurable_distOn_apply ψ.1)) measurable_snd,hField]
    exact unpinned_center_zero_mode hh.measurable hα ψ.2
  have hI := slab_integrable_of_product hc hDom
    ((measurable_distOn_apply α).comp measurable_snd)
    ((measurable_distOn_apply ψ.1).comp measurable_snd)
    hLaw ((memLp_two_iff_integrable_sq hY.aestronglyMeasurable).1 hY) hX2
  have hYI : Integrable (fun x=>x.2 α) P := hY.integrable (by norm_num)
  have hh' := hI.add (hYI.const_mul (mass φ))
  have he : (fun x : PlaneRay×PlaneField=>x.2 φ)=
      ((fun h : PlaneField=>h ψ.1)∘Prod.snd)+(fun x=>mass φ*x.2 α) := by
    funext x
    simp [ψ,pinZeroTest,map_sub,map_smul]
  rw [he]
  exact hh' 

end IGBlueprint.Lib.N22_1
