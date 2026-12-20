import IGBlueprint.Lib.N22_1CollarProduct
import IGBlueprint.Lib.N22_1PlaneAmbientLaw

set_option autoImplicit false
noncomputable section
open Set Filter Topology MeasureTheory ProbabilityTheory
open scoped ENNReal
open QuantumZipper LQGMetric InteractingSLE.GFF
namespace IGBlueprint.Lib.N22_1
open IGBlueprint N25_2

/-- On genuine surviving windows a translated killed field is the
proper Dirichlet field with its actual harmonic bank mean, irrespective
of the chosen distribution on the trace. -/
theorem ambient_restrict_gffLaw {Ω : Type} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {U D : Window}
    (hDU : D≤U) (hD : ZBAdmissible D)
    {h : Ω→Fld U} (hh : IsZBGFFExtOn D U h P)
    {M : Fld U} {m : ℂ→ℝ} (hm : Harmonic (points D) m)
    (hM : Represents M (points D) m) :
    P.map (fun x=>restrictDist D (h x+M))=gffLaw D m := by
  have hml : LocallyIntegrableOn m (points D) volume := (continuousOn_of_harmonic hm).locallyIntegrableOn D.isOpen.measurableSet
  haveI := isProbabilityMeasure_gffLaw hD hml
  have hM' : restrictDist D M=regular D m := by
    apply fld_ext
    intro φ
    rw [restrictDist_apply,regular_apply hml]
    have he := hM (testIncl D U φ) (by rw [coe_testIncl hDU];exact φ.tsupport_subset)
    rwa [coe_testIncl hDU] at he
  have hZ : IsZeroBoundaryGFF D (fun x=>restrictDist D (h x)) P :=
    hh.isZeroBoundaryGFF_restrictDist hDU
  have hz := map_eq_gffLaw_zero hD hZ
  have hg := map_eq_gffLaw_zero hD (isZeroBoundaryGFF_gffLaw hD hml)
  have hmap : Measurable (fun T : Fld D=>T+regular D m) := measurable_add_fld _
  have he := congrArg (fun μ : Measure (Fld D)=>μ.map (fun T=>T+regular D m)) (hz.trans hg.symm)
  rw [Measure.map_map hmap hZ.measurable,Measure.map_map hmap (measurable_sub_fld _)] at he
  have e₁ : (fun x=>restrictDist D (h x+M))=(fun T : Fld D=>T+regular D m)∘fun x=>restrictDist D (h x) := by
    funext x
    rw [N25_2.restrictDist_add,hM']
    rfl
  have e₂ : (fun T : Fld D=>T+regular D m)∘(fun T=>T-regular D m)=id := by
    funext T
    simp
  rwa [e₂,Measure.map_id,←e₁] at he

/-- The joint collar law of a translated ambient killed field has
the same null sets as the product of the two bounded Dirichlet
references. Both collars lie inside the surviving domain. -/
theorem ambient_collar_equiv_product {Ω : Type} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {U D W₁ W₂ V₁ V₂ : Window}
    (hDU : D≤U) (hD : ZBAdmissible D)
    {h : Ω→Fld U} (hh : IsZBGFFExtOn D U h P)
    {M : Fld U} {m : ℂ→ℝ} (hm : Harmonic (points D) m)
    (hM : Represents M (points D) m)
    (hW₁ : W₁≤D) (hW₂ : W₂≤D) (hWne : (points (W₁⊔W₂)).Nonempty)
    (hb : Bornology.IsBounded (points (W₁⊔W₂))) (hd : Disjoint (points W₁) (points W₂))
    (hV₁ : insideCompactly V₁ W₁) (hV₂ : insideCompactly V₂ W₂) :
    Equivalent (P.map (fun x=>(restrictDist V₁ (h x+M),restrictDist V₂ (h x+M))))
      (((gffLaw W₁ (fun _=>0)).map (restrictDist V₁)).prod
        ((gffLaw W₂ (fun _=>0)).map (restrictDist V₂))) := by
  have h₁ : V₁≤D := (show V₁≤W₁ from fun _ hz=>hV₁.2 (subset_closure hz)).trans hW₁
  have h₂ : V₂≤D := (show V₂≤W₂ from fun _ hz=>hV₂.2 (subset_closure hz)).trans hW₂
  have hPair := proper_collar_equiv_product hD hm hW₁ hW₂ hWne hb hd hV₁ hV₂
  rw [←ambient_restrict_gffLaw hDU hD hh hm hM,Measure.map_map
    ((measurable_restrictDist V₁).prodMk (measurable_restrictDist V₂))
    (show Measurable (fun x=>restrictDist D (h x+M)) from (measurable_restrictDist D).comp ((measurable_add_fld M).comp hh.measurable))] at hPair
  have he : (fun T : Fld D=>(restrictDist V₁ T,restrictDist V₂ T))∘
      (fun x=>restrictDist D (h x+M))=
      fun x=>(restrictDist V₁ (h x+M),restrictDist V₂ (h x+M)) := by
    funext x
    exact Prod.ext (N25_2.restrictDist_restrictDist h₁ hDU _) (N25_2.restrictDist_restrictDist h₂ hDU _)
  rwa [he] at hPair

end IGBlueprint.Lib.N22_1
