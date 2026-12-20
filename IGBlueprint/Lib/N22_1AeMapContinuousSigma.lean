import IGBlueprint.Lib.N22_1AeMapSigmaFinite
import IGBlueprint.Lib.N21_2GoodCode

set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory ProbabilityTheory
open scoped ENNReal Classical
namespace IGBlueprint.Lib.N22_1
open IGBlueprint N20_0 N21_2

/-- A standard-Borel sigma-finite source admits descent of arbitrary
predicates through its continuous plane-ray and field image. -/
theorem ae_map_continuous_pair_sigmaFinite {Ω : Type} [MeasurableSpace Ω] [StandardBorelSpace Ω] [Nonempty Ω]
    {U : Window} {P : Measure Ω} {I : Ω→PlaneRay×Fld U}
    (hI : AEMeasurable I P) [SigmaFinite (P.map I)]
    (hc : ∀ᵐ x∂P,(I x).1∈planeCont)
    {A : PlaneRay×Fld U→Prop} (hA : ∀ᵐ x∂P,A (I x)) :
    ∀ᵐ y∂P.map I,A y := by
  let E (x : PlaneRay×Fld U) : PlaneCode×Fld U := (encodePlane x.1,x.2)
  let D (x : PlaneCode×Fld U) : PlaneRay×Fld U := (decodePlane x.1,x.2)
  have hE : Measurable E := (measurable_encodePlane.comp measurable_fst).prodMk measurable_snd
  have hD : Measurable D := (measurable_decodePlane.comp measurable_fst).prodMk measurable_snd
  let I' := hI.mk I
  have hI' := hI.measurable_mk
  have hCont : ∀ᵐ x∂P.map I,x.1∈planeCont :=
    (ae_map_iff hI (measurableSet_planeCont.preimage measurable_fst)).2 hc
  have hDE : D∘E=ᵐ[P.map I] id := hCont.mono fun x hx=>Prod.ext (decodePlane_encode hx) rfl
  haveI : SigmaFinite ((P.map I).map E) := by
    apply SigmaFinite.of_map _ hD.aemeasurable
    rw [Measure.map_map hD hE,Measure.map_congr hDE,Measure.map_id]
    infer_instance
  have hEq : P.map (E∘I')=(P.map I).map E := by
    rw [←Measure.map_map hE hI',Measure.map_congr hI.ae_eq_mk.symm]
  letI : SigmaFinite (P.map (E∘I')) := hEq.symm ▸ inferInstance
  have hA' : ∀ᵐ x∂P,A (D (E (I' x))) := by
    filter_upwards [hA,hc,hI.ae_eq_mk] with x hx hcx hi
    change I x=I' x at hi
    rw [←hi,show D (E (I x))=I x from Prod.ext (decodePlane_encode hcx) rfl]
    exact hx
  have hB := ae_map_pred_sigmaFinite (hE.comp hI') (p:=A∘D) hA'
  rw [hEq] at hB
  filter_upwards [ae_of_ae_map hE.aemeasurable hB,hCont] with x hx hcx
  change A (D (E x)) at hx
  rwa [show D (E x)=x from Prod.ext (decodePlane_encode hcx) rfl] at hx

end IGBlueprint.Lib.N22_1
