import IGBlueprint.Lib.N21_2GoodCode
import IGBlueprint.Lib.N21_2AeDescendPred
import IGBlueprint.CompactExits

set_option autoImplicit false
noncomputable section
open Set Filter Topology MeasureTheory ProbabilityTheory
open scoped ENNReal Classical
namespace IGBlueprint.Lib.N24_3
open IGBlueprint IGBlueprint.Lib N21_2 N20_0

/-- The continuous plane-ray locus admits a standard Borel code. This
allows descent of arbitrary almost-sure assertions through a stopped-pair
map, even though the ambient plane-ray sigma field is larger. -/
theorem ae_map_chartExit_pred {U V : Window} {P : Measure (ExitPair U)} [IsProbabilityMeasure P]
    {I : ExitPair U→ExitPair V} (hI : AEMeasurable I P)
    (hc : ∀ᵐ x∂P,x.1∈planeCont) (hcI : ∀ᵐ x∂P,(I x).1∈planeCont)
    {A : ExitPair V→Prop} (hA : ∀ᵐ x∂P,A (I x)) : ∀ᵐ y∂P.map I,A y := by
  let E (x : ExitPair U) : PlaneCode×Fld U := (encodePlane x.1,x.2)
  let D (x : PlaneCode×Fld U) : ExitPair U := (decodePlane x.1,x.2)
  have hE : Measurable E := (measurable_encodePlane.comp measurable_fst).prodMk measurable_snd
  have hD : Measurable D := (measurable_decodePlane.comp measurable_fst).prodMk measurable_snd
  have hDE : D ∘ E=ᵐ[P] id := hc.mono fun x hx=>Prod.ext (decodePlane_encode hx) rfl
  let Q := P.map E
  haveI : IsProbabilityMeasure Q := (Measure.isProbabilityMeasure_map_iff hE.aemeasurable).2 inferInstance
  have hQD : Q.map D=P := by
    change (P.map E).map D=P
    rw [Measure.map_map hD hE,Measure.map_congr hDE,Measure.map_id]
  let E' (x : ExitPair V) : PlaneCode×Fld V := (encodePlane x.1,x.2)
  let D' (x : PlaneCode×Fld V) : ExitPair V := (decodePlane x.1,x.2)
  have hE' : Measurable E' := (measurable_encodePlane.comp measurable_fst).prodMk measurable_snd
  let I' := hI.mk I
  have hI' : Measurable I' := hI.measurable_mk
  have hAE : ∀ᵐ x∂P,A (I' x) := by
    filter_upwards [hA,hI.ae_eq_mk] with x hx hy
    change I x=I' x at hy
    rwa [←hy]
  have hAE' : ∀ᵐ x∂Q,A (D' (E' (I' (D x)))) := by
    have hh : ∀ᵐ x∂P,A (D' (E' (I' x))) := by
      filter_upwards [hAE,hcI,hI.ae_eq_mk] with x hx hc he
      change I x=I' x at he
      rw [←he]
      change A (D' (E' (I x)))
      rw [show D' (E' (I x))=I x from Prod.ext (decodePlane_encode hc) rfl,he]
      exact hx
    exact ae_of_ae_map hD.aemeasurable (hQD.symm ▸ hh)
  letI : StandardBorelSpace (PlaneCode×Fld U) := StandardBorelSpace.prod
  letI : StandardBorelSpace (PlaneCode×Fld V) := StandardBorelSpace.prod
  have hh := ae_map_pred_standard (P:=Q) (p:=fun c=>A (D' c)) (hE'.comp (hI'.comp hD)) hAE'
  have hQmap : Q.map (E' ∘ I' ∘ D)=(P.map I).map E' := by
    change Q.map ((E' ∘ I') ∘ D)=(P.map I).map E'
    rw [←Measure.map_map (hE'.comp hI') hD,hQD,←Measure.map_map hE' hI']
    exact congrArg (Measure.map E') (Measure.map_congr hI.ae_eq_mk.symm)
  rw [hQmap] at hh
  have hcont : ∀ᵐ x∂P.map I,x.1∈planeCont :=
    (ae_map_iff hI (measurableSet_planeCont.preimage measurable_fst)).2 hcI
  filter_upwards [ae_of_ae_map hE'.aemeasurable hh,hcont] with x hx hy
  change A (D' (E' x)) at hx
  rwa [show D' (E' x)=x from Prod.ext (decodePlane_encode hy) rfl] at hx

end IGBlueprint.Lib.N24_3
