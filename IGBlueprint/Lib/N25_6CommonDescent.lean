import IGBlueprint.Lib.N25_6MaxFiberCode
import IGBlueprint.Lib.N22_1AeMapSigmaFinite

set_option autoImplicit false
noncomputable section
open Set Filter Topology MeasureTheory
namespace IGBlueprint.Lib.N25_6
open IGBlueprint IGBlueprint.Lib N20_0 N21_2 N22_1 LQGMetric

/-- In a common observation of the full continuous maximal record and
one reference field, arbitrary almost-everywhere assertions on the
proper side descend to its exact original marginal. Code both fields
and all compact records before using standard-Borel disintegration. -/
theorem ae_maxPair_of_common {U : Window} {P : Measure (MaxPair U×HField)}
    [IsProbabilityMeasure P] {μ : Measure (MaxPair U)}
    (hP : P.map Prod.fst=μ)
    (hc : ∀ᵐ x∂μ,∀ j,x.1 j∈planeCont)
    {Q : MaxPair U→Prop} (hQ : ∀ᵐ x∂P,Q x.1) :
    ∀ᵐ x∂μ,Q x := by
  let C := (ℕ→PlaneCode)×Fld U
  letI : StandardBorelSpace (ℕ→PlaneCode) := @StandardBorelSpace.pi_countable ℕ inferInstance
    (fun _=>PlaneCode) (fun _=>inferInstance) (fun _=>inferInstance)
  letI : StandardBorelSpace C := StandardBorelSpace.prod
  letI : StandardBorelSpace (C×HField) := StandardBorelSpace.prod
  letI : Nonempty (C×HField) := ⟨((fun _=>default,0),0)⟩
  let E (x:MaxPair U×HField) : C×HField := (maxPairCode x.1,x.2)
  let D (x:C×HField) : MaxPair U×HField := (maxPairDecode x.1,x.2)
  have hE : Measurable E := (measurable_maxPairCode.comp measurable_fst).prodMk measurable_snd
  have hD : Measurable D := (measurable_maxPairDecode.comp measurable_fst).prodMk measurable_snd
  have hCont : ∀ᵐ x∂P,∀ j,x.1.1 j∈planeCont :=
    ae_of_ae_map measurable_fst.aemeasurable (hP.symm ▸ hc)
  have hDE : D∘E=ᵐ[P]id := hCont.mono fun x hx=>Prod.ext (maxPairDecode_code hx) rfl
  let P' := P.map E
  haveI : IsProbabilityMeasure P':=(Measure.isProbabilityMeasure_map_iff hE.aemeasurable).2 inferInstance
  have hPP : P'.map D=P := by rw [Measure.map_map hD hE,Measure.map_congr hDE,Measure.map_id]
  have hQ' : ∀ᵐ x∂P',Q (maxPairDecode x.1) :=
    ae_of_ae_map hD.aemeasurable (hPP.symm ▸ hQ)
  have hC' : P'.map Prod.fst=μ.map (maxPairCode (U:=U)) := by
    rw [Measure.map_map measurable_fst hE,show (Prod.fst∘E : MaxPair U×HField → C)=maxPairCode∘Prod.fst from rfl,
      ←Measure.map_map measurable_maxPairCode measurable_fst,hP]
  have hQ'' := ae_map_pred_sigmaFinite (P:=P') (f:=Prod.fst)
    measurable_fst (p:=Q∘maxPairDecode) hQ'
  rw [hC'] at hQ''
  filter_upwards [ae_of_ae_map measurable_maxPairCode.aemeasurable hQ'',hc] with x hx hcx
  change Q (maxPairDecode (maxPairCode x)) at hx
  rwa [maxPairDecode_code hcx] at hx

end IGBlueprint.Lib.N25_6
