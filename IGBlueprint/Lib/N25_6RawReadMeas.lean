import IGBlueprint.Lib.AeFactor
import IGBlueprint.Lib.N21_1PairCode
import IGBlueprint.Lib.N21_2PlaneCode
import IGBlueprint.Lib.N22_1AeMapContinuousSigma

set_option autoImplicit false
noncomputable section
open Set Filter Topology MeasureTheory
open scoped NNReal ENNReal
namespace IGBlueprint.Lib.N25_6
open IGBlueprint IGBlueprint.Lib N20_0 N21_1Pair N21_2 LQGMetric

/-- A raw radial-and-field observation factors measurably through
the standard Borel codes whenever its read on the actual probability
source is measurable and both involved paths are continuous. -/
theorem aemeasurable_radial_field_of_source {Ω : Type} [MeasurableSpace Ω]
    [StandardBorelSpace Ω] [Nonempty Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {U : Window} {R : Ω→PlaneRay×Fld U} (hR : Measurable R)
    (hCont : ∀ᵐ x∂P,(R x).1∈planeCont)
    {V : Window} {G : PlaneRay×Fld U→Radial×Fld V}
    (hG : AEMeasurable (G∘R) P)
    (hGcont : ∀ᵐ x∂P,Continuous (G (R x)).1.W ∧ ∀ i,Continuous ((G (R x)).1.V i)) :
    AEMeasurable G (P.map R) := by
  letI : StandardBorelSpace (PlaneCode×Fld U) := StandardBorelSpace.prod
  letI : StandardBorelSpace (RadialCode×Fld V) := StandardBorelSpace.prod
  let E (z : PlaneRay×Fld U) : PlaneCode×Fld U := (encodePlane z.1,z.2)
  let D (z : PlaneCode×Fld U) : PlaneRay×Fld U := (decodePlane z.1,z.2)
  let e (z : Radial×Fld V) : RadialCode×Fld V := (encodeRadial z.1,z.2)
  let d (z : RadialCode×Fld V) : Radial×Fld V := (decodeRadial z.1,z.2)
  have hE : Measurable E := (measurable_encodePlane.comp measurable_fst).prodMk measurable_snd
  have he : Measurable e := (measurable_encodeRadial.comp measurable_fst).prodMk measurable_snd
  have hd : Measurable d := (measurable_decodeRadial.comp measurable_fst).prodMk measurable_snd
  let f := e∘G∘R
  have hf : AEMeasurable f P := he.comp_aemeasurable hG
  have hD (x : Ω) (hx : (R x).1∈planeCont) : D (E (R x))=R x :=
    Prod.ext (decodePlane_encode hx) rfl
  have hread : ∀ᵐ x∂P,hf.mk f x=(e∘G∘D) ((E∘R) x) := by
    filter_upwards [hf.ae_eq_mk,hCont] with x hx hc
    rw [←hx]
    dsimp [f]
    rw [hD x hc]
  have hφ : AEMeasurable (e∘G∘D) (P.map (E∘R)) :=
    AeFactor.aemeasurable_of_factor (hE.comp hR) hf.measurable_mk hread
  have hJ : P.map (E∘R)=(P.map R).map E := (Measure.map_map hE hR).symm
  rw [hJ] at hφ
  have hψ : AEMeasurable (d∘e∘G∘D∘E) (P.map R) :=
    hd.comp_aemeasurable (hφ.comp_measurable hE)
  apply hψ.congr
  have hEq : ∀ᵐ x∂P,(d∘e∘G∘D∘E) (R x)=G (R x) := by
    filter_upwards [hCont,hGcont] with x hc hg
    dsimp only [Function.comp_apply]
    rw [hD x hc]
    exact Prod.ext (decodeRadial_encode hg) rfl
  letI : IsProbabilityMeasure (P.map R) :=
    (Measure.isProbabilityMeasure_map_iff hR.aemeasurable).2 inferInstance
  exact N22_1.ae_map_continuous_pair_sigmaFinite hR.aemeasurable hCont hEq

end IGBlueprint.Lib.N25_6
