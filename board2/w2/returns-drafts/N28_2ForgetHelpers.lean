import IGBlueprint.Lib.AeFactor
import IGBlueprint.Lib.N21_2AeDescendPred

set_option autoImplicit false
noncomputable section

open Set Filter MeasureTheory

namespace IGBlueprint.Lib.N28_2

/-- Existential geometric conclusions descend to the original
experiment after the recruited samples are forgotten, even when the
conclusion quantifies over all live real times and has no separate
measurability proof. Both original and auxiliary samples are read
through their genuine standard Borel codes. -/
theorem ae_descend_coded_extension {X Y X₀ Y₀ : Type*}
    [MeasurableSpace X] [MeasurableSpace Y] [MeasurableSpace X₀] [MeasurableSpace Y₀]
    [StandardBorelSpace X₀] [StandardBorelSpace Y₀] [Nonempty X₀] [Nonempty Y₀]
    {P : Measure X} {Q : Measure (X×Y)} [IsProbabilityMeasure Q]
    (hP : Q.map Prod.fst=P)
    {E : X→X₀} {D : X₀→X} {F : Y→Y₀} {G : Y₀→Y}
    (hE : Measurable E) (hD : Measurable D) (hF : Measurable F) (hG : Measurable G)
    (hPDE : ∀ᵐ x ∂P,D (E x)=x) (hGF : ∀ᵐ x ∂Q,G (F x.2)=x.2)
    {A : X→Prop} (hA : ∀ᵐ x ∂Q,A x.1) : ∀ᵐ x ∂P,A x := by
  let enc := Prod.map E F
  let dec := Prod.map D G
  have hEnc : Measurable enc := hE.prodMap hF
  have hDec : Measurable dec := hD.prodMap hG
  have hDE := ae_of_ae_map measurable_fst.aemeasurable (hP.symm ▸ hPDE)
  have hDecode : ∀ᵐ x ∂Q,dec (enc x)=x := by
    filter_upwards [hDE,hGF] with x hx hy
    exact Prod.ext hx hy
  let Q₀ := Q.map enc
  haveI : IsProbabilityMeasure Q₀ := (Measure.isProbabilityMeasure_map_iff hEnc.aemeasurable).2 inferInstance
  have hA₀ : ∀ᵐ x ∂Q₀,A (D x.1) := AeFactor.ae_map_code hEnc hDec hDecode hA
  have hDesc := N21_2.ae_map_pred_standard (P:=Q₀) measurable_fst (p:=A ∘ D) hA₀
  have hMap : Q₀.map Prod.fst=P.map E := by
    rw [show Q₀=Q.map enc from rfl,Measure.map_map measurable_fst hEnc,← hP,Measure.map_map hE measurable_fst]
    rfl
  rw [hMap] at hDesc
  filter_upwards [ae_of_ae_map hE.aemeasurable hDesc,hPDE] with x hx he
  exact he ▸ hx

end IGBlueprint.Lib.N28_2
