import Mathlib.Probability.Independence.Basic
import Mathlib.Probability.Independence.InfinitePi

set_option autoImplicit false
noncomputable section

open Set Filter MeasureTheory ProbabilityTheory

namespace IGBlueprint.Lib.N28_2

/-- Independent early/late observations on each of two independently
sampled spaces remain independent when paired. -/
theorem indep_product_observations {Ω Ξ X Y Z T : Type*}
    [MeasurableSpace Ω] [MeasurableSpace Ξ] [MeasurableSpace X] [MeasurableSpace Y]
    [MeasurableSpace Z] [MeasurableSpace T]
    {P : Measure Ω} [IsProbabilityMeasure P] {Q : Measure Ξ} [IsProbabilityMeasure Q]
    {A : Ω→X} {B : Ξ→Y} {C : Ω→Z} {D : Ξ→T}
    (hA : Measurable A) (hB : Measurable B) (hC : Measurable C) (hD : Measurable D)
    (hAC : IndepFun A C P) (hBD : IndepFun B D Q) :
    IndepFun (fun x : Ω×Ξ=>(A x.1,B x.2)) (fun x=>(C x.1,D x.2)) (P.prod Q) := by
  let μa := P.map A
  let μb := Q.map B
  let μc := P.map C
  let μd := Q.map D
  haveI : IsProbabilityMeasure μa := (Measure.isProbabilityMeasure_map_iff hA.aemeasurable).2 inferInstance
  haveI : IsProbabilityMeasure μb := (Measure.isProbabilityMeasure_map_iff hB.aemeasurable).2 inferInstance
  haveI : IsProbabilityMeasure μc := (Measure.isProbabilityMeasure_map_iff hC.aemeasurable).2 inferInstance
  haveI : IsProbabilityMeasure μd := (Measure.isProbabilityMeasure_map_iff hD.aemeasurable).2 inferInstance
  have h₁ := measurePreserving_prodAssoc μa μc (μb.prod μd)
  have h₂ := (MeasurePreserving.id μa).prod (MeasurePreserving.symm MeasurableEquiv.prodAssoc (measurePreserving_prodAssoc μc μb μd))
  have h₃ := (MeasurePreserving.id μa).prod ((measurePreserving_swap (μ:=μc) (ν:=μb)).prod (MeasurePreserving.id μd))
  have h₄ := (MeasurePreserving.id μa).prod (measurePreserving_prodAssoc μb μc μd)
  have h₅ := MeasurePreserving.symm MeasurableEquiv.prodAssoc (measurePreserving_prodAssoc μa μb (μc.prod μd))
  have hPerm : MeasurePreserving (fun x : (X×Z)×(Y×T)=>((x.1.1,x.2.1),(x.1.2,x.2.2)))
      ((μa.prod μc).prod (μb.prod μd)) ((μa.prod μb).prod (μc.prod μd)) :=
    h₅.comp (h₄.comp (h₃.comp (h₂.comp h₁)))
  rw [indepFun_iff_map_prod_eq_prod_map_map ((hA.comp measurable_fst).prodMk (hB.comp measurable_snd)).aemeasurable
    ((hC.comp measurable_fst).prodMk (hD.comp measurable_snd)).aemeasurable]
  let L (x : Ω×Ξ) := ((A x.1,C x.1),(B x.2,D x.2))
  have hL : Measurable L := (hA.prodMk hC).prodMap (hB.prodMk hD)
  have hLlaw : (P.prod Q).map L=(μa.prod μc).prod (μb.prod μd) := by
    rw [←Measure.map_prod_map P Q (hA.prodMk hC) (hB.prodMk hD),
      hAC.map_prod_eq_prod_map_map hA.aemeasurable hC.aemeasurable,hBD.map_prod_eq_prod_map_map hB.aemeasurable hD.aemeasurable]
    rfl
  rw [show (fun x : Ω×Ξ=>((A x.1,B x.2),(C x.1,D x.2)))=(fun x : (X×Z)×(Y×T)=>((x.1.1,x.2.1),(x.1.2,x.2.2)))∘L from rfl,
    ←Measure.map_map hPerm.measurable hL,hLlaw,hPerm.map_eq,←Measure.map_prod_map P Q hA hB,←Measure.map_prod_map P Q hC hD]

/-- Independent auxiliary coins split exactly into the finite initial
coordinates and all remaining coordinates of the infinite product. -/
theorem independent_coin_cut {T : Type*} [MeasurableSpace T] (ν : Measure T)
    [IsProbabilityMeasure ν] (N : ℕ) :
    IndepFun (fun x : ℕ→T=>fun i : {i : ℕ // i<N}=>x i.1)
      (fun x=>fun i : {i : ℕ // ¬i<N}=>x i.1) (Measure.infinitePi (fun _ : ℕ=>ν)) := by
  let P := Measure.infinitePi (fun _ : ℕ=>ν)
  let m (i : ℕ) := MeasurableSpace.comap (fun x : ℕ→T=>x i) inferInstance
  have hInd : iIndepFun (fun i (x : ℕ→T)=>x i) P :=
    iIndepFun_infinitePi (X:=fun _ x=>x) (fun _=>measurable_id)
  have hm : iIndep m P := (iIndepFun_iff_iIndep _ _ _).1 hInd
  have hle (i : ℕ) : m i≤inferInstance := measurable_pi_apply i
  have hDis : Disjoint {i : ℕ | i<N} {i : ℕ | ¬i<N} := disjoint_left.2 fun _ h hn=>hn h
  have h := indep_iSup_of_disjoint hle hm hDis
  rw [IndepFun_iff_Indep,MeasurableSpace.comap_process_pi,MeasurableSpace.comap_process_pi,iSup_subtype,iSup_subtype]
  exact h

end IGBlueprint.Lib.N28_2
