import IGBlueprint.Lib.N21_2LiftCoupling
import IGBlueprint.Lib.N1_1Cond
import IGBlueprint.Lib.N20_0Given

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal
namespace IGBlueprint.Lib.N21_2
open IGBlueprint

/-- The joint measure of an observation and a sampled variable determines
the completed conditional law as well. -/
theorem given_of_compProd_ae {Ω A B : Type} [MeasurableSpace Ω] [MeasurableSpace A]
    [MeasurableSpace B] {P : Measure Ω} [IsFiniteMeasure P] {f : Ω→A} {g : Ω→B}
    (hf : AEMeasurable f P) (hg : AEMeasurable g P) (κ : Kernel A B) [IsMarkovKernel κ]
    (h : P.map (fun x=>(f x,g x))=(P.map f) ⊗ₘ κ) : Given P f g κ := by
  let fm := hf.mk f
  let gm := hg.mk g
  have hfm := hf.measurable_mk
  have hgm := hg.measurable_mk
  have he : (fun x=>(fm x,gm x))=ᵐ[P] fun x=>(f x,g x) := by
    filter_upwards [hf.ae_eq_mk,hg.ae_eq_mk] with x hx hy
    change (hf.mk f x,hg.mk g x)=(f x,g x)
    rw [← hx,← hy]
  have h' : P.map (fun x=>(fm x,gm x))=(P.map fm) ⊗ₘ κ := by
    rw [Measure.map_congr hf.ae_eq_mk.symm,Measure.map_congr he,h]
  have hG : Given P fm gm κ := by
    refine ⟨hfm.aemeasurable,hgm.aemeasurable,κ.measurable.aemeasurable,
      ae_of_all _ fun _=>inferInstance,fun S T hS hT=>?_⟩
    have hE := congrArg (fun ν : Measure (A × B)=>ν (S ×ˢ T)) h'
    have hmap := setLIntegral_map (μ:=P) hS (κ.measurable_coe hT) hfm
    rw [Measure.map_apply (hfm.prodMk hgm) (hS.prod hT),Measure.compProd_apply_prod hS hT,hmap] at hE
    exact hE
  exact RMk.given_congr hG hf.ae_eq_mk.symm hg.ae_eq_mk.symm

/-- Enlarge a ray experiment by sampling a field from the joint disk
kernel given the initial record, while keeping the actual entire ray.
The disk kernel has the same radial marginal as the original restart. -/
theorem lift_given_joint {Ω A Y B : Type} [MeasurableSpace Ω] [MeasurableSpace A]
    [MeasurableSpace Y] [MeasurableSpace B] [Nonempty Y] [Nonempty B] [StandardBorelSpace B]
    {P : Measure Ω} [IsProbabilityMeasure P] {f : Ω→A} {g : Ω→Y}
    {R : A→Measure Y} (hR : Given P f g R)
    {L : A→Measure (Y × B)} (hL : AEMeasurable L (P.map f))
    (hprob : ∀ᵐ a∂P.map f,IsProbabilityMeasure (L a))
    (hmarg : ∀ᵐ a∂P.map f,(L a).map Prod.fst=R a) :
    ∃ Q : Measure (Ω × B),IsProbabilityMeasure Q ∧ Q.map Prod.fst=P ∧
      Given Q (fun x=>f x.1) (fun x=>(g x.1,x.2)) L := by
  obtain ⟨κ,hκ,hκL⟩ := N1_1.exists_markov_version hL hprob
  letI := hκ
  obtain ⟨η,hη,hηR,hpair⟩ := N1_1.map_pair_eq_compProd hR
  letI := hη
  let T := (P.map f) ⊗ₘ κ
  haveI : IsProbabilityMeasure (P.map f) :=
    (Measure.isProbabilityMeasure_map_iff hR.1).2 inferInstance
  haveI : IsProbabilityMeasure T := by dsimp [T];infer_instance
  have hκmap : κ.map Prod.fst=ᵐ[P.map f] η := by
    filter_upwards [hκL,hηR,hmarg] with a ha hb hc
    rw [Kernel.map_apply _ measurable_fst,ha,hc,hb]
  have hTmap : T.map (fun x=>(x.1,x.2.1))=P.map (fun x=>(f x,g x)) := by
    rw [hpair]
    change (T.map (Prod.map id Prod.fst))=_
    rw [show T=(P.map f) ⊗ₘ κ from rfl,← Measure.compProd_map measurable_fst,Measure.compProd_congr hκmap]
  let S := T.map (fun x : A × (Y × B)=>((x.1,x.2.1),x.2.2))
  have hSm : Measurable (fun x : A × (Y × B)=>((x.1,x.2.1),x.2.2)) := by fun_prop
  haveI : IsProbabilityMeasure S := by
    dsimp [S]; exact (Measure.isProbabilityMeasure_map_iff hSm.aemeasurable).2 inferInstance
  have hSfst : S.map Prod.fst=P.map (fun x=>(f x,g x)) := by
    rw [show S=T.map _ from rfl,Measure.map_map measurable_fst hSm]
    exact hTmap
  obtain ⟨Q,hQ,hQfst,hQmap⟩ := lift_coupling (hR.1.prodMk hR.2.1) hSfst
  letI := hQ
  have hfQ : AEMeasurable (fun x : Ω × B=>f x.1) Q := (hQfst.symm ▸ hR.1 : AEMeasurable f (Q.map Prod.fst)).comp_measurable measurable_fst
  have hgQ : AEMeasurable (fun x : Ω × B=>(g x.1,x.2)) Q :=
    ((hQfst.symm ▸ hR.2.1 : AEMeasurable g (Q.map Prod.fst)).comp_measurable measurable_fst).prodMk measurable_snd.aemeasurable
  have hfm : Q.map (fun x=>f x.1)=P.map f := by
    rw [← hQfst,AEMeasurable.map_map_of_aemeasurable (hQfst.symm ▸ hR.1) measurable_fst.aemeasurable]
    rfl
  have hQr : Q.map (fun x=>(f x.1,(g x.1,x.2)))=(Q.map (fun x=>f x.1)) ⊗ₘ κ := by
    have hr : Measurable (fun x : (A × Y) × B=>(x.1.1,(x.1.2,x.2))) := by fun_prop
    have he := congrArg (fun ν=>ν.map (fun x : (A × Y) × B=>(x.1.1,(x.1.2,x.2)))) hQmap
    have hM : AEMeasurable (fun x : Ω × B=>((f x.1,g x.1),x.2)) Q :=
      (hfQ.prodMk (measurable_fst.comp_aemeasurable hgQ)).prodMk measurable_snd.aemeasurable
    rw [AEMeasurable.map_map_of_aemeasurable hr.aemeasurable hM] at he
    rw [show S=T.map _ from rfl,Measure.map_map hr hSm] at he
    change Q.map _=T.map id at he
    rw [Measure.map_id] at he
    rw [hfm]
    exact he
  exact ⟨Q,hQ,hQfst,N20_0.given_kernel_congr (given_of_compProd_ae hfQ hgQ κ hQr) (hfm.symm ▸ hκL)⟩

end IGBlueprint.Lib.N21_2
