import IGBlueprint.Lib.N22_1ExitWitness
import IGBlueprint.Lib.N22_1PlaneExit
import IGBlueprint.Lib.N22_1EntranceJoinLaw
import IGBlueprint.Lib.N22_1MarkovCore
import IGBlueprint.Lib.N22_1AeMap

set_option autoImplicit false
set_option maxHeartbeats 2500000
noncomputable section
open Set Filter Topology MeasureTheory ProbabilityTheory
open scoped ENNReal Real Classical
namespace IGBlueprint.Lib.N22_1
open IGBlueprint IGBlueprint.Lib N21_2 N25_2 N20_0 LQGMetric

/-- A continuous-ray image of a standard Borel probability sample
supports descent of arbitrary almost-sure path predicates. -/
theorem ae_exit_source_pred {Ω : Type} [MeasurableSpace Ω] [StandardBorelSpace Ω] [Nonempty Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {U : Window} {I : Ω→ExitPair U}
    (hI : AEMeasurable I P) (hc : ∀ᵐ x∂P,(I x).1∈planeCont)
    {A : ExitPair U→Prop} (hA : ∀ᵐ x∂P,A (I x)) :
    ∀ᵐ y∂P.map I,A y := by
  let E (x : ExitPair U) : PlaneCode×Fld U := (encodePlane x.1,x.2)
  let D (x : PlaneCode×Fld U) : ExitPair U := (decodePlane x.1,x.2)
  have hE : Measurable E := (measurable_encodePlane.comp measurable_fst).prodMk measurable_snd
  let I' := hI.mk I
  have hI' := hI.measurable_mk
  have hAE : ∀ᵐ x∂P,A (D (E (I' x))) := by
    filter_upwards [hA,hc,hI.ae_eq_mk] with x hx hcx hi
    change I x=I' x at hi
    rw [←hi,show D (E (I x))=I x from Prod.ext (decodePlane_encode hcx) rfl]
    exact hx
  have hA' : ∀ᵐ c∂P.map (E∘I'),A (D c) :=
    ae_map_pred_standard (P:=P) (p:=A∘D) (hE.comp hI') hAE
  rw [←Measure.map_map hE hI',Measure.map_congr hI.ae_eq_mk.symm] at hA'
  have hC := (ae_map_iff hI (measurableSet_planeCont.preimage measurable_fst)).2 hc
  filter_upwards [ae_of_ae_map hE.aemeasurable hA',hC] with x hx hcx
  change A (D (E x)) at hx
  rwa [show D (E x)=x from Prod.ext (decodePlane_encode hcx) rfl] at hx

/-- For the genuine tilted entrance sample followed by any proper-field
resampling with the target field marginal, the candidate joint is a
GFF coupling with precisely the required stopped geometry. -/
theorem exit_candidate_geometry {p : Seed} (hp : p.good) {U V : Window} {m : ℂ→ℝ}
    (hU : properData U m) (hV : exitWindow V U)
    {Q : Measure N21_2.EntranceSample} [IsProbabilityMeasure Q]
    (hQ : Q.map (fun x=>(entranceJoin p x).1)=p.rayLaw)
    {P : Measure (N21_2.EntranceSample×ℤ)} [IsProbabilityMeasure P]
    (hP : P≪Q.prod (Measure.count : Measure ℤ))
    (κ : Kernel (N21_2.EntranceSample×ℤ) (Fld U)) [IsMarkovKernel κ]
    (hField : (P ⊗ₘ κ).map Prod.snd=gffLaw U m) :
    let R := P ⊗ₘ κ
    let J := R.map (fun x=>((liftRay (entranceJoin p x.1.1).1 x.1.2).exitRay V,x.2))
    GFF J Prod.snd m ∧
      ∀ᵐ x∂J,x.1.stoppedAt V ∧ x.1.admissibleTo (x.1.exitTime V) ∧
        (p.ρ=0→x.1.passiveTo (x.1.exitTime V)) := by
  intro R J
  let Ω := (N21_2.EntranceSample×ℤ)×Fld U
  let e (x : Ω) := liftRay (entranceJoin p x.1.1).1 x.1.2
  let I (x : Ω) : ExitPair U := ((e x).exitRay V,x.2)
  have hE : Measurable e := measurable_liftRay (measurable_fst.comp ((measurable_entranceJoin p).comp measurable_fst.fst))
    (fun x=>decodePlane_cont (x.1.1.1 0).1) measurable_fst.snd
  have hC (x : Ω) : e x∈planeCont := liftRay_cont (decodePlane_cont (x.1.1.1 0).1) _
  have hI : AEMeasurable I R := (aemeasurable_exitRay hE (ae_of_all R hC) V).prodMk measurable_snd.aemeasurable
  haveI : IsProbabilityMeasure R := inferInstance
  haveI : IsProbabilityMeasure J := (Measure.isProbabilityMeasure_map_iff hI).2 inferInstance
  have hJf : J.map Prod.snd=gffLaw U m := by
    rw [show J=R.map I from rfl,measurable_snd.aemeasurable.map_map_of_aemeasurable hI]
    exact hField
  have hm : LocallyIntegrableOn m (points U) := (continuousOn_of_harmonic hU.2.2.2.2).locallyIntegrableOn U.isOpen.measurableSet
  refine ⟨(gff_iff hm).2 ⟨inferInstance,measurable_snd,?_⟩,?_⟩
  · apply InteractingSLE.WangWu.isZeroBoundaryGFF_of_map_eq (isZeroBoundaryGFF_gffLaw hU.1.2 hm)
      ((measurable_sub_fld _).comp measurable_snd)
    rw [←Measure.map_map (measurable_sub_fld _) measurable_snd,hJf]
  · have hQN : ∀ᵐ x∂Q,(entranceJoin p x).1.canonical :=
      ae_of_ae_map (measurable_fst.comp (measurable_entranceJoin p)).aemeasurable (hQ.symm ▸ rayLaw_canonical p hp)
    have hProd : ∀ᵐ z∂Q.prod (Measure.count : Measure ℤ),(entranceJoin p z.1).1.canonical := by
      have hf : ∀ᵐ z∂(Q.prod (Measure.count : Measure ℤ)).map Prod.fst,(entranceJoin p z).1.canonical := by
        rw [Measure.map_fst_prod]
        exact Measure.smul_absolutelyContinuous.ae_le hQN
      exact ae_of_ae_map measurable_fst.aemeasurable hf
    have hcan : ∀ᵐ x∂R,∀ t,(e x).canonicalTo t := by
      have h := ae_of_ae_map measurable_fst.aemeasurable ((Measure.fst_compProd P κ).symm ▸ hP.ae_le hProd)
      exact h.mono fun x hx t=>liftRay_canonical (hx.2 t) x.1.2
    have hIcont : ∀ᵐ x∂R,(I x).1∈planeCont := ae_of_all _ fun x=>
      ⟨⟨(hC x).1.1.comp (continuous_const.min continuous_id),(hC x).1.2.comp (continuous_const.min continuous_id)⟩,
        (hC x).2.comp (continuous_const.min continuous_id)⟩
    letI : StandardBorelSpace (PlaneCode×DiskField) := StandardBorelSpace.prod
    letI : ∀ n : ℕ,MeasurableSpace (PlaneCode×DiskField) := fun _=>inferInstance
    letI : ∀ n : ℕ,StandardBorelSpace (PlaneCode×DiskField) := fun _=>inferInstance
    letI : StandardBorelSpace EntranceSequence := @StandardBorelSpace.pi_countable ℕ inferInstance (fun _=>PlaneCode×DiskField) (fun _=>inferInstance) (fun _=>StandardBorelSpace.prod)
    letI : Nonempty EntranceSequence := ⟨fun _=>(default,0)⟩
    letI : StandardBorelSpace N21_2.EntranceSample := StandardBorelSpace.prod
    letI : StandardBorelSpace (N21_2.EntranceSample×ℤ) := StandardBorelSpace.prod
    letI : StandardBorelSpace Ω := StandardBorelSpace.prod
    apply ae_exit_source_pred hI hIcont
    filter_upwards [hcan] with x hx
    have hGe : (e x).generated := fun t=>(hx t).1
    have hHit := generated_has_exit hGe hV.1 (hV.2.2.1.isBounded.subset subset_closure)
    obtain ⟨hT,hStop⟩ := exitRay_stopped_of_hit hV.1 (hC x).1.2 (hGe 0).1 hHit
    refine ⟨hStop,?_,?_⟩
    · change ((e x).exitRay V).admissibleTo (((e x).exitRay V).exitTime V)
      rw [hT]
      exact admissibleTo_absolute ⟨(hx ((e x).exitTime V)).1,(hx ((e x).exitTime V)).2.1⟩ le_rfl
    · intro _
      change ((e x).exitRay V).passiveTo (((e x).exitRay V).exitTime V)
      rw [hT]
      exact passiveTo_absolute (hx ((e x).exitTime V)).2 le_rfl

end IGBlueprint.Lib.N22_1
