import IGBlueprint.Lib.N28_2ProperLocalKernel
import IGBlueprint.Lib.N22_1AbsoluteExitExistence
import IGBlueprint.Lib.N22_1AeMapSourceSigma

set_option autoImplicit false
noncomputable section

open Set Filter Topology MeasureTheory ProbabilityTheory
open scoped ENNReal
open LQGMetric

namespace IGBlueprint.Lib.N28_2
open IGBlueprint IGBlueprint.Lib N22_1 N21_2 N20_0

/-- The proper compact-exit experiment has one actual absolute
entrance source which transfers every conull assertion about its
joint retained field and complete marked stopped code. The assertion
may quantify over arbitrary subsequent charts or selected contacts.
This is the reverse seam identity plus the original absolute exit
uniqueness, applied to the same source on which entrance graph tests
are preimposed. -/
theorem proper_entrance_retained_carrier {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {h : Ω→PlaneField}
    (hh : IsNormalizedWPGFF h P) {p : Seed} (hp : p.good)
    {U V O : Window} {m : ℂ→ℝ} (hU : properData U m) (hV : exitWindow V U)
    (G : ExitSeamSetup U O (closure (points V)))
    {J : Measure (ExitPair U)} (hJ : ExitPrescription p m V J)
    (hUnique : ∀ S S' : Measure (PlaneRay×PlaneField),AbsoluteExitLaw p V S → AbsoluteExitLaw p V S' →
      S.map Prod.snd=(P.prod volume).map (model 1 h) → S'.map Prod.snd=(P.prod volume).map (model 1 h) → S=S') :
    ∃ Q : Measure EntranceSample,∃ _ : IsProbabilityMeasure Q,∃ F : EntranceSample→PlaneField,
      Measurable F ∧ Q.map (entranceJoin p)=entrance p ∧
      (∀ᵐ y∂Q,reduceField p.r (F y)=reduceField p.r y.2) ∧
      let T := ENNReal.ofReal p.r • (Q.prod (Measure.count : Measure ℤ))
      let I := absoluteSampler p F
      let C := fun y=> (restrictDist G.A (I y).2,encodePlane ((I y).1.exitRay V))
      let S := T.map (fun y=>((I y).1.exitRay V,(I y).2))
      AbsoluteExitLaw p V S ∧ S.map Prod.snd=(P.prod volume).map (model 1 h) ∧
      ∀ B : Fld G.A×PlaneCode→Prop,(∀ᵐ y∂Q.prod (Measure.count : Measure ℤ),B (C y)) →
        ∀ᵐ x∂J,B (restrictDist G.A x.2,encodePlane x.1) := by
  obtain ⟨Q,hQ,F,hF,hJoin,hRed,hS,hField⟩ := exists_absolute_exit_with_source p hp hV hh.1
  letI := hQ
  let T := ENNReal.ofReal p.r • (Q.prod (Measure.count : Measure ℤ))
  let I := absoluteSampler p F
  let L := fun y=>((I y).1.exitRay V,(I y).2)
  let C := fun y=>(restrictDist G.A (I y).2,encodePlane ((I y).1.exitRay V))
  let S := T.map L
  obtain ⟨S',hS',hField',d,hd,hRet⟩ := proper_retained_code_tilt hh hU hV G rfl hJ
  rw [←hUnique S S' hS hS' hField hField'] at hRet
  let D := fun x : PlaneRay×PlaneField=>(restrictDist G.A x.2,encodePlane x.1)
  have hDm : Measurable D := ((measurable_restrictDist G.A).comp measurable_snd).prodMk
    (measurable_encodePlane.comp measurable_fst)
  have hI := measurable_absoluteSampler p hF
  have hCont : ∀ᵐ x∂T,(I x).1∈planeCont := ae_of_all _ fun x=>
    liftRay_cont (decodePlane_cont (x.1.1 0).1) x.2
  have hL : AEMeasurable L T := (aemeasurable_exitRay (measurable_fst.comp hI) hCont V).prodMk
    ((measurable_snd.comp hI).aemeasurable)
  have hC : AEMeasurable C T := hDm.comp_aemeasurable hL
  have hMap : T.map C=S.map D := (AEMeasurable.map_map_of_aemeasurable hDm.aemeasurable hL).symm
  have hDom : J.map (fun x=>(restrictDist G.A x.2,encodePlane x.1))≪T.map C := by
    rw [hMap,hRet]
    exact Measure.withDensity_absolutelyContinuous _ _
  letI : StandardBorelSpace (PlaneCode×DiskField) := StandardBorelSpace.prod
  letI : ∀ n : ℕ,MeasurableSpace (PlaneCode×DiskField) := fun _=>inferInstance
  letI : ∀ n : ℕ,StandardBorelSpace (PlaneCode×DiskField) := fun _=>inferInstance
  letI : StandardBorelSpace EntranceSequence := @StandardBorelSpace.pi_countable ℕ inferInstance
    (fun _=>PlaneCode×DiskField) (fun _=>inferInstance) (fun _=>StandardBorelSpace.prod)
  letI : Nonempty EntranceSequence := ⟨fun _=>(default,0)⟩
  letI : StandardBorelSpace EntranceSample := StandardBorelSpace.prod
  letI : StandardBorelSpace (EntranceSample×ℤ) := StandardBorelSpace.prod
  haveI : SigmaFinite T := by
    rw [←ENNReal.coe_toNNReal (ENNReal.ofReal_ne_top (r:=p.r))]
    infer_instance
  refine ⟨Q,hQ,F,hF,hJoin,hRed,hS,hField,fun B hB=>?_⟩
  have hBT : ∀ᵐ y∂T,B (C y) := Measure.smul_absolutelyContinuous.ae_le hB
  have hB' : ∀ᵐ y∂T,B (hC.mk C y) := by
    filter_upwards [hBT,hC.ae_eq_mk] with y hy he
    rwa [←he]
  have hBD := ae_map_pred_source_sigmaFinite hC.measurable_mk hB'
  rw [Measure.map_congr hC.ae_eq_mk.symm] at hBD
  exact ae_of_ae_map (((measurable_restrictDist G.A).comp measurable_snd).prodMk
    (measurable_encodePlane.comp measurable_fst)).aemeasurable (hDom.ae_le hBD)

end IGBlueprint.Lib.N28_2
