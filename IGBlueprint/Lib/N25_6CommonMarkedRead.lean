import IGBlueprint.Lib.N22_1MarkedSlices
import IGBlueprint.Lib.N25_6ProperStopPull
import IGBlueprint.Lib.N22_1AbsoluteRead

set_option autoImplicit false
noncomputable section
open Set Filter Topology MeasureTheory ProbabilityTheory
namespace IGBlueprint.Lib.N25_6
open IGBlueprint IGBlueprint.Lib N20_0 N21_2 N22_1 LQGMetric

/-- A single measurable clock and marked prefix read works on both
experiments. It is chosen from the proper stop, then transferred by
the exact equivalent compact ray law. -/
theorem exists_common_marked_read {U V : Window} (hV : exitWindow V U)
    {P : Measure (ExitPair U)} [SigmaFinite P]
    {J : Measure (PlaneRay×PlaneField)} [SigmaFinite J]
    (hP : ∀ᵐ x∂P,x.1∈planeCont)
    (hJ : ∀ᵐ x∂J,x.1∈planeCont ∧ x.1.generated)
    (hEq : Equivalent ((J.map Prod.fst).map (fun e=>e.exitRay V)) (P.map Prod.fst))
    {τ : PlaneRay→ℝ} (hτ : exitStop V P τ) :
    ∃ C : PlaneCode→ℝ×PlaneCode,Measurable C ∧
      RecordStop (J.map Prod.fst) PlaneRay.absolute (fun e=>τ (e.exitRay V)) ∧
      (∀ᵐ x∂P,C (encodePlane x.1)=historyCode (τ x.1,x.1.absolute (τ x.1))) ∧
      ∀ᵐ x∂J,C (encodePlane (x.1.exitRay V))=
        historyCode (markedObservation (fun e=>τ (e.exitRay V)) x) := by
  let τM := hτ.1.1.mk τ
  have ht : Measurable τM := hτ.1.1.measurable_mk
  let C (c : PlaneCode) : ℝ×PlaneCode :=
    (τM (decodePlane c),encodePlane ((decodePlane c).absolute (τM (decodePlane c))))
  have hC : Measurable C := (ht.comp measurable_decodePlane).prodMk
    (measurable_encodePlane.comp (measurable_absolute_cont measurable_decodePlane decodePlane_cont
      (ht.comp measurable_decodePlane)))
  obtain ⟨hStop,hRec⟩ := proper_stop_pull hV hP hJ hEq hτ
  refine ⟨C,hC,hStop,?_,?_⟩
  · filter_upwards [hP,ae_of_ae_map measurable_fst.aemeasurable hτ.1.1.ae_eq_mk] with x hx htx
    change τ x.1=τM x.1 at htx
    simp [C,historyCode,decodePlane_encode hx,←htx]
  · have hClip : AEMeasurable (fun e : PlaneRay=>e.exitRay V) (J.map Prod.fst) :=
      aemeasurable_exitRay measurable_id ((ae_map_iff measurable_fst.aemeasurable measurableSet_planeCont).2
        (hJ.mono fun _ h=>h.1)) V
    have hτ' := ae_of_ae_map measurable_fst.aemeasurable
      (ae_of_ae_map hClip (hEq.1.ae_le hτ.1.1.ae_eq_mk))
    filter_upwards [hJ,hRec,hτ'] with x hx hrec htx
    have hc : (x.1.exitRay V)∈planeCont :=
      ⟨⟨hx.1.1.1.comp (continuous_const.min continuous_id),hx.1.1.2.comp (continuous_const.min continuous_id)⟩,
        hx.1.2.comp (continuous_const.min continuous_id)⟩
    change τ (x.1.exitRay V)=τM (x.1.exitRay V) at htx
    simp only [C,decodePlane_encode hc,←htx]
    exact congrArg historyCode hrec.2.symm

end IGBlueprint.Lib.N25_6
