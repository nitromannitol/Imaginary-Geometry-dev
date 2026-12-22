import InteractingSLE.GFF.Markov
import IGBlueprint.Lib.N25_6CommonMarkedRead
import IGBlueprint.Lib.N25_6RetainedFiber
import IGBlueprint.Lib.N22_1GivenPullAE
import IGBlueprint.Lib.N22_1SigmaDisintegrate

set_option autoImplicit false
noncomputable section
open Set Filter Topology MeasureTheory ProbabilityTheory
namespace IGBlueprint.Lib.N25_6
open IGBlueprint IGBlueprint.Lib N20_0 N21_2 N22_1 LQGMetric
open InteractingSLE.GFF (restrictDist measurable_restrictDist)

/-- The actual compact-exit sample and full absolute sample are coded
with their whole continuous paths. The common retained observation
clips only the latter's path and retains the same field window. -/
def properRetainedCode {U : Window} (A : Window) (x : PlaneCode×Fld U) : PlaneCode×Fld A :=
  (x.1,restrictDist A x.2)

def absoluteRetainedCode (V A : Window) (x : PlaneCode×PlaneField) : PlaneCode×Fld A :=
  (encodePlane ((decodePlane x.1).exitRay V),restrictDist A x.2)

theorem measurable_properRetainedCode {U : Window} (A : Window) :
    Measurable (properRetainedCode (U:=U) A) :=
  measurable_fst.prodMk ((measurable_restrictDist A).comp measurable_snd)

theorem measurable_absoluteRetainedCode (V A : Window) : Measurable (absoluteRetainedCode V A) := by
  have hclip : Measurable (fun x : PlaneCode×PlaneField=>(decodePlane x.1).exitRay V) := by
    have hm := (measurable_exitRay_version V).comp (measurable_decodePlane.comp
      (measurable_fst : Measurable (Prod.fst : PlaneCode×PlaneField → PlaneCode)))
    convert hm using 1
    funext x
    simp [planeContinuous,decodePlane_cont]
  exact (measurable_encodePlane.comp hclip).prodMk ((measurable_restrictDist A).comp measurable_snd)

/-- One pair of full conditional code kernels exists on the common
marked record, with equivalent retained conditional laws. The actual
proper identity kernel is recovered by decoding its sample code. -/
theorem exists_proper_fiber_pair {U V A : Window}
    {P : Measure (ExitPair U)} [IsFiniteMeasure P]
    {J : Measure (PlaneRay×PlaneField)}
    (hJ : ∀ᵐ x∂J,x.1∈planeCont)
    (hEq : Equivalent (P.map (fun x=>(x.1,restrictDist A x.2)))
      (J.map (fun x=>(x.1.exitRay V,restrictDist A x.2))))
    (C : PlaneCode→ℝ×PlaneCode) (hC : Measurable C)
    [SigmaFinite (J.map (fun x=>C (encodePlane (x.1.exitRay V))))] :
    ∃ K : Kernel (ℝ×PlaneCode) (PlaneCode×Fld U),∃ _ : IsMarkovKernel K,
    ∃ L : Kernel (ℝ×PlaneCode) (PlaneCode×PlaneField),∃ _ : IsMarkovKernel L,
      Given P (fun x=>C (encodePlane x.1)) planeFieldCode K ∧
      Given J (fun x=>C (encodePlane (x.1.exitRay V))) planeFieldCode L ∧
      ∀ᵐ y∂P.map (fun x=>C (encodePlane x.1)),
        Equivalent ((K y).map (properRetainedCode A)) ((L y).map (absoluteRetainedCode V A)) := by
  let P' := P.map (planeFieldCode (U:=U))
  let J' := J.map (planeFieldCode (U:=⊤))
  let r := properRetainedCode (U:=U) A
  let s := absoluteRetainedCode V A
  let h := C∘(Prod.fst : PlaneCode×Fld A→PlaneCode)
  have hr : Measurable r := measurable_properRetainedCode A
  have hs : Measurable s := measurable_absoluteRetainedCode V A
  have hh : Measurable h := hC.comp measurable_fst
  let E (x : ExitPair U) : PlaneRay×Fld A := (x.1,restrictDist A x.2)
  let D (x : PlaneRay×PlaneField) : PlaneRay×Fld A := (x.1.exitRay V,restrictDist A x.2)
  have hE : Measurable E := measurable_fst.prodMk ((measurable_restrictDist A).comp measurable_snd)
  have hD : AEMeasurable D J := (aemeasurable_exitRay measurable_fst hJ V).prodMk
    ((measurable_restrictDist A).comp measurable_snd).aemeasurable
  have hJread : s∘planeFieldCode=ᵐ[J]planeFieldCode∘D := by
    filter_upwards [hJ] with x hx
    simp [s,absoluteRetainedCode,planeFieldCode,D,decodePlane_encode hx]
  have hPr : P'.map r=(P.map E).map planeFieldCode := by
    rw [Measure.map_map hr measurable_planeFieldCode,Measure.map_map measurable_planeFieldCode hE]
    rfl
  have hJs : J'.map s=(J.map D).map planeFieldCode := by
    rw [Measure.map_map hs measurable_planeFieldCode,
      AEMeasurable.map_map_of_aemeasurable measurable_planeFieldCode.aemeasurable hD,
      Measure.map_congr hJread]
  have hEq' : Equivalent (P'.map r) (J'.map s) := by
    rw [hPr,hJs]
    exact ⟨hEq.1.map measurable_planeFieldCode,hEq.2.map measurable_planeFieldCode⟩
  have hPobs : P'.map (h∘r)=P.map (fun x=>C (encodePlane x.1)) :=
    Measure.map_map (hh.comp hr) measurable_planeFieldCode
  have hJobs : J'.map (h∘s)=J.map (fun x=>C (encodePlane (x.1.exitRay V))) := by
    rw [Measure.map_map (hh.comp hs) measurable_planeFieldCode]
    apply Measure.map_congr
    filter_upwards [hJread] with x hx
    exact congrArg h hx
  letI : SigmaFinite (J'.map (h∘s)) := hJobs.symm ▸ inferInstance
  letI : StandardBorelSpace (PlaneCode×Fld U) := StandardBorelSpace.prod
  letI : StandardBorelSpace (PlaneCode×PlaneField) := StandardBorelSpace.prod
  obtain ⟨K,hK,hKP⟩ := exists_sigmaFinite_given (P:=P') (hh.comp hr) measurable_id
  obtain ⟨L,hL,hLJ⟩ := exists_sigmaFinite_given (P:=J') (hh.comp hs) measurable_id
  letI := hK
  letI := hL
  have hG₁ := given_sigmaFinite_pull measurable_planeFieldCode (hh.comp hr) measurable_id K hKP
  have hG₂ := given_sigmaFinite_pull measurable_planeFieldCode (hh.comp hs) measurable_id L hLJ
  have hG₂' : Given J (fun x=>C (encodePlane (x.1.exitRay V))) planeFieldCode L := by
    apply RMk.given_congr hG₂
    · filter_upwards [hJread] with x hx
      exact congrArg h hx
    · exact ae_of_all _ fun _=>rfl
  refine ⟨K,hK,L,hL,hG₁,hG₂',?_⟩
  rw [←hPobs]
  letI : StandardBorelSpace (PlaneCode×Fld A) := StandardBorelSpace.prod
  exact retained_fiber_equiv hr hs hh hKP hLJ hEq'

end IGBlueprint.Lib.N25_6
