import IGBlueprint.Lib.N28_2LocalityGlue
import IGBlueprint.Lib.N28_2ProperLocalKernel
import IGBlueprint.Lib.N22_1ReverseExitCertificates
import IGBlueprint.Lib.N22_1FixedSeamKernels

set_option autoImplicit false
noncomputable section

open Set Filter Topology MeasureTheory ProbabilityTheory

namespace IGBlueprint.Lib.N28_2
open IGBlueprint IGBlueprint.Lib N22_1 N21_2 N20_0 N25_2 LQGMetric InteractingSLE.GFF

/-- The actual first exit itself is a marked record stopping time,
with no fixed deterministic truncation. -/
theorem exitTime_recordStop {P : Measure PlaneRay} {V : Window}
    (hP : ∀ᵐ e∂P,e∈planeCont ∧ e.stoppedAt V) : RecordStop P PlaneRay.absolute (fun e=>e.exitTime V) := by
  refine ⟨aemeasurable_exitTime measurable_id (hP.mono fun _ h=>h.1) V,?_⟩
  intro s
  refine ⟨(fun e : PlaneRay=>e.absolute s) ⁻¹' hitPast V,
    MeasurableSpace.measurableSet_comap.2 ⟨_,measurableSet_hitPast V,rfl⟩,?_⟩
  filter_upwards [hP] with e he
  exact (hitPast_absolute_iff he.1 he.2.1 he.2.2.1).symm

/-- The conditional path code of a genuine proper compact exit given
its entire field is the same retained-observation kernel. This is
obtained from the original stopped Gaussian law's exact exterior
glue, at the actual exit time. -/
theorem proper_full_kernel_locality {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {h : Ω→PlaneField} (hh : IsNormalizedWPGFF h P)
    {p : Seed} {U V O : Window} {m : ℂ→ℝ} (hU : properData U m) (hV : exitWindow V U)
    (G : ExitSeamSetup U O (closure (points V)))
    {J : Measure (ExitPair U)} (hJ : ExitPrescription p m V J)
    (T : Kernel (Fld G.A) PlaneCode) [IsMarkovKernel T]
    (hT : Given J (fun x=>restrictDist G.A x.2) (fun x=>encodePlane x.1) T) :
    Given J Prod.snd (fun x=>encodePlane x.1) (T.comap (restrictDist G.A) (measurable_restrictDist _)) := by
  letI := hJ.1.1
  obtain ⟨Lw,hLw,Lp,hLp,hLwG,hLpG⟩ := exists_fixed_seam_kernels hh.1 G hU.1.2 hU.2.2.2.2
  letI := hLw
  letI := hLp
  have hE : ∀ᵐ x∂J,x.1∈planeCont ∧ x.1.stoppedAt V := (exit_continuous hJ).and (hJ.2.1.mono fun _ h=>h.1)
  let E (x : ExitPair U) : PlaneCode×Fld U := (encodePlane x.1,x.2)
  let D (x : PlaneCode×Fld U) : ExitPair U := (decodePlane x.1,x.2)
  have hEmeas : Measurable E := (measurable_encodePlane.comp measurable_fst).prodMk measurable_snd
  have hDmeas : Measurable D := (measurable_decodePlane.comp measurable_fst).prodMk measurable_snd
  let B := J.map E
  have hBD : B.map D=J := by
    have he : D∘E=ᵐ[J] id := (exit_continuous hJ).mono fun x hx=>Prod.ext (decodePlane_encode hx) rfl
    rw [Measure.map_map hDmeas hEmeas,Measure.map_congr he,Measure.map_id]
  haveI : IsProbabilityMeasure B := (Measure.isProbabilityMeasure_map_iff hEmeas.aemeasurable).2 inferInstance
  have hBRay : B.map (Prod.fst∘D)=J.map Prod.fst := by rw [←Measure.map_map measurable_fst hDmeas,hBD]
  have hEm : ∀ᵐ e∂J.map Prod.fst,e∈planeCont ∧ e.stoppedAt V := by
    rw [←hBRay]
    exact ae_map_continuous_ray_sigmaFinite (measurable_fst.comp hDmeas).aemeasurable
      (ae_of_ae_map hDmeas.aemeasurable (hBD.symm ▸ exit_continuous hJ))
      (ae_of_ae_map hDmeas.aemeasurable (hBD.symm ▸ hE))
  let τ := fun e : PlaneRay=>e.exitTime V
  have hτ : exitStop V J τ := ⟨exitTime_recordStop hEm,ae_of_all _ fun _=>le_rfl⟩
  obtain ⟨R,hR,hREq,K,hK,hGiven,hCert⟩ := reverse_exit_certificates_with_proper hh G hV hU.1.2
    ⟨0,hU.2.2.1⟩ hU.2.2.2.2 Lw hLwG Lp hLpG hJ hτ
  letI := hK
  let r (x : MarkedHistory) := encodePlane x.2
  have hr : Measurable r := measurable_encodePlane.comp measurable_snd
  have hrR : (fun x : ExitPair U=>encodePlane x.1)=ᵐ[J] r∘R := by
    filter_upwards [hREq,hJ.2.1] with x hx hy
    change encodePlane x.1=encodePlane (R x).2
    rw [hx,hy.1.2.2]
  have hT' := RMk.given_congr hT EventuallyEq.rfl hrR
  have hGlue : ∀ᵐ x∂J,Given (K (R x)) (restrictDist G.A) id (G.properGlue Lp) :=
    hCert.mono fun _ hx=>hx.2.2.2.1
  have h := full_field_path_kernel hR measurable_snd (measurable_restrictDist G.A) hr hGiven (G.properGlue Lp) hGlue T hT'
  exact RMk.given_congr h EventuallyEq.rfl hrR.symm

end IGBlueprint.Lib.N28_2
