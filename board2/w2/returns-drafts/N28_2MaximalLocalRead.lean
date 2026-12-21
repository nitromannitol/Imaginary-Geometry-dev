import IGBlueprint.Lib.N28_2MaximalStopLaw
import IGBlueprint.Lib.N22_1GivenPullAE
import IGBlueprint.Lib.N22_1ExteriorGivenCollar
import IGBlueprint.Lib.N22_1SigmaKernelUnique

set_option autoImplicit false
noncomputable section

open Set Filter Topology MeasureTheory ProbabilityTheory

namespace IGBlueprint.Lib.N28_2
open IGBlueprint IGBlueprint.Lib N22_1 N21_2 N20_0 N25_2 LQGMetric InteractingSLE.GFF

/-- The genuine full maximal helper's compact-exit code has the
common conditional kernel given a buffered local field observation.
The universal kernel is fixed before choosing the ambient domain. -/
theorem maximal_local_exit_read {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {h : Ω→PlaneField} (hh : IsNormalizedWPGFF h P) {p : Seed} (hp : p.good)
    {V O : Window} (hVO : exitWindow V O)
    (hUnique : ∀ S S' : Measure (PlaneRay×PlaneField),AbsoluteExitLaw p V S → AbsoluteExitLaw p V S' →
      S.map Prod.snd=(P.prod volume).map (model 1 h) → S'.map Prod.snd=(P.prod volume).map (model 1 h) → S=S') :
    ∃ K : Kernel (Fld O) PlaneCode,∃ _ : IsMarkovKernel K,
      ∀ (U : Window) (m : ℂ→ℝ),properData U m → O≤U → exitWindow V U →
        Given (maximal p U m) (fun x=>restrictDist O x.2) (fun x=>encodePlane (Ray.stop U V x.1)) K ∧
        Given (maximal p U m) Prod.snd (fun x=>encodePlane (Ray.stop U V x.1))
          (K.comap (restrictDist O) (measurable_restrictDist _)) := by
  obtain ⟨A,hAO,hVcap,K,hK,hGiven⟩ := universal_compact_exit_kernel hh hp hVO hUnique
  letI := hK
  let K' := K.comap (restrictDist A : Fld O→Fld A) (measurable_restrictDist _)
  letI : IsMarkovKernel K' := inferInstance
  have hAO' : A≤O := subset_closure.trans hAO.2
  refine ⟨K',inferInstance,?_⟩
  intro U m hU hOU hVU
  have hn := n22_1 p U m hp hU
  obtain ⟨J,hJ,_⟩ := (hn.1 V hVU).1
  have hExit : ExitPrescription p m V (exitJoint p m V U) := Classical.epsilon_spec ⟨J,hJ⟩
  have hFull := (hGiven U m hU hOU hVU (exitJoint p m V U) hExit).2
  let μ := maximal p U m
  have hLaw := maximal_stop_joint hp hU hVU
  let F (x : MaxPair U) := (Ray.stop U V x.1,x.2)
  let F' := hLaw.1.mk F
  have hFm : Measurable F' := hLaw.1.measurable_mk
  have hMap : μ.map F'=exitJoint p m V U := by rw [←Measure.map_congr hLaw.1.ae_eq_mk]; exact hLaw.2
  have h := given_pull_ae hFm _ (hMap.symm ▸ hFull)
  have hFst : Prod.snd∘F'=ᵐ[μ] Prod.snd := hLaw.1.ae_eq_mk.mono fun x hx=>congrArg Prod.snd hx.symm
  have hRead : (fun x : ExitPair U=>encodePlane x.1)∘F'=ᵐ[μ] fun x=>encodePlane (Ray.stop U V x.1) :=
    hLaw.1.ae_eq_mk.mono fun x hx=>congrArg (fun y : ExitPair U=>encodePlane y.1) hx.symm
  have hFullMax := RMk.given_congr h hFst hRead
  have hFactor : (K.comap (restrictDist A : Fld U→Fld A) (measurable_restrictDist _)) =
      K'.comap (restrictDist O) (measurable_restrictDist _) := by
    ext g S hS
    rw [Kernel.comap_apply,Kernel.comap_apply,Kernel.comap_apply,restrictDist_restrictDist hAO' hOU]
  rw [hFactor] at hFullMax
  exact ⟨given_factor_observation measurable_snd (restrictDist O) (measurable_restrictDist O)
    K'.measurable (fun _=>inferInstance) hFullMax,hFullMax⟩

end IGBlueprint.Lib.N28_2
