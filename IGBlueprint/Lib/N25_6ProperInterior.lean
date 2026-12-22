import IGBlueprint.Lib.N25_6FullRawRestart
import IGBlueprint.Lib.N25_6ProperRetained
import IGBlueprint.Lib.N22_1AbsoluteExitUnique
import IGBlueprint.Lib.N22_1AbsoluteExitExistence

set_option autoImplicit false
set_option maxHeartbeats 3000000
noncomputable section
open Set Filter Topology MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Real
namespace IGBlueprint.Lib.N25_6
open IGBlueprint IGBlueprint.Lib N21_2 N22_1 N25_2 LQGMetric InteractingSLE.GFF

/-- The proper compact-exit clause, using the full absolute raw law of
one entrance assembly and uniqueness of its clipped intensity. -/
theorem proper_interior {U V : Window} {m : ℂ→ℝ} (hU : properData U m)
    (hV : exitWindow V U) (p : Seed) (hp : p.good)
    {P : Measure (ExitPair U)} (hP : ExitPrescription p m V P)
    (hSurv : ∀ L,DiskKernels p.q p.b p.C L→∀ a,a.legal→DiskSurvival p.q p.b p.C a (L a))
    (hDisk : DiskInteriorTest p.q) {τ : PlaneRay→ℝ} (hτ : exitStop V P τ) :
    Conditional P (fun x=>(τ x.1,x.1.absolute (τ x.1))) id
      (fun y K=>∀ (o : Opening) (N : Nest),o.a=y.2.lifted p.ρ y.1→
        o.usable N→ o.unforced→MapsTo (localCoord (y.2.inv y.1)∘o.f)
          (closure (points N.outer.inside)) (points V)→
        o.tested N p.q (K.map (o.fromExit N p y.1))) := by
  obtain ⟨Ω,mΩ,W,hW,h,hh⟩ := GFFExist.exists_normalizedWPGFF
  letI := mΩ
  letI := hW
  letI : IsProbabilityMeasure P := hP.1.1
  obtain ⟨G⟩ := exists_exit_seam_setup hV.2.2.1 ⟨0,subset_closure hV.1⟩ hV.2.2.2 (le_rfl : U≤U)
  obtain ⟨S,hS,hMargS,hRet⟩ := proper_retained_equiv hh hU hV G hP
  obtain ⟨Q,hQ,F,hF,hRay,hCuts,hRed,hAnchor,hBanks,hData,L,hL,hRaw⟩ := exists_absolute_entrance_raw_data p hp
  letI := hQ
  let T := Q.prod (Measure.count : Measure ℤ)
  let I := absoluteSampler p F
  let J := ENNReal.ofReal p.r • T.map I
  obtain ⟨_,hMarg,hFin,hCan,hGiven⟩ := absolute_law_from_entrance_data p hp hh.1 Q F hF hRay hCuts hRed hAnchor hBanks hData
  letI : SigmaFinite J := hFin
  have hI := measurable_absoluteSampler p hF
  have hJmap : (ENNReal.ofReal p.r • T).map I=J := Measure.map_smul _ hI.aemeasurable
  have hContT : ∀ᵐ x∂(ENNReal.ofReal p.r • T),(I x).1∈N20_0.planeCont :=
    ae_of_all _ fun x=>liftRay_cont (decodePlane_cont (x.1.1 0).1) _
  have hCont : ∀ᵐ x∂J,x.1∈N20_0.planeCont := by
    rw [←hJmap]
    exact (ae_map_iff hI.aemeasurable (N20_0.measurableSet_planeCont.preimage measurable_fst)).2 hContT
  let clip (x : PlaneRay×PlaneField) := (x.1.exitRay V,x.2)
  have hClip : AEMeasurable clip J := (aemeasurable_exitRay measurable_fst hCont V).prodMk measurable_snd.aemeasurable
  have hClipEq : J.map clip=(ENNReal.ofReal p.r • T).map (clip∘I) := by
    rw [←hJmap,AEMeasurable.map_map_of_aemeasurable (hJmap.symm ▸ hClip) hI.aemeasurable]
  obtain ⟨hClipLaw,hClipMarg⟩ := absolute_exit_from_law p hp hV hh.1 Q F hF hMarg hCan hGiven
  have hSclip : S=J.map clip := absolute_exit_unique hh.1 hp hV hS (hClipEq.symm ▸ hClipLaw)
    hMargS (hClipEq.symm ▸ hClipMarg)
  let ret (x : PlaneRay×PlaneField) := (x.1,restrictDist G.A x.2)
  have hRetm : Measurable ret := measurable_fst.prodMk ((measurable_restrictDist G.A).comp measurable_snd)
  have hEq : Equivalent (P.map (fun x=>(x.1,restrictDist G.A x.2)))
      (J.map (fun x=>(x.1.exitRay V,restrictDist G.A x.2))) := by
    rw [hSclip,AEMeasurable.map_map_of_aemeasurable hRetm.aemeasurable hClip] at hRet
    exact ⟨hRet.2,hRet.1⟩
  have hGeo : ∀ᵐ x∂J,x.1∈N20_0.planeCont ∧ x.1.generated ∧ Tendsto (pt∘x.1.η) atTop (𝓝 pole) := by
    filter_upwards [hCont,hCan,absolute_sampler_ae_pole p hp hF hRay] with x hc hg he
    exact ⟨hc,fun t=>(hg t).1,he⟩
  have hPV : ∀ᵐ x∂P,x.1∈N20_0.planeCont ∧ x.1.admissibleTo (x.1.exitTime V) :=
    (exit_continuous hP).and (hP.2.1.mono fun _ hx=>hx.2.1)
  exact proper_interior_of_full_raw hV G.A_U (fun z hz=>G.KA (subset_closure hz)) p hp hPV hGeo hEq hL
    (hSurv L hL) (full_raw_restart_of_entrance p hp hF hRay hL hRaw hCan) hDisk hτ

end IGBlueprint.Lib.N25_6
