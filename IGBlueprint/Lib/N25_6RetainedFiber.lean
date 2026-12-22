import IGBlueprint.Lib.N25_6FiberEquiv
import IGBlueprint.Lib.GivenOutput
import IGBlueprint.Lib.N22_1GivenSigmaPush

set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory ProbabilityTheory
namespace IGBlueprint.Lib.N25_6
open IGBlueprint IGBlueprint.Lib N22_1

/-- Equivalent retained joint laws have equivalent conditional
retained fibers even when the ambient experiments have different
full fields. The common history reads only the retained observation. -/
theorem retained_fiber_equiv {X Y H R : Type} [MeasurableSpace X] [MeasurableSpace Y]
    [MeasurableSpace H] [MeasurableSpace R]
    [MeasurableSpace.CountableOrCountablyGenerated H R]
    {P : Measure X} {Q : Measure Y} {r : X→R} {s : Y→R}
    (hr : Measurable r) (hs : Measurable s) {h : R→H} (hh : Measurable h)
    {K : Kernel H X} {L : Kernel H Y} [IsMarkovKernel K] [IsMarkovKernel L]
    [SigmaFinite (P.map (h∘r))] [SigmaFinite (Q.map (h∘s))]
    (hP : Given P (h∘r) id K) (hQ : Given Q (h∘s) id L)
    (hEq : Equivalent (P.map r) (Q.map s)) :
    ∀ᵐ z∂P.map (h∘r),Equivalent ((K z).map r) ((L z).map s) := by
  let μ := P.map (fun x=>(h (r x),r x))
  let ν := Q.map (fun x=>(h (s x),s x))
  let Kr := K.map r
  let Ls := L.map s
  haveI : IsMarkovKernel Kr := Kernel.IsMarkovKernel.map _ hr
  haveI : IsMarkovKernel Ls := Kernel.IsMarkovKernel.map _ hs
  have hμ : μ.map Prod.fst=P.map (h∘r) :=
    Measure.map_map measurable_fst ((hh.comp hr).prodMk hr)
  have hν : ν.map Prod.fst=Q.map (h∘s) :=
    Measure.map_map measurable_fst ((hh.comp hs).prodMk hs)
  letI : SigmaFinite (μ.map Prod.fst) := hμ.symm ▸ inferInstance
  letI : SigmaFinite (ν.map Prod.fst) := hν.symm ▸ inferInstance
  have hP' : Given P (h∘r) r Kr := by
    have hPmap := N29_2.given_comp_output hP hr
    apply N20_0.given_kernel_congr hPmap
    exact ae_of_all _ fun z=>(Kernel.map_apply _ hr z).symm
  have hQ' : Given Q (h∘s) s Ls := by
    have hQmap := N29_2.given_comp_output hQ hs
    apply N20_0.given_kernel_congr hQmap
    exact ae_of_all _ fun z=>(Kernel.map_apply _ hs z).symm
  haveI : SigmaFinite (P.map (Prod.fst∘fun a=>((h∘r) a,r a))) := by
    change SigmaFinite (P.map (h∘r));infer_instance
  haveI : SigmaFinite (Q.map (Prod.fst∘fun a=>((h∘s) a,s a))) := by
    change SigmaFinite (Q.map (h∘s));infer_instance
  have hKP : Given μ Prod.fst Prod.snd Kr :=
    given_sigmaFinite_push ((hh.comp hr).prodMk hr) measurable_fst measurable_snd hP'
  have hLQ : Given ν Prod.fst Prod.snd Ls :=
    given_sigmaFinite_push ((hh.comp hs).prodMk hs) measurable_fst measurable_snd hQ'
  have hEq' : Equivalent μ ν := by
    have he : μ=(P.map r).map (fun z=>(h z,z)) :=
      (Measure.map_map (hh.prodMk measurable_id) hr).symm
    have he' : ν=(Q.map s).map (fun z=>(h z,z)) :=
      (Measure.map_map (hh.prodMk measurable_id) hs).symm
    rw [he,he']
    exact ⟨hEq.1.map (hh.prodMk measurable_id),hEq.2.map (hh.prodMk measurable_id)⟩
  have h := kernel_equiv_of_joint hKP hLQ hEq'
  rw [hμ] at h
  filter_upwards [h] with z hz
  simpa [Kr,Ls,Kernel.map_apply _ hr,Kernel.map_apply _ hs] using hz

end IGBlueprint.Lib.N25_6
