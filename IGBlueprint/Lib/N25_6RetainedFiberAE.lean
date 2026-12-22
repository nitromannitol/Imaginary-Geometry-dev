import IGBlueprint.Lib.N25_6RetainedFiber
import IGBlueprint.Lib.N25_6GivenFiberSupport
import IGBlueprint.Lib.N22_1GivenRecodeSigma

set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory ProbabilityTheory
namespace IGBlueprint.Lib.N25_6
open IGBlueprint IGBlueprint.Lib N22_1

/-- Almost-sure identities on a full sample descend into one common
conditional fiber event, including identities between two choices of
measurable versions. -/
theorem given_ae_fiber {X H : Type} [MeasurableSpace X] [MeasurableSpace H]
    {P : Measure X} {A : X→H} (hA : Measurable A) [SigmaFinite (P.map A)]
    {K : Kernel H X} [IsMarkovKernel K] (hK : Given P A id K)
    {R : X→Prop} (hR : ∀ᵐ x∂P,R x) :
    ∀ᵐ z∂P.map A,∀ᵐ x∂K z,R x := by
  have hPair : P.map (fun x=>(A x,x))=(P.map A) ⊗ₘ K := given_sigmaFinite_pair hA measurable_id hK
  have hLaw : (P.map (fun x=>(A x,x))).map Prod.snd=P := by
    rw [Measure.map_map measurable_snd (show Measurable (fun x : X=>(A x,x)) from hA.prodMk measurable_id),
      show Prod.snd∘(fun x : X=>(A x,x))=id from rfl,Measure.map_id]
  have hAE : ∀ᵐ z∂P.map (fun x=>(A x,x)),R z.2 :=
    ae_of_ae_map measurable_snd.aemeasurable (hLaw.symm ▸ hR)
  rw [hPair] at hAE
  exact Measure.ae_ae_of_ae_compProd hAE

/-- The retained conditional laws are equivalent when the retained
reads themselves have only almost-sure measurable versions. The
conclusion refers to the exact original reads. -/
theorem retained_fiber_equiv_ae {X Y H R : Type} [MeasurableSpace X] [MeasurableSpace Y]
    [MeasurableSpace H] [MeasurableSpace R]
    [MeasurableSpace.CountableOrCountablyGenerated H R]
    {P : Measure X} {Q : Measure Y} {r : X→R} {s : Y→R}
    (hr : AEMeasurable r P) (hs : AEMeasurable s Q) {h : R→H} (hh : Measurable h)
    {K : Kernel H X} {L : Kernel H Y} [IsMarkovKernel K] [IsMarkovKernel L]
    [SigmaFinite (P.map (h∘r))] [SigmaFinite (Q.map (h∘s))]
    (hP : Given P (h∘r) id K) (hQ : Given Q (h∘s) id L)
    (hEq : Equivalent (P.map r) (Q.map s)) :
    ∀ᵐ z∂P.map (h∘r),Equivalent ((K z).map r) ((L z).map s) := by
  let r' := hr.mk r
  let s' := hs.mk s
  have hR : P.map (h∘r')=P.map (h∘r) := Measure.map_congr (hr.ae_eq_mk.mono fun x hx=>congrArg h hx.symm)
  have hS : Q.map (h∘s')=Q.map (h∘s) := Measure.map_congr (hs.ae_eq_mk.mono fun x hx=>congrArg h hx.symm)
  letI : SigmaFinite (P.map (h∘r')) := hR.symm ▸ inferInstance
  letI : SigmaFinite (Q.map (h∘s')) := hS.symm ▸ inferInstance
  have hP' := RMk.given_congr hP (hr.ae_eq_mk.mono fun _ hx=>congrArg h hx) (ae_of_all _ fun _=>rfl)
  have hQ' := RMk.given_congr hQ (hs.ae_eq_mk.mono fun _ hx=>congrArg h hx) (ae_of_all _ fun _=>rfl)
  have hEq' : Equivalent (P.map r') (Q.map s') := by
    rw [Measure.map_congr hr.ae_eq_mk.symm,Measure.map_congr hs.ae_eq_mk.symm]
    exact hEq
  have hFib := retained_fiber_equiv hr.measurable_mk hs.measurable_mk hh hP' hQ' hEq'
  have hpr := given_ae_fiber (hh.comp hr.measurable_mk) hP' hr.ae_eq_mk
  have hqs := given_ae_fiber (hh.comp hs.measurable_mk) hQ' hs.ae_eq_mk
  have hObsEq : Equivalent (P.map (h∘r')) (Q.map (h∘s')) := by
    rw [←Measure.map_map hh hr.measurable_mk,←Measure.map_map hh hs.measurable_mk]
    exact ⟨hEq'.1.map hh,hEq'.2.map hh⟩
  rw [←hR]
  filter_upwards [hFib,hpr,hObsEq.1.ae_le hqs] with z hz hp hq
  rw [Measure.map_congr hp,Measure.map_congr hq]
  exact hz

end IGBlueprint.Lib.N25_6
