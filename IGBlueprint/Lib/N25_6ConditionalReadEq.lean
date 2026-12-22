import IGBlueprint.Lib.N25_6RetainedFiberAE
import IGBlueprint.Lib.N22_1SigmaKernelUnique
import IGBlueprint.Lib.N22_1GivenAeTransfer

set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory ProbabilityTheory
namespace IGBlueprint.Lib.N25_6
open IGBlueprint IGBlueprint.Lib N22_1

/-- If a full conditional kernel and a conditional observation kernel
are both given for the same history, the observation kernel equals
the image of the full kernel under its actual AE measurable read. -/
theorem conditional_read_eq {X H Y : Type} [MeasurableSpace X] [MeasurableSpace H]
    [MeasurableSpace Y] [StandardBorelSpace Y] [Nonempty Y]
    {P : Measure X} {A : X→H} [SigmaFinite (P.map A)]
    {K : Kernel H X} {L : Kernel H Y} [IsMarkovKernel K] [IsMarkovKernel L]
    (hK : Given P A id K) {G : X→Y} (hL : Given P A G L) :
    ∀ᵐ z∂P.map A,AEMeasurable G (K z) ∧ (K z).map G=L z := by
  let A' := hK.1.mk A
  let G' := hL.2.1.mk G
  have hA' : P.map A'=P.map A := Measure.map_congr hK.1.ae_eq_mk.symm
  letI : SigmaFinite (P.map A') := hA'.symm ▸ inferInstance
  have hK' : Given P A' id K := RMk.given_congr hK hK.1.ae_eq_mk (ae_of_all _ fun _=>rfl)
  have hL' : Given P A' G' L := RMk.given_congr hL hK.1.ae_eq_mk hL.2.1.ae_eq_mk
  let M := K.map G'
  letI : IsMarkovKernel M := Kernel.IsMarkovKernel.map _ hL.2.1.measurable_mk
  have hM : Given P A' G' M := by
    apply N20_0.given_kernel_congr (N29_2.given_comp_output hK' hL.2.1.measurable_mk)
    exact ae_of_all _ fun z=>(Kernel.map_apply K hL.2.1.measurable_mk z).symm
  have hEq := given_sigmaFinite_kernel_unique hK.1.measurable_mk hL.2.1.measurable_mk M L hM hL'
  have hRead := given_ae_fiber hK.1.measurable_mk hK' hL.2.1.ae_eq_mk
  rw [←hA']
  filter_upwards [hEq,hRead] with z hz hx
  exact ⟨hL.2.1.measurable_mk.aemeasurable.congr
      (Filter.EventuallyEq.symm (show G =ᵐ[K z] hL.2.1.mk G from hx)),
    (Measure.map_congr (show G =ᵐ[K z] hL.2.1.mk G from hx)).trans ((Kernel.map_apply K hL.2.1.measurable_mk z).symm.trans hz)⟩

/-- The same image identity holds for a target admitting a standard
Borel code with an almost-sure inverse under the original read. -/
theorem conditional_read_eq_coded {X H Y Z : Type}
    [MeasurableSpace X] [MeasurableSpace H] [MeasurableSpace Y] [MeasurableSpace Z]
    [StandardBorelSpace Z] [Nonempty Z]
    {P : Measure X} {A : X→H} [SigmaFinite (P.map A)]
    {K : Kernel H X} {L : Kernel H Y} [IsMarkovKernel K] [IsMarkovKernel L]
    (hK : Given P A id K) {G : X→Y} (hL : Given P A G L)
    {E : Y→Z} {D : Z→Y} (hE : Measurable E) (hD : Measurable D)
    (hInv : ∀ᵐ x∂P,D (E (G x))=G x)
    (hInvL : ∀ᵐ z∂P.map A,∀ᵐ y∂L z,D (E y)=y) :
    ∀ᵐ z∂P.map A,AEMeasurable G (K z) ∧ (K z).map G=L z := by
  let L' := L.map E
  letI : IsMarkovKernel L' := Kernel.IsMarkovKernel.map _ hE
  have hL' : Given P A (E∘G) L' := by
    apply N20_0.given_kernel_congr (N29_2.given_comp_output hL hE)
    exact ae_of_all _ fun z=>(Kernel.map_apply L hE z).symm
  have hEq := conditional_read_eq hK hL'
  let A' := hK.1.mk A
  have hA' : P.map A'=P.map A := Measure.map_congr hK.1.ae_eq_mk.symm
  letI : SigmaFinite (P.map A') := hA'.symm ▸ inferInstance
  have hInvK := given_ae_fiber hK.1.measurable_mk
    (RMk.given_congr hK hK.1.ae_eq_mk (ae_of_all _ fun _=>rfl)) hInv
  rw [←hA'] at hEq hInvL ⊢
  filter_upwards [hEq,hInvK,hInvL] with z hz hx hy
  have hm : AEMeasurable G (K z) := (hD.comp_aemeasurable hz.1).congr hx
  have he : (K z).map G=((K z).map (E∘G)).map D := by
    rw [Measure.map_congr (Filter.EventuallyEq.symm (show (fun x=>D (E (G x))) =ᵐ[K z] G from hx)),AEMeasurable.map_map_of_aemeasurable hD.aemeasurable hz.1]
    rfl
  refine ⟨hm,?_⟩
  rw [he,hz.2,Kernel.map_apply L hE,Measure.map_map hD hE,Measure.map_congr (show D∘E =ᵐ[L z] id from hy),Measure.map_id]

/-- A measurable conull output set on which a code is invertible
supplies both inverse assertions needed for conditional comparison. -/
theorem conditional_read_eq_on_code {X H Y Z : Type}
    [MeasurableSpace X] [MeasurableSpace H] [MeasurableSpace Y] [MeasurableSpace Z]
    [StandardBorelSpace Z] [Nonempty Z]
    {P : Measure X} {A : X→H} [SigmaFinite (P.map A)]
    {K : Kernel H X} {L : Kernel H Y} [IsMarkovKernel K] [IsMarkovKernel L]
    (hK : Given P A id K) {G : X→Y} (hL : Given P A G L)
    {E : Y→Z} {D : Z→Y} (hE : Measurable E) (hD : Measurable D)
    {B : Set Y} (hB : MeasurableSet B) (hInv : ∀ y∈B,D (E y)=y)
    (hSupport : ∀ᵐ x∂P,G x∈B) :
    ∀ᵐ z∂P.map A,AEMeasurable G (K z) ∧ (K z).map G=L z := by
  let A' := hK.1.mk A
  let G' := hL.2.1.mk G
  have hA' : P.map A'=P.map A := Measure.map_congr hK.1.ae_eq_mk.symm
  letI : SigmaFinite (P.map A') := hA'.symm ▸ inferInstance
  have hL' : Given P A' G' L := RMk.given_congr hL hK.1.ae_eq_mk hL.2.1.ae_eq_mk
  have hs : ∀ᵐ y∂P.map G',y∈B := by
    apply (ae_map_iff hL.2.1.measurable_mk.aemeasurable hB).2
    filter_upwards [hSupport,hL.2.1.ae_eq_mk] with x hx he
    rwa [←he]
  have hFiber := given_ae_of_field_marginal hK.1.measurable_mk hL.2.1.measurable_mk hL' hB hs
  rw [hA'] at hFiber
  exact conditional_read_eq_coded hK hL hE hD (hSupport.mono fun _ hx=>hInv _ hx)
    (hFiber.mono fun _ hx=>hx.mono fun y hy=>hInv y hy)

/-- The exact almost-sure history remains fixed in every conditional
fiber, using one measurable version only to establish disintegration. -/
theorem given_record_support_ae {X H : Type} [MeasurableSpace X] [MeasurableSpace H]
    [MeasurableEq H] {P : Measure X} {A : X→H} [SigmaFinite (P.map A)]
    {K : Kernel H X} [IsMarkovKernel K] (hK : Given P A id K) :
    ∀ᵐ z∂P.map A,∀ᵐ x∂K z,A x=z := by
  let A' := hK.1.mk A
  have hA' : P.map A'=P.map A := Measure.map_congr hK.1.ae_eq_mk.symm
  letI : SigmaFinite (P.map A') := hA'.symm ▸ inferInstance
  have hK' : Given P A' id K := RMk.given_congr hK hK.1.ae_eq_mk (ae_of_all _ fun _=>rfl)
  have hFix := given_record_support hK.1.measurable_mk hK'
  have hEq := given_ae_fiber hK.1.measurable_mk hK' hK.1.ae_eq_mk
  rw [←hA']
  filter_upwards [hFix,hEq] with z hz he
  filter_upwards [hz,he] with x hx heq
  exact heq.trans hx

/-- Preserve arbitrary full-sample conull support after conditioning
on an almost-sure measurable record. -/
theorem given_ae_fiber_ae {X H : Type} [MeasurableSpace X] [MeasurableSpace H]
    {P : Measure X} {A : X→H} [SigmaFinite (P.map A)]
    {K : Kernel H X} [IsMarkovKernel K] (hK : Given P A id K)
    {R : X→Prop} (hR : ∀ᵐ x∂P,R x) : ∀ᵐ z∂P.map A,∀ᵐ x∂K z,R x := by
  let A' := hK.1.mk A
  have hA' : P.map A'=P.map A := Measure.map_congr hK.1.ae_eq_mk.symm
  letI : SigmaFinite (P.map A') := hA'.symm ▸ inferInstance
  have hK' : Given P A' id K := RMk.given_congr hK hK.1.ae_eq_mk (ae_of_all _ fun _=>rfl)
  rw [←hA']
  exact given_ae_fiber hK.1.measurable_mk hK' hR

end IGBlueprint.Lib.N25_6
