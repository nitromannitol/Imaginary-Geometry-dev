import IGBlueprint.Lib.N22_1AeMap
import IGBlueprint.Lib.N22_1Factor
import IGBlueprint.Lib.N21_2GivenChar

set_option autoImplicit false
noncomputable section
open Set Filter Topology MeasureTheory ProbabilityTheory
open scoped ENNReal Real Classical
namespace IGBlueprint.Lib.N22_1
open IGBlueprint IGBlueprint.Lib N21_2 N21_1Pair N21_3 LQGMetric

theorem condExp_readSigma_given_ae {Ω H Y : Type} [MeasurableSpace Ω] [MeasurableSpace H]
    [MeasurableSpace Y] [Nonempty Y] {P : Measure Ω} [IsFiniteMeasure P]
    {F : Ω→H} {G : Ω→Y} {K : Kernel H Y} [IsMarkovKernel K]
    (hK : Given P F G K) {f : Y→ℂ} (hf : Measurable f) (hb : ∀ y,‖f y‖≤1) :
    condExp (readSigma P F) P (f ∘ G)=ᵐ[P] fun x=>∫ y,f y∂K (F x) := by
  rw [disk_readSigma_congr hK.1.ae_eq_mk]
  exact (condExp_readSigma_given hK.1.measurable_mk
    (RMk.given_congr hK hK.1.ae_eq_mk (EventuallyEq.rfl)) hf hb).trans
    (hK.1.ae_eq_mk.symm.mono fun x hx=>congrArg (fun z=>∫ y,f y∂K z) hx)

/-- Transport the full conditional field laws through a map retaining the
record and field. The transported mean is a single Borel function of the
image record. -/
theorem greenGiven_push_exit {U : Window} {P : Measure (ExitPair U)} [IsProbabilityMeasure P]
    {I : ExitPair U→ExitPair U} (hI : AEMeasurable I P)
    (hc : ∀ᵐ x∂P,x.1∈N20_0.planeCont) (hcI : ∀ᵐ x∂P,(I x).1∈N20_0.planeCont)
    {H : Type} [MeasurableSpace H] {R S : ExitPair U→H}
    (hR : AEMeasurable R P) (hS : AEMeasurable S (P.map I)) (hRS : R=ᵐ[P] S ∘ I)
    (hfield : ∀ᵐ x∂P,(I x).2=x.2)
    {M : ExitPair U→Fld U} {A B : ExitPair U→Set ℂ} (hAB : A=ᵐ[P] B ∘ I)
    (hG : GreenGiven P (readSigma P R) Prod.snd M A) :
    ∃ N : ExitPair U→Fld U, (M=ᵐ[P] N ∘ I) ∧
      GreenGiven (P.map I) (readSigma (P.map I) S) Prod.snd N B := by
  obtain ⟨b,hb,hM⟩ := factor_known hR hG.1 hG.2.1
  let N := b ∘ S
  have hMN : M=ᵐ[P] N ∘ I := by
    filter_upwards [hM,hRS] with x hx hy
    change M x=b (S (I x))
    rw [show M x=b (R x) from hx,show R x=S (I x) from hy]
  let Q := P.map I
  haveI : IsProbabilityMeasure Q := (Measure.isProbabilityMeasure_map_iff hI).2 inferInstance
  let K := condDistrib Prod.snd R P
  have hK : Given P R Prod.snd K := given_condDistrib hR measurable_snd.aemeasurable
  have hFi : (Prod.snd : ExitPair U→Fld U)=ᵐ[P] Prod.snd ∘ I := hfield.mono fun _ h=>h.symm
  have hK' : Given Q S Prod.snd K := given_pushforward hI hS measurable_snd.aemeasurable
    (RMk.given_congr hK hRS hFi)
  have hN : AEMeasurable N Q := hb.comp_aemeasurable hS
  refine ⟨N,hMN, hN,?_ ,?_⟩
  · intro C hC
    have hNm := hN.measurable_mk
    have hRead : Measurable[readSigma Q S] (hN.mk N) := by
      intro D hD
      exact MeasurableSpace.measurableSet_generateFrom ⟨hNm hD,S ⁻¹' (b ⁻¹' D),
        ⟨_,hb hD,rfl⟩,by filter_upwards [hN.ae_eq_mk] with x hx;simpa [N,←hx]⟩
    exact ⟨(hN.mk N) ⁻¹' C,hRead hC,by filter_upwards [hN.ae_eq_mk] with x hx;simp [hx]⟩
  · intro φ
    let f (y : Fld U) := cis (y φ)
    have hf : Measurable f := N21_2.continuous_cis.measurable.comp (measurable_distOn_apply φ)
    have hBnd (y : Fld U) : ‖f y‖≤1 := (norm_cis _).le
    have hp := (condExp_readSigma_given_ae hK hf hBnd).symm.trans (hG.2.2 φ)
    have ht : ∀ᵐ x∂P,(∫ y,f y∂K (S (I x)))=charGaussian (N (I x) φ) (greenCov (B (I x)) φ φ) := by
      filter_upwards [hp,hMN,hRS,hAB] with x hx hy hz hw
      change (∫ y,f y∂K (R x))=charGaussian (M x φ) (greenCov (A x) φ φ) at hx
      rwa [show R x=S (I x) from hz,show M x=N (I x) from hy,show A x=B (I x) from hw] at hx
    have ht' := ae_map_exitPair_pred hI hc hcI (A:=fun x=>(∫ y,f y∂K (S x))=charGaussian (N x φ) (greenCov (B x) φ φ)) ht
    exact (condExp_readSigma_given_ae hK' hf hBnd).trans ht'

end IGBlueprint.Lib.N22_1
