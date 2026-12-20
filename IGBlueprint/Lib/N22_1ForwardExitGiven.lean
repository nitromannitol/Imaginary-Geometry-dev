import IGBlueprint.Lib.N22_1MarkedRecord
import IGBlueprint.Lib.N22_1PathwiseSeamFiber
import IGBlueprint.Lib.N22_1FiberMean
import IGBlueprint.Lib.N22_1AeMapContinuousSigma
import IGBlueprint.Lib.N22_1ExitRead
import IGBlueprint.Lib.N21_2GivenChar

set_option autoImplicit false
set_option maxHeartbeats 1000000
noncomputable section
open Set Filter Topology MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal
open LQGMetric InteractingSLE.GFF
namespace IGBlueprint.Lib.N22_1
open IGBlueprint IGBlueprint.Lib N20_0 N21_2

/-- A pathwise proper Gaussian seam certificate supplies the frozen
conditional assertion on the actual tilted and resampled exit law.
The source may be a coded continuous-ray sample. -/
theorem forward_exit_given_of_seam {Ω : Type} [MeasurableSpace Ω] [StandardBorelSpace Ω] [Nonempty Ω]
    {P : Measure Ω} [SigmaFinite P] {U A : Window} {p : Seed} {m : ℂ→ℝ}
    {R : Ω→PlaneRay} (hR : Measurable R) (hCont : ∀ᵐ x∂P,R x∈planeCont)
    {F : Ω→Fld A} (hF : Measurable F) {H : Ω→MarkedHistory}
    (hH : Measurable H) [SigmaFinite (P.map H)] {K : Kernel MarkedHistory (Fld A)}
    [IsMarkovKernel K] (hK : Given P H F K)
    (L : Kernel (Fld A) (Fld U)) [IsMarkovKernel L]
    {d : Fld A→ℝ≥0∞} (hd : Measurable d)
    {τ : PlaneRay→ℝ}
    (hObs : H=ᵐ[P] fun x=>(τ (R x),(R x).absolute (τ (R x))))
    (hSeam : ∀ᵐ x∂P,∃ Q : Measure (Fld U),IsProbabilityMeasure Q ∧ Given Q (restrictDist A) id L ∧
      (∃ M : Fld U,(R x).grounded p m (τ (R x)) M ∧ ∀ φ : Test U,
        0≤greenCov (points U\(R x).trace (τ (R x))) φ φ ∧
        Q.map (fun g=>g φ)=gaussianReal (M φ) (greenCov (points U\(R x).trace (τ (R x))) φ φ).toNNReal) ∧
      ∃ c : ℝ≥0∞,c≠0 ∧ c≠∞ ∧ (K (H x)).withDensity d=c • Q.map (restrictDist A)) :
    let T := P.withDensity (d∘F)
    ∀ _ : IsProbabilityMeasure T,
    let Jraw := T ⊗ₘ L.comap F hF
    let I := fun x : Ω×Fld U=>(R x.1,x.2)
    let J := Jraw.map I
    AEMeasurable τ (J.map Prod.fst) →
    ∃ M : ExitPair U→Fld U,
      (∀ᵐ x∂J,x.1.grounded p m (τ x.1) (M x)) ∧
      GreenGiven J (readSigma J (fun x=>(τ x.1,x.1.absolute (τ x.1)))) Prod.snd M
        (fun x=>points U\x.1.trace (τ x.1)) := by
  intro T hT Jraw I J hτ
  letI := hT
  haveI : IsProbabilityMeasure Jraw := inferInstance
  have hI : Measurable I := (hR.comp measurable_fst).prodMk measurable_snd
  haveI : IsProbabilityMeasure J := (Measure.isProbabilityMeasure_map_iff hI.aemeasurable).2 inferInstance
  let S (x : Ω) (Q : Measure (Fld U)) := ∃ M : Fld U,(R x).grounded p m (τ (R x)) M ∧
    ∀ φ : Test U,0≤greenCov (points U\(R x).trace (τ (R x))) φ φ ∧
      Q.map (fun g=>g φ)=gaussianReal (M φ) (greenCov (points U\(R x).trace (τ (R x))) φ φ).toNNReal
  obtain ⟨N,hN,hNG,hS,_⟩ := candidate_fiber_of_pathwise_seam hH hF hK
    (measurable_restrictDist A) L hd S hSeam
  letI := hN
  have hTac : T≪P := withDensity_absolutelyContinuous _ _
  have hJfst : Jraw.map Prod.fst=T := Measure.fst_compProd _ _
  have hLift {q : Ω→Prop} (hq : ∀ᵐ x∂P,q x) : ∀ᵐ x∂Jraw,q x.1 :=
    ae_of_ae_map measurable_fst.aemeasurable (hJfst.symm ▸ hTac.ae_le hq)
  have hcI : ∀ᵐ x∂Jraw,(I x).1∈planeCont := hLift hCont
  have hJc : ∀ᵐ x∂J,x.1∈planeCont :=
    (ae_map_iff hI.aemeasurable (measurableSet_planeCont.preimage measurable_fst)).2 hcI
  let H' := fun x : ExitPair U=>(τ x.1,x.1.absolute (τ x.1))
  have hH' : AEMeasurable H' J := by
    have ht := hτ.comp_aemeasurable measurable_fst.aemeasurable
    exact ht.prodMk (aemeasurable_absolute measurable_fst hJc ht)
  have he : H∘Prod.fst=ᵐ[Jraw] H'∘I := hLift hObs
  have hGiven' : Given J H' Prod.snd N := given_pushforward hI.aemeasurable hH' measurable_snd.aemeasurable
    (RMk.given_congr hNG he (EventuallyEq.rfl))
  have hPathwise : ∀ᵐ x∂J,∃ M : Fld U,x.1.grounded p m (τ x.1) M ∧ ∀ φ : Test U,
      0≤greenCov (points U\x.1.trace (τ x.1)) φ φ ∧
      (N (H' x)).map (fun g=>g φ)=gaussianReal (M φ) (greenCov (points U\x.1.trace (τ x.1)) φ φ).toNNReal := by
    apply ae_map_continuous_pair_sigmaFinite hI.aemeasurable hcI
    filter_upwards [hLift hS,he] with x hx hr
    obtain ⟨M,hM,hEval⟩ := hx
    refine ⟨M,hM,fun φ=>?_⟩
    change _ ∧ (N ((H'∘I) x)).map _=_
    rw [←hr]
    exact hEval φ
  refine ⟨fun x=>kernelMean U N (H' x),?_,?_⟩
  · exact fiber_mean_property_ae N (fun x=>points U\x.1.trace (τ x.1))
      (fun x M=>x.1.grounded p m (τ x.1) M)
      (hPathwise.mono fun x hx=>by obtain ⟨M,hM,hChar⟩ := hx;exact ⟨M,hM,fun φ=>(hChar φ).2⟩)
  · exact greenGiven_of_pathwise_gaussian N hGiven' (fun x=>points U\x.1.trace (τ x.1))
      (hPathwise.mono fun x hx=>by obtain ⟨M,_,hChar⟩ := hx;exact ⟨M,hChar⟩)

end IGBlueprint.Lib.N22_1
