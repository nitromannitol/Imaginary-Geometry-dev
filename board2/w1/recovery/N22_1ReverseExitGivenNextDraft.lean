import IGBlueprint.Lib.N22_1PathwiseSeamFiber
import IGBlueprint.Lib.N22_1FiberMean
import IGBlueprint.Lib.N22_1AeMapContinuousSigma
import IGBlueprint.Lib.N22_1AbsoluteExitLaw

set_option autoImplicit false
set_option maxHeartbeats 1500000
noncomputable section
open Set Filter Topology MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal
open LQGMetric InteractingSLE.GFF
namespace IGBlueprint.Lib.N22_1
open IGBlueprint IGBlueprint.Lib N20_0 N21_2

/-- Normalize the reverse seam fibers of the actual sigma-finite
resampled absolute field law at a marked stop. -/
theorem reverse_exit_given_of_seam {Ω : Type} [MeasurableSpace Ω] [StandardBorelSpace Ω] [Nonempty Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {A : Window} {p : Seed}
    {R : Ω→PlaneRay} (hR : Measurable R) (hCont : ∀ᵐ x∂P,R x∈planeCont)
    {F : Ω→Fld A} (hF : Measurable F) {H : Ω→MarkedHistory}
    (hH : Measurable H) {K : Kernel MarkedHistory (Fld A)}
    [IsMarkovKernel K] (hK : Given P H F K)
    (L : Kernel (Fld A) PlaneField) [IsMarkovKernel L]
    {d : Fld A→ℝ≥0∞} (hd : Measurable d) {τ : PlaneRay→ℝ}
    (hObs : H=ᵐ[P] fun x=>(τ (R x),(R x).absolute (τ (R x))))
    (hSeam : ∀ᵐ x∂P,∃ W : Measure PlaneField,IsProbabilityMeasure W ∧ Given W (restrictDist A) id L ∧
      (∃ M : PlaneField,(R x).hasBanks p (τ (R x)) ∧ Represents M ((R x).outside (τ (R x))) ((R x).mean p (τ (R x))) ∧
        ∀ φ : PlaneTest,W.map (fun g=>g φ)=gaussianReal (M φ) (greenCov ((R x).outside (τ (R x))) φ φ).toNNReal) ∧
      ∃ c : ℝ≥0∞,c≠0 ∧ c≠∞ ∧ (K (H x)).withDensity d=c • W.map (restrictDist A)) :
    let T := P.withDensity (d∘F)
    ∀ _ : SigmaFinite T,
    let Jraw := T ⊗ₘ L.comap F hF
    let I := fun x : Ω×PlaneField=>(R x.1,x.2)
    let J := Jraw.map I
    ∀ _ : SigmaFinite J,
    AEMeasurable τ (J.map Prod.fst) →
    let H' := markedObservation τ
    SigmaFinite (J.map H') ∧
    ∃ N : Kernel MarkedHistory PlaneField,∃ _ : IsMarkovKernel N,∃ M : MarkedHistory→PlaneField,
      Measurable M ∧ Given J H' Prod.snd N ∧
      (∀ φ : PlaneTest,∀ᵐ x∂J,(N (H' x)).map (fun g=>g φ)=gaussianReal (M (H' x) φ)
        (greenCov (x.1.outside (τ x.1)) φ φ).toNNReal) ∧
      ∀ᵐ x∂J,x.1.hasBanks p (τ x.1) ∧ Represents (M (H' x)) (x.1.outside (τ x.1)) (x.1.mean p (τ x.1)) := by
  intro T hT Jraw I J hJ hτ H'
  letI := hT
  letI := hJ
  have hI : Measurable I := (hR.comp measurable_fst).prodMk measurable_snd
  let S (x : Ω) (W : Measure PlaneField) := ∃ M : PlaneField,(R x).hasBanks p (τ (R x)) ∧
    Represents M ((R x).outside (τ (R x))) ((R x).mean p (τ (R x))) ∧
    ∀ φ : PlaneTest,W.map (fun g=>g φ)=gaussianReal (M φ) (greenCov ((R x).outside (τ (R x))) φ φ).toNNReal
  obtain ⟨N,hN,hNG,hS,hFin⟩ := candidate_fiber_of_pathwise_seam hH hF hK
    (measurable_restrictDist A) L hd S hSeam
  letI := hN
  have hTac : T≪P := withDensity_absolutelyContinuous _ _
  have hJfst : Jraw.map Prod.fst=T := Measure.fst_compProd _ _
  have hLift {q : Ω→Prop} (hq : ∀ᵐ x∂P,q x) : ∀ᵐ x∂Jraw,q x.1 :=
    ae_of_ae_map measurable_fst.aemeasurable (hJfst.symm ▸ hTac.ae_le hq)
  have hcI : ∀ᵐ x∂Jraw,(I x).1∈planeCont := hLift hCont
  have hJc : ∀ᵐ x∂J,x.1∈planeCont :=
    (ae_map_iff hI.aemeasurable (measurableSet_planeCont.preimage measurable_fst)).2 hcI
  have hH' : AEMeasurable H' J := by
    have ht := hτ.comp_aemeasurable measurable_fst.aemeasurable
    exact ht.prodMk (aemeasurable_absolute measurable_fst hJc ht)
  have he : H∘Prod.fst=ᵐ[Jraw] H'∘I := hLift hObs
  have hFin' : SigmaFinite (J.map H') := by
    change SigmaFinite ((Jraw.map I).map H')
    rw [AEMeasurable.map_map_of_aemeasurable hH' hI.aemeasurable,Measure.map_congr he.symm]
    exact hFin
  have hGiven' : Given J H' Prod.snd N := N20_0.given_map_of_comp hI hH'
    measurable_snd.aemeasurable N.measurable (RMk.given_congr hNG he EventuallyEq.rfl)
  have hPathwise : ∀ᵐ x∂J,∃ M : PlaneField,x.1.hasBanks p (τ x.1) ∧
      Represents M (x.1.outside (τ x.1)) (x.1.mean p (τ x.1)) ∧
      ∀ φ : PlaneTest,(N (H' x)).map (fun g=>g φ)=gaussianReal (M φ) (greenCov (x.1.outside (τ x.1)) φ φ).toNNReal := by
    apply ae_map_continuous_pair_sigmaFinite hI.aemeasurable hcI
    filter_upwards [hLift hS,he] with x hx hr
    obtain ⟨M,hBanks,hRep,hEval⟩ := hx
    exact ⟨M,hBanks,hRep,fun φ=>by
      change (N ((H'∘I) x)).map _=_
      rw [←hr]
      exact hEval φ⟩
  refine ⟨hFin',N,hN,kernelMean ⊤ N,measurable_kernelMean _ _,hGiven',?_,?_⟩
  · intro φ
    filter_upwards [hPathwise] with x hx
    obtain ⟨M,_,_,hEval⟩ := hx
    rw [kernelMean_eq_of_gaussian_eval N (H' x) M (x.1.outside (τ x.1)) (fun c=>hEval _)]
    exact hEval φ
  · filter_upwards [hPathwise] with x hx
    obtain ⟨M,hBanks,hRep,hEval⟩ := hx
    rw [kernelMean_eq_of_gaussian_eval N (H' x) M (x.1.outside (τ x.1)) (fun c=>hEval _)]
    exact ⟨hBanks,hRep⟩

end IGBlueprint.Lib.N22_1
