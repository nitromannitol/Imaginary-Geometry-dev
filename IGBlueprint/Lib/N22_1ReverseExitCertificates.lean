import IGBlueprint.Lib.N22_1ReverseSeamLaw
import IGBlueprint.Lib.N22_1AmbientGaussian
import IGBlueprint.Lib.N22_1StoppedTraceBound
import IGBlueprint.Lib.N22_1ExitRead
import IGBlueprint.Lib.N22_1MarkedRecord
import IGBlueprint.Lib.N30_1PastGeometry

set_option autoImplicit false
set_option maxHeartbeats 2000000
noncomputable section
open Set Filter Topology MeasureTheory ProbabilityTheory Complex
open scoped ENNReal NNReal
open LQGMetric InteractingSLE.GFF
namespace IGBlueprint.Lib.N22_1
open IGBlueprint IGBlueprint.Lib N20_0 N21_2 N21_3 N25_2 N21_1Pair

/-- Every proper exit prescription supplies reverse seam certificates
for the actual conditional field law at each marked stop. -/
theorem reverse_exit_certificates_with_proper {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {h : Ω→PlaneField} (hh : IsNormalizedWPGFF h P)
    {U V O : Window} (G : ExitSeamSetup U O (closure (points V)))
    (hV : exitWindow V U) (hU : ZBAdmissible U) (hUne : (points U).Nonempty)
    {m : ℂ→ℝ} (hm : Harmonic (points U) m)
    (Lw : Kernel (Fld G.Y) (Fld G.E)) [IsMarkovKernel Lw]
    (hLw : Given ((P.prod volume).map (model 1 h)) (restrictDist G.Y) (restrictDist G.E) Lw)
    (Lp : Kernel (Fld G.Y) (Fld G.EU)) [IsMarkovKernel Lp]
    (hLp : Given (gffLaw U m) (restrictDist G.Y) (restrictDist G.EU) Lp)
    {p : Seed} {J : Measure (ExitPair U)} (hJ : ExitPrescription p m V J)
    {τ : PlaneRay→ℝ} (hτ : exitStop V J τ) :
    let W₀ := (P.prod volume).map (model 1 h)
    let P₀ := gffLaw U m
    let W' := W₀.map (restrictDist G.A)
    let P' := P₀.map (restrictDist G.A)
    let d := ((P'.map (restrictDist G.Y)).rnDeriv (W'.map (restrictDist G.Y)))∘restrictDist G.Y
    let H := fun x : ExitPair U=>(τ x.1,x.1.absolute (τ x.1))
    ∃ R : ExitPair U→MarkedHistory,Measurable R ∧ R=ᵐ[J] H ∧
      ∃ K : Kernel MarkedHistory (Fld U),∃ _ : IsMarkovKernel K,Given J R Prod.snd K ∧
        ∀ᵐ x∂J,Given W₀ (restrictDist G.A) id (G.planeGlue Lw) ∧
          Given P₀ (restrictDist G.A) id (G.properGlue Lp) ∧
          (P'.rnDeriv W'=ᵐ[W'] d) ∧
          Given (K (R x)) (restrictDist G.A) id (G.properGlue Lp) ∧
          ∃ W : Measure PlaneField,IsProbabilityMeasure W ∧ Given W (restrictDist G.A) id (G.planeGlue Lw) ∧
            (∃ MW : PlaneField,x.1.hasBanks p (τ x.1) ∧
              Represents MW (x.1.outside (τ x.1)) (x.1.mean p (τ x.1)) ∧
              ∀ φ : PlaneTest,W.map (fun g=>g φ)=gaussianReal (MW φ) (greenCov (x.1.outside (τ x.1)) φ φ).toNNReal) ∧
            ∃ c : ℝ≥0∞,c≠0 ∧ c≠∞ ∧ ((K (R x)).map (restrictDist G.A)).withDensity (fun x=>(d x)⁻¹)=c • W.map (restrictDist G.A) := by
  intro W₀ P₀ W' P' d H
  letI := hJ.1.1
  have ht := hτ.1.1.comp_aemeasurable (measurable_fst : Measurable (Prod.fst : ExitPair U→PlaneRay)).aemeasurable
  have hH : AEMeasurable H J := ht.prodMk (aemeasurable_absolute measurable_fst (exit_continuous hJ) ht)
  let R := hH.mk H
  have hR := hH.measurable_mk
  have hHR : H=ᵐ[J] R := hH.ae_eq_mk
  obtain ⟨M,hM,hGreen⟩ := hJ.2.2 τ hτ
  have hG : GreenGiven J (readSigma J R) Prod.snd M (fun x=>points U\x.1.trace (τ x.1)) := by
    rw [←disk_readSigma_congr hHR]
    exact hGreen
  let K := condDistrib Prod.snd R J
  have hGiven : Given J R Prod.snd K := given_condDistrib hR.aemeasurable measurable_snd.aemeasurable
  have hA : ∀ᵐ x∂J,IsOpen (points U\x.1.trace (τ x.1)) ∧ (points U\x.1.trace (τ x.1))⊆points U := by
    filter_upwards [hJ.2.1,hτ.2] with x hx hb
    have he : x.1.admissibleTo (τ x.1) :=
      ⟨N30_1PastGeometry.geometricTo_mono hx.2.1.1 hb,fun s t hst h₂=>hx.2.1.2 s t hst (h₂.trans hb)⟩
    exact ⟨U.isOpen.sdiff (isClosed_trace _ _ he.1.1 he.1.2.2.1),sdiff_subset⟩
  have hFull := greenGiven_condDistrib_full hU measurable_snd.aemeasurable hR hA hG
  have hKne : (closure (points V)).Nonempty := ⟨0,subset_closure hV.1⟩
  refine ⟨R,hR,hHR.symm,K,inferInstance,hGiven,?_⟩
  filter_upwards [hJ.2.1,hτ.2,hM,hFull,hA] with x hx hb hMx hQ hAx
  have he : x.1.admissibleTo (τ x.1) :=
    ⟨N30_1PastGeometry.geometricTo_mono hx.2.1.1 hb,fun s t hst h₂=>hx.2.1.2 s t hst (h₂.trans hb)⟩
  have hTK := stopped_trace_subset_closure hV.1 hx.1 hx.2.1 hb
  obtain ⟨ξ,hξ,hξG,hQEq⟩ := hQ
  letI := hξ
  let D := win (points U\x.1.trace (τ x.1))
  have hD : points D=points U\x.1.trace (τ x.1) := hAx.1.interior_eq
  have hChar (φ : Test U) : (∫ T,cis (T φ)∂K (R x))=charGaussian (M x φ) (greenCov (points D) φ φ) := by
    rw [hQEq]
    apply ambient_shift_char
    intro ψ
    have hGauss := hξG.gaussian.hasGaussianLaw_eval ψ
    have hi := integral_exp_I_mul_of_hasGaussianLaw hGauss (hξG.centered ψ)
    rw [←covariance_self hGauss.aemeasurable,hξG.covariance_eq'] at hi
    have he : (fun T : Fld U=>cis (T ψ))=fun T=>cexp (I*(T ψ:ℂ)) := by funext T;unfold cis;rw [mul_comm]
    change (∫ T : Fld U,cexp (I*(T ψ:ℂ))∂ξ)=_ at hi
    rw [he,hi]
    unfold charGaussian
    rw [Complex.ofReal_exp]
    congr 1
    push_cast
    dsimp [points]
    change -(1/2 : ℂ) * (greenCov (points D) ψ ψ : ℂ) = I * 0 - (greenCov (points D) ψ ψ : ℂ) / 2
    ring
  obtain ⟨hW₀,hP₀,hRN,hProper,W,hW,hWG,⟨MW,hMW,hEval⟩,c,hc0,hct,hSeam⟩ :=
    reverse_seam_law_with_proper hh G hV.2.2.1 hKne hU hUne hm Lw hLw Lp hLp p (τ x.1) he hTK
      hMx hD hξG hQEq hChar
  exact ⟨hW₀,hP₀,hRN,hProper,W,hW,hWG,⟨MW,hMx.1,hMW,hEval⟩,c,hc0,hct,hSeam⟩

/-- Every proper exit prescription supplies reverse seam certificates
for the actual conditional field law at each marked stop. -/
theorem reverse_exit_certificates {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {h : Ω→PlaneField} (hh : IsNormalizedWPGFF h P)
    {U V O : Window} (G : ExitSeamSetup U O (closure (points V)))
    (hV : exitWindow V U) (hU : ZBAdmissible U) (hUne : (points U).Nonempty)
    {m : ℂ→ℝ} (hm : Harmonic (points U) m)
    (Lw : Kernel (Fld G.Y) (Fld G.E)) [IsMarkovKernel Lw]
    (hLw : Given ((P.prod volume).map (model 1 h)) (restrictDist G.Y) (restrictDist G.E) Lw)
    (Lp : Kernel (Fld G.Y) (Fld G.EU)) [IsMarkovKernel Lp]
    (hLp : Given (gffLaw U m) (restrictDist G.Y) (restrictDist G.EU) Lp)
    {p : Seed} {J : Measure (ExitPair U)} (hJ : ExitPrescription p m V J)
    {τ : PlaneRay→ℝ} (hτ : exitStop V J τ) :
    let W₀ := (P.prod volume).map (model 1 h)
    let P₀ := gffLaw U m
    let W' := W₀.map (restrictDist G.A)
    let P' := P₀.map (restrictDist G.A)
    let d := ((P'.map (restrictDist G.Y)).rnDeriv (W'.map (restrictDist G.Y)))∘restrictDist G.Y
    let H := fun x : ExitPair U=>(τ x.1,x.1.absolute (τ x.1))
    ∃ R : ExitPair U→MarkedHistory,Measurable R ∧ R=ᵐ[J] H ∧
      ∃ K : Kernel MarkedHistory (Fld U),∃ _ : IsMarkovKernel K,Given J R Prod.snd K ∧
        ∀ᵐ x∂J,Given W₀ (restrictDist G.A) id (G.planeGlue Lw) ∧
          Given P₀ (restrictDist G.A) id (G.properGlue Lp) ∧
          (P'.rnDeriv W'=ᵐ[W'] d) ∧
          ∃ W : Measure PlaneField,IsProbabilityMeasure W ∧ Given W (restrictDist G.A) id (G.planeGlue Lw) ∧
            (∃ MW : PlaneField,x.1.hasBanks p (τ x.1) ∧
              Represents MW (x.1.outside (τ x.1)) (x.1.mean p (τ x.1)) ∧
              ∀ φ : PlaneTest,W.map (fun g=>g φ)=gaussianReal (MW φ) (greenCov (x.1.outside (τ x.1)) φ φ).toNNReal) ∧
            ∃ c : ℝ≥0∞,c≠0 ∧ c≠∞ ∧ ((K (R x)).map (restrictDist G.A)).withDensity (fun x=>(d x)⁻¹)=c • W.map (restrictDist G.A) := by
  obtain ⟨R,hR,hRH,K,hK,hGiven,hCert⟩ := reverse_exit_certificates_with_proper hh G hV hU hUne hm Lw hLw Lp hLp hJ hτ
  refine ⟨R,hR,hRH,K,hK,hGiven,?_⟩
  filter_upwards [hCert] with x hx
  exact ⟨hx.1,hx.2.1,hx.2.2.1,hx.2.2.2.2⟩

end IGBlueprint.Lib.N22_1
