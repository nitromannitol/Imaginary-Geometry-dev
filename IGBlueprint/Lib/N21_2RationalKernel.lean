import IGBlueprint.S21Radial
import IGBlueprint.Lib.N21_2RationalRestart
import IGBlueprint.Lib.N21_2WeakSealed
import IGBlueprint.Lib.N21_1DiskKernelsAll

set_option autoImplicit false
set_option maxHeartbeats 2000000
noncomputable section
open Set Filter Topology MeasureTheory ProbabilityTheory InteractingSLE LQGMetric
open scoped NNReal ENNReal Real Classical
namespace IGBlueprint.Lib.N21_2
open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N21_1Pair
open IGBlueprint.Lib.N2_2Noise (gam)
open IGBlueprint.Lib.N2_2Integrand (filt)
open IGBlueprint.Lib.N2_2Ito
open InteractingSLE.Sec2.Assembly (PCode)

/-- Select the Borel disk kernel with the usual-augmented stopped
identities needed when disintegrating a plane record stop. -/
theorem exists_diskKernels_rational_common (q b C : ℝ) (hq : 0<q) :
    ∃ L : CircleWord→Measure DiskPair,DiskKernels q b C L ∧
    ∀ a : CircleWord,a.ordered→¬a.killed→
      ∃ M : Radial×ℝ≥0→DiskField,Measurable M ∧
      (∀ᵐ r∂radial q (b/Real.sqrt q) a,r.sealedMeans a q b C (fun t=>M (r,t)) ∧
        ∀ φ : DiskTest,ContinuousOn (fun t=>M (r,t) φ) {t : ℝ≥0 | (t:ℝ≥0∞)<r.life}) ∧
      (∀ τ : Radial→ℝ≥0,RecordStop (radial q (b/Real.sqrt q) a) Radial.past τ→
        let ν := (L a).restrict {p | (τ p.1:ℝ≥0∞)<p.1.life}
        GreenGiven ν (readSigma ν (fun p : DiskPair=>p.1.record a (τ p.1))) Prod.snd (fun p=>M (p.1,τ p.1)) (fun p=>p.1.residual (τ p.1)) ∧
        FieldMartAt ν (fun t p=>p.1.innovation a q b t) (fun p=>(τ p.1:ℝ≥0∞)) (fun p=>p.1.poisson) (a.harmonic q C) (fun p=>p.1.residual (τ p.1)) (fun p=>M (p.1,τ p.1)) ∧
        Given ν (fun p : DiskPair=>p.1.record a (τ p.1)) (fun p=>(p.1.rest (τ p.1),p.1.rechart (a.strength q) (chi q) b (τ p.1) p.2)) (fun z=>L z.2.2)) ∧
      ∀ τ : Radial→ℝ≥0,RationalRecordStop (radial q (b/Real.sqrt q) a) τ→
        let ν := (L a).restrict {p | (τ p.1:ℝ≥0∞)<p.1.life}
        GreenGiven ν (readSigma ν (fun p : DiskPair=>p.1.record a (τ p.1))) Prod.snd (fun p=>M (p.1,τ p.1)) (fun p=>p.1.residual (τ p.1)) ∧
        Given ν (fun p : DiskPair=>p.1.record a (τ p.1)) (fun p=>(p.1.rest (τ p.1),p.1.rechart (a.strength q) (chi q) b (τ p.1) p.2)) (fun z=>L z.2.2) := by
  obtain ⟨L,K,hL,hKm,hCouple,hAgree,hK,hMix⟩ := exists_diskKernel_terminalReads q b C hq
  have hLp (c : CircleWord) (hc : c.ordered) : IsProbabilityMeasure (L c) := by
    haveI := (radial_probKernelOn q (b/Real.sqrt q) hq).2 c hc
    apply (Measure.isProbabilityMeasure_map_iff (μ := L c) measurable_fst.aemeasurable).1
    rw [(hCouple c hc).1.1]
    infer_instance
  have hLive (a : CircleWord) (ha : a.ordered) (hk : ¬a.killed) :
      ∃ M : Radial×ℝ≥0→DiskField,Measurable M ∧
      (∀ᵐ r∂radial q (b/Real.sqrt q) a,r.sealedMeans a q b C (fun t=>M (r,t)) ∧
        ∀ φ : DiskTest,ContinuousOn (fun t=>M (r,t) φ) {t : ℝ≥0 | (t:ℝ≥0∞)<r.life}) ∧
      (∀ τ : Radial→ℝ≥0,RecordStop (radial q (b/Real.sqrt q) a) Radial.past τ→
        let ν := (L a).restrict {p | (τ p.1:ℝ≥0∞)<p.1.life}
        GreenGiven ν (readSigma ν (fun p : DiskPair=>p.1.record a (τ p.1))) Prod.snd (fun p=>M (p.1,τ p.1)) (fun p=>p.1.residual (τ p.1)) ∧
        FieldMartAt ν (fun t p=>p.1.innovation a q b t) (fun p=>(τ p.1:ℝ≥0∞)) (fun p=>p.1.poisson) (a.harmonic q C) (fun p=>p.1.residual (τ p.1)) (fun p=>M (p.1,τ p.1)) ∧
        Given ν (fun p : DiskPair=>p.1.record a (τ p.1)) (fun p=>(p.1.rest (τ p.1),p.1.rechart (a.strength q) (chi q) b (τ p.1) p.2)) (fun z=>L z.2.2)) ∧
      (∀ τ : Radial→ℝ≥0,RationalRecordStop (radial q (b/Real.sqrt q) a) τ→
        let ν := (L a).restrict {p | (τ p.1:ℝ≥0∞)<p.1.life}
        GreenGiven ν (readSigma ν (fun p : DiskPair=>p.1.record a (τ p.1))) Prod.snd (fun p=>M (p.1,τ p.1)) (fun p=>p.1.residual (τ p.1)) ∧
        Given ν (fun p : DiskPair=>p.1.record a (τ p.1)) (fun p=>(p.1.rest (τ p.1),p.1.rechart (a.strength q) (chi q) b (τ p.1) p.2)) (fun z=>L z.2.2)) := by
    obtain ⟨P,hP,F,X,hs,hc,hLaw⟩ := exists_radialCode_experiment (μ := b/Real.sqrt q) hq ha hk
    letI : IsProbabilityMeasure P := hP
    have hBc := continuous_codeNoise
    have hLife : IsStoppingTime (filt F P) (Radial.life ∘ X) := fun t => Ito.le_usualAugmentation F P t _ (isStoppingTime_radial_life hs.2.2.2.1 t)
    obtain ⟨J,hJ,hG,hEval⟩ := exists_diskGaussField hq ha hs hLaw hc hBc hLife
    have hJm (φ : DiskTest) := (hJ φ).1
    have hJlim (φ : DiskTest) := (hJ φ).2.2
    have hLa := hAgree a ha PCode P F X codeNoise hs hLaw hc J hJlim
    obtain ⟨M,J₀,hMm,hJ₀m,hStop,hSealed,hStops⟩ := exists_diskCommonSealed_continuous (C := C) hq ha hs hLaw hc hBc hJm hJlim hG hEval
    have hMixN (N : ℕ) (c : CircleWord) (hc : c.ordered) (hlen : c.data.length=N) :
        L c=diskGaussJoint c q C (radial q (b/Real.sqrt q) c) id Radial.life (fun φ r => K N φ (readParamWord N c,r)) := by
      subst N
      exact hMix c hc
    have hMix' := hMixN a.data.length
    refine ⟨M,hMm,hSealed,?_,?_⟩
    · intro τ hτ
      obtain ⟨hGreen,hMart⟩ := hStops τ hτ
      have hGiven := diskRestart_recordStop hq ha hs hLaw hc hBc hJm hJlim hG hEval hMm (hSealed.mono fun _ h=>h.1) hStop (hKm a.data.length) (hK a.data.length) hL hLp hMix' hτ
      rw [hLa]
      exact ⟨hGreen,hMart,hGiven⟩
    · intro τ hτ
      have hGiven := diskRestart_rationalStop hq ha hs hLaw hc hBc hJm hJlim hG hEval hMm (hSealed.mono fun _ h=>h.1) hStop (hKm a.data.length) (hK a.data.length) hL hLp hMix' hτ
      let G := RMk.hullFilt F P
      have hsG : RadialSDE q (b/Real.sqrt q) a P G X codeNoise :=
        ⟨hs.1,hs.2.1,filteredBrownian_hull hs.2.2.1,fun t => (hs.2.2.2.1 t).mono (RMk.le_hullFilt F P t) le_rfl,hs.2.2.2.2⟩
      have hT := rationalRecordStop_augmented hs.2.1 hs.2.2.2.1 (hLaw.symm ▸ hτ)
      have hS := hStop (τ ∘ X) hT
      let N (x : Radial×ℝ≥0) := M x-regular dWin (a.harmonic q C)
      have hNm : Measurable N := (N25_2.measurable_sub_fld _).comp hMm
      have hEvalN (φ : DiskTest) : ∀ᵐ ω∂P.restrict {ω | (τ (X ω):ℝ≥0∞)<(X ω).life}, N (X ω,τ (X ω)) φ=-J₀ φ (X ω,τ (X ω)) := by
        filter_upwards [(hS φ).2] with ω hw
        change M (X ω,τ (X ω)) φ - regular dWin (a.harmonic q C) φ=_
        change M (X ω,τ (X ω)) φ=-J₀ φ (X ω,τ (X ω))+against (a.harmonic q C) φ at hw
        rw [hw,N25_2.regular_apply (locallyIntegrable_diskHarmonic a q C)]
        simp [against]
      have hGreen := (diskGaussJoint_common_at (C:=C) hq ha hsG hLaw hc hBc hτ.1 hT hJm hJlim hG hEval hNm (fun φ=>(hS φ).1) hEvalN).1
      have hMean (x : DiskPair) : N (x.1,τ x.1)+regular dWin (a.harmonic q C)=M (x.1,τ x.1) := sub_add_cancel _ _
      simp_rw [hMean] at hGreen
      rw [hLa]
      exact ⟨hGreen,hGiven⟩
  refine ⟨L,⟨⟨⟨L,hL,fun _ _=>rfl⟩,hLp⟩,?_⟩,?_⟩
  · intro a ha
    refine ⟨(hCouple a ha).1,(hCouple a ha).2,?_⟩
    by_cases hk : a.killed
    · exact diskKernel_killed_stops hq ha hk (hCouple a ha).1
    obtain ⟨M,hM,hS,hO,hR⟩ := hLive a ha hk
    exact ⟨fun r t=>M (r,t),hS.mono fun _ h=>h.1,hO⟩
  · intro a ha hk
    obtain ⟨M,hM,hS,hO,hR⟩ := hLive a ha hk
    exact ⟨M,hM,hS,hO,hR⟩

theorem exists_diskKernels_rational (q b C : ℝ) (hq : 0<q) :
    ∃ L : CircleWord→Measure DiskPair,DiskKernels q b C L ∧
    ∀ a : CircleWord,a.ordered→¬a.killed→
      ∃ M : Radial×ℝ≥0→DiskField,Measurable M ∧
      (∀ᵐ r∂radial q (b/Real.sqrt q) a,r.sealedMeans a q b C (fun t=>M (r,t)) ∧
        ∀ φ : DiskTest,ContinuousOn (fun t=>M (r,t) φ) {t : ℝ≥0 | (t:ℝ≥0∞)<r.life}) ∧
      ∀ τ : Radial→ℝ≥0,RationalRecordStop (radial q (b/Real.sqrt q) a) τ→
        let ν := (L a).restrict {p | (τ p.1:ℝ≥0∞)<p.1.life}
        GreenGiven ν (readSigma ν (fun p : DiskPair=>p.1.record a (τ p.1))) Prod.snd (fun p=>M (p.1,τ p.1)) (fun p=>p.1.residual (τ p.1)) ∧
        Given ν (fun p : DiskPair=>p.1.record a (τ p.1)) (fun p=>(p.1.rest (τ p.1),p.1.rechart (a.strength q) (chi q) b (τ p.1) p.2)) (fun z=>L z.2.2) := by
  obtain ⟨L,hL,hR⟩ := exists_diskKernels_rational_common q b C hq
  refine ⟨L,hL,fun a ha hk=>?_⟩
  obtain ⟨M,hMm,hSeal,_,hStop⟩ := hR a ha hk
  exact ⟨M,hMm,hSeal,hStop⟩

end IGBlueprint.Lib.N21_2
