import IGBlueprint.Lib.N21_1DiskKernelKilledStops
import IGBlueprint.Lib.N21_1DiskRestartRecordStop
import IGBlueprint.Lib.N21_1DiskRestartKernelRead
import IGBlueprint.Lib.N21_1DiskCommonSealed
import IGBlueprint.Lib.N21_1PairValidity
import IGBlueprint.Lib.N21_1PairMarkov
import IGBlueprint.Lib.N21_1PairStrongRecovery
import IGBlueprint.Lib.N21_1

set_option autoImplicit false
set_option maxHeartbeats 1600000
noncomputable section

open Set Filter Topology MeasureTheory ProbabilityTheory InteractingSLE
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N21_1Pair
open IGBlueprint.Lib.N2_2Noise (gam)
open IGBlueprint.Lib.N2_2Integrand (filt)
open IGBlueprint.Lib.N2_2Ito
open InteractingSLE.Sec2.Assembly (PCode)
open LQGMetric

/-- A Borel joint coupling with every frozen radial-field clause. -/
theorem exists_diskKernels_all (q b C : ℝ) (hq : 0<q) : ∃ L : CircleWord → Measure DiskPair,
    ProbKernelOn {a | a.ordered} L ∧
    ∀ a : CircleWord, a.ordered →
      let P := L a
      let μ := b/Real.sqrt q
      Coupling P (radial q μ a) (gffLaw dWin (a.harmonic q C)) ∧
      GFF P (fun x => a.absolute q b x.2) (a.harmonic q C + insertion (a.strength q) b) ∧
      ∃ M : Radial → ℝ≥0 → DiskField,
        (∀ᵐ r ∂radial q μ a, r.sealedMeans a q b C (M r)) ∧
        ∀ τ : Radial → ℝ≥0, RecordStop (radial q μ a) Radial.past τ →
          let ν := P.restrict {x | (τ x.1 : ℝ≥0∞) < x.1.life}
          let H := fun x : DiskPair => x.1.record a (τ x.1)
          let A := fun x : DiskPair => x.1.residual (τ x.1)
          let m := fun x : DiskPair => M x.1 (τ x.1)
          GreenGiven ν (readSigma ν H) Prod.snd m A ∧
          FieldMartAt ν (fun t x => x.1.innovation a q b t)
            (fun x => τ x.1) (fun x => x.1.poisson) (a.harmonic q C) A m ∧
          Given ν H (fun x => (x.1.rest (τ x.1),
            x.1.rechart (a.strength q) (chi q) b (τ x.1) x.2)) (fun z => L z.2.2) := by
  obtain ⟨L,K,hL,hKm,hCouple,hAgree,hK,hMix⟩ := exists_diskKernel_terminalReads q b C hq
  have hLp (c : CircleWord) (hc : c.ordered) : IsProbabilityMeasure (L c) := by
    haveI := (radial_probKernelOn q (b/Real.sqrt q) hq).2 c hc
    apply (Measure.isProbabilityMeasure_map_iff (μ := L c) measurable_fst.aemeasurable).1
    rw [(hCouple c hc).1.1]
    infer_instance
  refine ⟨L,⟨⟨L,hL,fun _ _ => rfl⟩,hLp⟩,?_⟩
  intro a ha
  refine ⟨(hCouple a ha).1,(hCouple a ha).2,?_⟩
  by_cases hk : a.killed
  · exact diskKernel_killed_stops hq ha hk (hCouple a ha).1
  obtain ⟨P,hP,F,X,hs,hc,hLaw⟩ := exists_radialCode_experiment (μ := b/Real.sqrt q) hq ha hk
  letI : IsProbabilityMeasure P := hP
  have hBc := continuous_codeNoise
  have hLife : IsStoppingTime (filt F P) (Radial.life ∘ X) := fun t => Ito.le_usualAugmentation F P t _ (isStoppingTime_radial_life hs.2.2.2.1 t)
  obtain ⟨J,hJ,hG,hEval⟩ := exists_diskGaussField hq ha hs hLaw hc hBc hLife
  have hJm (φ : DiskTest) := (hJ φ).1
  have hJlim (φ : DiskTest) := (hJ φ).2.2
  have hLa := hAgree a ha PCode P F X codeNoise hs hLaw hc J hJlim
  obtain ⟨M,J₀,hMm,hJ₀m,hStop,hSealed,hStops⟩ := exists_diskCommonSealed_withStop (C := C) hq ha hs hLaw hc hBc hJm hJlim hG hEval
  refine ⟨fun r t => M (r,t),hSealed,?_⟩
  intro τ hτ
  have hMixN (N : ℕ) (c : CircleWord) (hc : c.ordered) (hlen : c.data.length=N) :
      L c=diskGaussJoint c q C (radial q (b/Real.sqrt q) c) id Radial.life (fun φ r => K N φ (readParamWord N c,r)) := by
    subst N
    exact hMix c hc
  have hMix' := hMixN a.data.length
  obtain ⟨hGreen,hMart⟩ := hStops τ hτ
  have hGiven := diskRestart_recordStop hq ha hs hLaw hc hBc hJm hJlim hG hEval hMm hSealed hStop (hKm a.data.length) (hK a.data.length) hL hLp hMix' hτ
  rw [hLa]
  exact ⟨hGreen,hMart,hGiven⟩

end IGBlueprint.Lib.N21_1Pair
