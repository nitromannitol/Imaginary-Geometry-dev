import IGBlueprint.Lib.N21_1DiskJointKernel

set_option autoImplicit false
set_option maxHeartbeats 1000000
noncomputable section

open Set Filter Topology MeasureTheory ProbabilityTheory InteractingSLE
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N21_1Pair

open IGBlueprint.Lib.N2_2Ito
open LQGMetric

/-- Every measurable choice of the constructed joint law has the
parametric terminal scalar reads as its mixture representation. -/
theorem exists_diskKernel_terminalReads (q b C : ℝ) (hq : 0<q) :
    ∃ (L : CircleWord → Measure DiskPair) (J : ∀ N : ℕ,DiskTest → ParamWord N × Radial → ℝ),
      Measurable L ∧ (∀ N φ,Measurable (J N φ)) ∧
      (∀ a : CircleWord,a.ordered → Coupling (L a) (radial q (b/Real.sqrt q) a) (gffLaw dWin (a.harmonic q C)) ∧
        GFF (L a) (fun p => a.absolute q b p.2) (a.harmonic q C+insertion (a.strength q) b)) ∧
      (∀ (a : CircleWord),a.ordered → ∀ (Ω : Type) [mΩ : MeasurableSpace Ω]
        (P : Measure Ω) (F : Filtration ℝ≥0 mΩ) (X : Ω → Radial) (B : ℝ≥0 → Ω → ℝ),
        RadialSDE q (b/Real.sqrt q) a P F X B → P.map X=radial q (b/Real.sqrt q) a →
        (∀ ω,Continuous (X ω).W ∧ ∀ i,Continuous ((X ω).V i)) →
        ∀ I : DiskTest → Ω → ℝ,
          (∀ φ,TendstoInMeasure P (predSum (stoppedProcess B (Radial.life ∘ X))
            (diskIntegrand a.data.length X φ)) atTop (I φ)) →
          L a=diskGaussJoint a q C P X (Radial.life ∘ X) I) ∧
      (∀ N (u : ParamWord N), (paramWord N u).ordered → ∀ φ : DiskTest,
        TendstoInMeasure (radial q (b/Real.sqrt q) (paramWord N u))
          (fun n r => diskPredRead (paramWord N u) q b Radial.life φ n (encodeRadial r)) atTop (fun r => J N φ (u,r))) ∧
      ∀ a : CircleWord,a.ordered → L a=diskGaussJoint a q C (radial q (b/Real.sqrt q) a) id Radial.life
        (fun φ r => J a.data.length φ (readParamWord a.data.length a,r)) := by
  obtain ⟨L,hL,hCouple,hAgree⟩ := exists_diskJointKernel q b C hq
  choose J hJm hJ hI using exists_paramDiskTerminalRead_withLimit q b hq
  refine ⟨L,J,hL,hJm,hCouple,hAgree,hJ,?_⟩
  intro a ha
  obtain ⟨Q,I,hQ,hLaw,hI₀,hG,_,_⟩ := exists_diskExperimentJoint (C := C) (b := b) hq ha
  let X := decodeRadial ∘ (Prod.snd : RadialExperimentCode → RadialCode)
  have hs := hQ.radialSDE
  have hc (ω : RadialExperimentCode) := decodeRadial_continuous ω.2
  have hJm' (φ : DiskTest) : Measurable (fun r => J a.data.length φ (readParamWord a.data.length a,r)) :=
    (hJm _ φ).comp (measurable_const.prodMk measurable_id)
  have he : paramWord a.data.length (readParamWord a.data.length a)=a := paramWord_read _ rfl
  have hEq (φ : DiskTest) : (fun r => J a.data.length φ (readParamWord a.data.length a,r))∘X=ᵐ[(Q:Measure RadialExperimentCode)] I φ := by
    have hh := hI a.data.length (readParamWord a.data.length a)
    rw [he] at hh
    exact hh ha RadialExperimentCode Q experimentFiltration X experimentBrownian hs hLaw hc φ _ (hI₀ φ).2.2
  rw [hAgree a ha RadialExperimentCode Q experimentFiltration X experimentBrownian hs hLaw hc I (fun φ => (hI₀ φ).2.2),← hLaw]
  exact (diskGaussJoint_map_radial hs.2.1 a q C hJm' hEq).symm

end IGBlueprint.Lib.N21_1Pair
