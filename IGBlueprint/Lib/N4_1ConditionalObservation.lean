import IGBlueprint.Lib.N4_1ConditionalRecordReaders
import IGBlueprint.Lib.N4_1ClosedCapObservation
import IGBlueprint.Lib.N4_1ObservationLaw

/-! Apply the closed conditional Gaussian law to the genuine observed
cap of a completed signed coupling, with all record readers derived
from the actual directed observation. -/
set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology Complex LQGMetric
open scoped NNReal ENNReal
namespace IGBlueprint.Lib.N4_1
open N2_2Integrand

set_option maxHeartbeats 1000000 in
theorem launch_conditional_closed_of_coupling {q : ℝ} {N : Nest} {A : Launch}
    (hq : 0 < q) (hN : N.valid) (hA : A.valid N) {e : Experiment}
    {X : e.space → Stage} {h : e.space → HField}
    (hCC : CompletedCoupling q A.word e.law X h)
    (hlaw : HasLawOn e.law (fun ω => ((X ω).path,h ω)) (paired q A.word))
    {F : Filtration ℝ≥0 e.sigma} {B : ℝ≥0 → e.space → ℝ}
    (hC : SignedCoupling q A.word e.law F X B h) (r : RecordedDrive A.word X) :
    ∃ (σ : e.space → ℝ≥0∞) (_ : IsStoppingTime (driveInfo e.law A.word X r) σ)
      (Z : e.space → Curve), Measurable Z ∧
      (∀ᵐ ω ∂e.law, (X ω).generated ∧ 0 < σ ω ∧ σ ω ≠ ⊤ ∧ σ ω ≤ (X ω).life ∧
        Z ω = A.segment N (X ω).path ∧
        (∀ t < (σ ω).toNNReal, pt ((X ω).η t) ∉ capE N A) ∧
        (σ ω = (X ω).life ∨ pt ((X ω).η (σ ω).toNNReal) ∈ capE N A)) ∧
      e.law.map (fun ω => (Z ω,A.localField N q (h ω))) = A.experiment N q ∧
      ∃ (push : Test N.middle.inside →ₗ[ℝ] HTest)
        (M₀ : Curve → Fld N.middle.inside) (C : Curve → CoordJ → CoordJ → ℝ),
        (∀ φ, tsupport (push φ : ℂ → ℝ) ⊆ localCoord A.embed '' points N.middle.inside) ∧
        (∀ u φ, against u (push φ) = against (u ∘ localCoord A.embed) φ) ∧
        (∀ T φ, A.localField N q T φ = T (push φ) + against (fun z => -chi q * A.arg z) φ) ∧
        Measurable M₀ ∧ (∀ i j, Measurable fun c => C c i j) ∧
        (∀ φ : Test N.middle.inside, TendstoInMeasure e.law
          (predictableSum (fun ω t => against (chordPoisson (X ω).toDrive t) (push φ)) B σ) atTop
          (fun ω => against (A.word.mean q) (push φ)+against (fun z => -chi q * A.arg z) φ-M₀ (Z ω) φ)) ∧
        (∀ i j, ∀ᵐ ω ∂e.law, C (Z ω) i j = greenCov (H \ (H ∩ (X ω).track (σ ω).toNNReal))
          (push (comb N.middle.inside i)) (push (comb N.middle.inside j))) ∧
        letI : IsFiniteMeasure (A.experiment N q) := by
          haveI := isProbabilityMeasure_paired hq hA.1.1
          unfold Launch.experiment
          infer_instance
        ∀ᵐ c ∂(A.experiment N q).fst, ∀ (J : Finset CoordJ) (v : J → ℝ),
          (∫ T', cexp (I * ((∑ j : J, v j * T' (comb N.middle.inside j) : ℝ) : ℂ))
            ∂(A.experiment N q).condKernel c) =
            charGaussian (∑ j : J, v j * M₀ c (comb N.middle.inside j))
              (∑ i : J, ∑ j : J, v i * v j * C c i j) := by
  letI : IsProbabilityMeasure e.law := hC.1
  obtain ⟨τ,hτ,σ,hσ,hlt,hmono,hle,hlim,Z,hZm,hgeom⟩ := closed_cap_observation_of_coupling hq hN hA hCC r
  have hZmeas := hZm.mono (iSup_le fun n => (hτ n).measurableSpace_le) le_rfl
  have hLaw := launch_observation_law hq hN hA hlaw (hgeom.mono fun _ hg => hg.2.2.2.2.1)
  have hgeom' : ∀ᵐ ω ∂e.law, (X ω).generated ∧ Continuous (X ω).W ∧
      (∀ i, Continuous (drvL A.word X i · ω)) ∧
      (∀ i, Continuous (drvR A.word X i · ω)) ∧ Continuous (B · ω) ∧
      0 < σ ω ∧ σ ω ≠ ⊤ ∧ σ ω ≤ (X ω).life ∧ Z ω = A.segment N (X ω).path ∧
      (∀ t < (σ ω).toNNReal, pt ((X ω).η t) ∉ A.embed '' N.inner.edge.trace) ∧
      (σ ω = (X ω).life ∨ pt ((X ω).η (σ ω).toNNReal) ∈ A.embed '' N.inner.edge.trace) := by
    filter_upwards [hgeom,hCC.2.2,(evol hC).1.1.cont] with ω hg hf hBc
    exact ⟨hg.1,hf.1.1,fun i => hf.1.2.1 _ _,fun i => hf.1.2.1 _ _,hBc,hg.2⟩
  obtain ⟨T,a,b,hT,hTr,ha,har,hb,hbr⟩ := exists_launch_closed_readers hq hN hA hC hgeom'
  obtain ⟨push,hpush,hchange,hlocal,hconditional⟩ := launch_conditional_closed hq hN hA hC
    (hgeom.mono fun _ hg => hg.1) r hτ hlt hmono hσ
    (hgeom.mono fun _ hg => ⟨hg.2.2.1,hg.2.2.2.1⟩) hle hlim
  obtain ⟨M₀,C,hMm,hCm,hmean,hcov,hchar⟩ := hconditional Z hZm hLaw T hT hTr
    (fun j => a (push (comb N.middle.inside j))) (fun j => ha _) (fun j => har _) b hb hbr
  exact ⟨σ,hσ,Z,hZmeas,hgeom,hLaw,push,M₀,C,hpush,hchange,hlocal,hMm,hCm,hmean,hcov,hchar⟩

end IGBlueprint.Lib.N4_1
