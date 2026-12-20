import IGBlueprint.Lib.N21_1DiskSurvivorProfile
import IGBlueprint.Lib.N21_1DiskCommonGeometry

set_option autoImplicit false
set_option maxHeartbeats 1000000
noncomputable section

open Set Filter Topology MeasureTheory ProbabilityTheory InteractingSLE LQGMetric
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N21_1Pair

open IGBlueprint.Lib.RMk (hullFilt le_hullFilt)
open InteractingSLE.Sec2.Assembly (PCode dyad)
open IGBlueprint.Lib.N2_2Noise (gam)
open IGBlueprint.Lib.N2_2Ito
open IGBlueprint.Lib.N2_2Integrand (filt)

/-- The common distribution mean satisfies every sealed-mean clause and
the stopped Green and field martingale laws. -/
theorem exists_diskCommonSealed_withStop {q b C : ℝ} (hq : 0<q) {a : CircleWord} (ha : a.ordered)
    {P : Measure PCode} {F : Filtration ℝ≥0 (inferInstance : MeasurableSpace PCode)}
    {X : PCode → Radial} {B : ℝ≥0 → PCode → ℝ}
    (hs : RadialSDE q (b/Real.sqrt q) a P F X B) (hLaw : P.map X=radial q (b/Real.sqrt q) a)
    (hc : ∀ ω,Continuous (X ω).W ∧ ∀ i,Continuous ((X ω).V i)) (hBc : ∀ ω,Continuous (B · ω))
    {J' : DiskTest → PCode → ℝ} (hJ'm : ∀ φ,Measurable (J' φ))
    (hJ' : ∀ φ,TendstoInMeasure P (predSum (stoppedProcess B (Radial.life ∘ X)) (diskIntegrand a.data.length X φ)) atTop (J' φ))
    (hG : (P.prod gam).map (diskGaussField a.data.length X (Radial.life ∘ X) J')=gffLaw dWin (fun _ => 0))
    (hEval : ∀ᵐ p ∂(P.prod gam),∀ n,diskGaussField a.data.length X (Radial.life ∘ X) J' p (diskGen n)=
      diskGaussValues a.data.length X (Radial.life ∘ X) J' p n) :
    let Q := diskGaussJoint a q C P X (Radial.life ∘ X) J'
    ∃ (M : Radial × ℝ≥0 → DiskField) (J : DiskTest → Radial × ℝ≥0 → ℝ),Measurable M ∧
      (∀ φ,Measurable (J φ)) ∧
      (∀ (T : PCode → ℝ≥0),IsStoppingTime (filt (hullFilt F P) P) (fun ω => (T ω:WithTop ℝ≥0)) →
        ∀ φ,TendstoInMeasure P (predSum (stoppedProcess B (fun ω => min (T ω:ℝ≥0∞) (X ω).life))
          (diskIntegrand a.data.length X φ)) atTop (fun ω => J φ (X ω,T ω)) ∧
        (∀ᵐ ω ∂P.restrict {ω | (T ω:ℝ≥0∞)<(X ω).life},M (X ω,T ω) φ=-J φ (X ω,T ω)+against (a.harmonic q C) φ)) ∧
      (∀ᵐ r ∂radial q (b/Real.sqrt q) a,
        r.sealedMeans a q b C (fun t => M (r,t))) ∧
      ∀ τ : Radial → ℝ≥0,RecordStop (radial q (b/Real.sqrt q) a) Radial.past τ →
        let ν := Q.restrict {p | (τ p.1:ℝ≥0∞)<p.1.life}
        let H := fun p : DiskPair => p.1.record a (τ p.1)
        let M' := fun p : DiskPair => M (p.1,τ p.1)
        GreenGiven ν (readSigma ν H) Prod.snd M' (fun p : DiskPair => p.1.residual (τ p.1)) ∧
          FieldMartAt ν (fun t p => p.1.innovation a q b t) (fun p => (τ p.1:ℝ≥0∞))
            (fun p => p.1.poisson) (a.harmonic q C) (fun p => p.1.residual (τ p.1)) M' := by
  letI : IsProbabilityMeasure P := hs.1
  let G := hullFilt F P
  have hsG : RadialSDE q (b/Real.sqrt q) a P G X B := by
    refine ⟨hs.1,hs.2.1,filteredBrownian_hull hs.2.2.1,?_,hs.2.2.2.2⟩
    exact fun t => (hs.2.2.2.1 t).mono (le_hullFilt F P t) le_rfl
  obtain ⟨J,M,hJm,hMm,hAll,hWeak,hStop⟩ := exists_diskSimultMean_weak hq ha hsG hLaw hc hBc hJ'm hJ' hEval
  let A (p : Radial × ℝ≥0) := M p+regular dWin (a.harmonic q C)
  have hW := ae_radial_of_experiment (P := P) hs.2.1 hc (p := fun r => ∀ φ : DiskTest,
    ContinuousOn (fun t => M (r,t) φ) {t : ℝ≥0 | (t:ℝ≥0∞)<r.life}) hWeak
  rw [hLaw] at hW
  have hValid := ae_radial_valid_all (μ := b/Real.sqrt q) hq ha
  have hCont := ae_radial_of_experiment (P := P) hs.2.1 hc (p := fun r => Continuous r.W) (ae_of_all _ fun ω => (hc ω).1)
  rw [hLaw] at hCont
  have hLim (φ : DiskTest) (t : ℝ≥0) := disk_common_mean_limit hq ha hsG hLaw hc
    (σ := fun _ => t) measurable_const hMm
    (fun ψ => (hStop (fun _ => t) (isStoppingTime_const _ t) ψ).1)
    (fun ψ => (hStop (fun _ => t) (isStoppingTime_const _ t) ψ).2) φ
  have hH := disk_ae_harmonic_of_common (C := C) (hValid.mono fun _ hr => hr.1) hCont hW hLim
  have hS := ae_diskMean_sealed hq ha hsG hLaw hc hBc hWeak hStop
  have hS' := ae_radial_of_experiment (P := P) hs.2.1 hc (p := fun r => ∀ s t : ℝ≥0,s<t → (t:ℝ≥0∞)<r.life →
      ∀ φ : DiskTest,tsupport φ⊆r.residual s\r.dom s → M (r,s) φ=M (r,t) φ) hS
  rw [hLaw] at hS'
  have hH' := ae_of_ae_map hs.2.1.aemeasurable (hLaw.symm ▸ hH)
  have hV' := ae_of_ae_map hs.2.1.aemeasurable (hLaw.symm ▸ hValid)
  have hBump (m k : ℕ) (i : ℚ×ℚ×ℚ) := ae_diskCommon_bump (C := C) hq ha hs hLaw hc hStop (dyad m k) i
  have hProfile := ae_disk_survivor_of_bumps (A := A) hc (hV'.mono fun _ h => h.1)
    (hWeak.mono fun ω hw φ => (hw φ).add continuousOn_const) hH' hBump
  have hP := ae_radial_of_experiment (P := P) hs.2.1 hc (p := fun r => ∀ t : ℝ≥0,(t:ℝ≥0∞)<r.life →
    Represents (A (r,t)) (r.dom t) (r.survivorMean a q b C t)) hProfile
  rw [hLaw] at hP
  refine ⟨A,J,(IGBlueprint.Lib.N25_2.measurable_add_fld _).comp hMm,hJm,?_,?_,?_⟩
  · intro T hT φ
    refine ⟨(hStop T hT φ).1,?_⟩
    filter_upwards [(hStop T hT φ).2] with ω hω
    change M (X ω,T ω) φ+_ = _
    rw [hω]
    exact congrArg (fun v : ℝ => -J φ (X ω,T ω)+v) (IGBlueprint.Lib.N25_2.regular_apply (locallyIntegrable_diskHarmonic a q C) φ)
  · filter_upwards [hP,hH,hS'] with r hp hh hseal
    intro t ht
    refine ⟨hp t ht,hh t ht,?_⟩
    intro s hst φ hφ
    change M (r,s) φ+_ = M (r,t) φ+_
    rw [hseal s t hst ht φ hφ]
  · exact diskGaussJoint_recordStop_of_common hq ha hs hLaw hc hBc hJ'm hJ' hG hEval hMm hStop

/-- Common sealed and stopped-law version. -/
theorem exists_diskCommonSealed {q b C : ℝ} (hq : 0<q) {a : CircleWord} (ha : a.ordered)
    {P : Measure PCode} {F : Filtration ℝ≥0 (inferInstance : MeasurableSpace PCode)}
    {X : PCode → Radial} {B : ℝ≥0 → PCode → ℝ}
    (hs : RadialSDE q (b/Real.sqrt q) a P F X B) (hLaw : P.map X=radial q (b/Real.sqrt q) a)
    (hc : ∀ ω,Continuous (X ω).W ∧ ∀ i,Continuous ((X ω).V i)) (hBc : ∀ ω,Continuous (B · ω))
    {J' : DiskTest → PCode → ℝ} (hJ'm : ∀ φ,Measurable (J' φ))
    (hJ' : ∀ φ,TendstoInMeasure P (predSum (stoppedProcess B (Radial.life ∘ X)) (diskIntegrand a.data.length X φ)) atTop (J' φ))
    (hG : (P.prod gam).map (diskGaussField a.data.length X (Radial.life ∘ X) J')=gffLaw dWin (fun _ => 0))
    (hEval : ∀ᵐ p ∂(P.prod gam),∀ n,diskGaussField a.data.length X (Radial.life ∘ X) J' p (diskGen n)=
      diskGaussValues a.data.length X (Radial.life ∘ X) J' p n) :
    let Q := diskGaussJoint a q C P X (Radial.life ∘ X) J'
    ∃ M : Radial × ℝ≥0 → DiskField,Measurable M ∧
      (∀ᵐ r ∂radial q (b/Real.sqrt q) a,
        r.sealedMeans a q b C (fun t => M (r,t))) ∧
      ∀ τ : Radial → ℝ≥0,RecordStop (radial q (b/Real.sqrt q) a) Radial.past τ →
        let ν := Q.restrict {p | (τ p.1:ℝ≥0∞)<p.1.life}
        let H := fun p : DiskPair => p.1.record a (τ p.1)
        let M' := fun p : DiskPair => M (p.1,τ p.1)
        GreenGiven ν (readSigma ν H) Prod.snd M' (fun p : DiskPair => p.1.residual (τ p.1)) ∧
          FieldMartAt ν (fun t p => p.1.innovation a q b t) (fun p => (τ p.1:ℝ≥0∞))
            (fun p => p.1.poisson) (a.harmonic q C) (fun p => p.1.residual (τ p.1)) M' := by
  obtain ⟨M,J,hM,hJ,hStop,hSealed,hLaw'⟩ := exists_diskCommonSealed_withStop hq ha hs hLaw hc hBc hJ'm hJ' hG hEval
  exact ⟨M,hM,hSealed,hLaw'⟩

end IGBlueprint.Lib.N21_1Pair
