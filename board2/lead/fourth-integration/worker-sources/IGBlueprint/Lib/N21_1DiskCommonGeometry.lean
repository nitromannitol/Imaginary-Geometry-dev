import IGBlueprint.Lib.N21_1DiskCommonStop
import IGBlueprint.Lib.N21_1DiskSealed
import IGBlueprint.Lib.N21_1DiskWeakMean

set_option autoImplicit false
noncomputable section

open Set Filter Topology MeasureTheory ProbabilityTheory InteractingSLE LQGMetric
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N21_1Pair

open IGBlueprint.Lib.N2_2Noise (gam)
open IGBlueprint.Lib.N2_2Ito
open IGBlueprint.Lib.N2_2Integrand (filt)
open IGBlueprint.Lib.RMk (hullFilt le_hullFilt)

section CommonStop

variable {Ω : Type} [mΩ : MeasurableSpace Ω] {P : Measure Ω} {F : Filtration ℝ≥0 mΩ}
  {X : Ω → Radial} {q b C : ℝ} {a : CircleWord} {B : ℝ≥0 → Ω → ℝ}

/-- A common stopped mean version gives the completed-record identities. -/
theorem diskGaussJoint_recordStop_of_common (hq : 0<q) (ha : a.ordered)
    (hs : RadialSDE q (b/Real.sqrt q) a P F X B) (hLaw : P.map X=radial q (b/Real.sqrt q) a)
    (hc : ∀ ω,Continuous (X ω).W ∧ ∀ i,Continuous ((X ω).V i))
    (hBc : ∀ ω,Continuous (B · ω))
    {J' : DiskTest → Ω → ℝ} (hJ'm : ∀ φ,Measurable (J' φ))
    (hJ' : ∀ φ,TendstoInMeasure P (predSum (stoppedProcess B (fun ω => (X ω).life)) (diskIntegrand a.data.length X φ)) atTop (J' φ))
    (hG : (P.prod gam).map (diskGaussField a.data.length X (fun ω => (X ω).life) J')=gffLaw dWin (fun _ => 0))
    (hEval : ∀ᵐ p ∂(P.prod gam),∀ n,diskGaussField a.data.length X (fun ω => (X ω).life) J' p (diskGen n)=
      diskGaussValues a.data.length X (fun ω => (X ω).life) J' p n)
    {J : DiskTest → Radial × ℝ≥0 → ℝ} {M : Radial × ℝ≥0 → DiskField} (hMm : Measurable M)
    (hStop : ∀ (T : Ω → ℝ≥0),IsStoppingTime (filt (hullFilt F P) P) (fun ω => (T ω:WithTop ℝ≥0)) →
      ∀ φ,TendstoInMeasure P (predSum (stoppedProcess B (fun ω => min (T ω:ℝ≥0∞) (X ω).life))
        (diskIntegrand a.data.length X φ)) atTop (fun ω => J φ (X ω,T ω)) ∧
        (∀ᵐ ω ∂P.restrict {ω | (T ω:ℝ≥0∞)<(X ω).life},M (X ω,T ω) φ=-J φ (X ω,T ω))) :
    let Q := diskGaussJoint a q C P X (fun ω => (X ω).life) J'
    ∀ τ : Radial → ℝ≥0,RecordStop (radial q (b/Real.sqrt q) a) Radial.past τ →
        let ν := Q.restrict {p | (τ p.1:ℝ≥0∞)<p.1.life}
        let H := fun p : DiskPair => p.1.record a (τ p.1)
        let M' := fun p : DiskPair => M (p.1,τ p.1)+regular dWin (a.harmonic q C)
        GreenGiven ν (readSigma ν H) Prod.snd M' (fun p : DiskPair => p.1.residual (τ p.1)) ∧
          FieldMartAt ν (fun t p => p.1.innovation a q b t) (fun p => (τ p.1:ℝ≥0∞))
            (fun p => p.1.poisson) (a.harmonic q C) (fun p => p.1.residual (τ p.1)) M' := by
  letI : IsProbabilityMeasure P := hs.1
  let G := hullFilt F P
  have hsG : RadialSDE q (b/Real.sqrt q) a P G X B := by
    refine ⟨hs.1,hs.2.1,filteredBrownian_hull hs.2.2.1,?_,hs.2.2.2.2⟩
    exact fun t => (hs.2.2.2.1 t).mono (le_hullFilt F P t) le_rfl
  let M' (p : Radial × ℝ≥0) := M p+regular dWin (a.harmonic q C)
  intro Q₀ τ hτ
  let σ := hτ.1.mk τ
  have hσ : Measurable σ := hτ.1.measurable_mk
  have hτσ : τ=ᵐ[radial q (b/Real.sqrt q) a] σ := hτ.1.ae_eq_mk
  have hT : IsStoppingTime G (fun ω => (σ (X ω):WithTop ℝ≥0)) :=
    isStoppingTime_radial_record hs.2.1 hs.2.2.2.1 (hLaw.symm ▸ hτ) hσ (hLaw.symm ▸ hτσ)
  have hTG : IsStoppingTime (filt G P) (fun ω => (σ (X ω):WithTop ℝ≥0)) :=
    fun t => Ito.le_usualAugmentation G P t _ (hT t)
  have hS := hStop (σ ∘ X) hTG
  obtain ⟨hGreen,hMart⟩ := diskGaussJoint_common_at (C := C) hq ha hsG hLaw hc hBc hσ hTG hJ'm hJ' hG hEval hMm
    (fun φ => (hS φ).1) (fun φ => (hS φ).2)
  let Q := diskGaussJoint a q C P X (fun ω => (X ω).life) J'
  let S : Set DiskPair := {p | (σ p.1:ℝ≥0∞)<p.1.life}
  let S' : Set DiskPair := {p | (τ p.1:ℝ≥0∞)<p.1.life}
  let ν := Q.restrict S
  have hQfst := (diskGaussJoint_coupling a q b C hs.2.1 (IGBlueprint.Lib.OneUnique.measurable_life.comp hs.2.1) hJ'm hLaw hG).1
  have htQ : ∀ᵐ p ∂Q,τ p.1=σ p.1 := ae_of_ae_map measurable_fst.aemeasurable (hQfst.symm ▸ hτσ)
  have hSS : S=ᵐ[Q] S' := by
    filter_upwards [htQ] with p h
    change ((σ p.1:ℝ≥0∞)<p.1.life)=((τ p.1:ℝ≥0∞)<p.1.life)
    rw [h]
  have hν : Q.restrict S=Q.restrict S' := Measure.restrict_congr_set hSS
  have htν := ae_restrict_of_ae (s := S) htQ
  have hrec : (fun p : DiskPair => p.1.record a (τ p.1))=ᵐ[ν] fun p => p.1.record a (σ p.1) :=
    htν.mono fun p hp => by simp only [hp]
  have hMean : (fun p : DiskPair => M' (p.1,σ p.1))=ᵐ[ν] fun p => M' (p.1,τ p.1) :=
    htν.mono fun p hp => by simp only [hp]
  change GreenGiven (Q.restrict S') _ _ _ _ ∧ FieldMartAt (Q.restrict S') _ _ _ _ _ _
  rw [← hν]
  constructor
  · rw [disk_readSigma_congr hrec]
    have hM := disk_greenGiven_mean_congr hGreen hMean
    refine ⟨hM.1,hM.2.1,fun φ => (hM.2.2 φ).trans ?_⟩
    filter_upwards [htν] with p hp
    simp only [hp]
    rfl
  · refine ⟨fun φ => (hMart.1 φ).congr (fun n => ?_) ?_,fun φ ψ => ?_⟩
    · filter_upwards [htν] with p hp
      unfold predictableSum
      simp only [hp]
    · filter_upwards [htν] with p hp
      simp only [hp]
    · filter_upwards [htν,hMart.2 φ ψ] with p hp hh
      rw [hp]
      exact hh

end CommonStop

open IGBlueprint.Lib.RMk (hullFilt le_hullFilt)
open InteractingSLE.Sec2.Assembly (PCode)
open LQGMetric
open IGBlueprint.Lib.N2_2Noise (gam)
open IGBlueprint.Lib.N2_2Ito
open IGBlueprint.Lib.N2_2Integrand (filt)

/-- One common distribution mean has residual harmonicity, sealed freezing,
weak continuity and the stopped Green and field martingale laws. -/
theorem exists_diskCommonGeometry {q b C : ℝ} (hq : 0<q) {a : CircleWord} (ha : a.ordered)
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
        (∀ φ : DiskTest,ContinuousOn (fun t => M (r,t) φ) {t : ℝ≥0 | (t:ℝ≥0∞)<r.life}) ∧
        ∀ t : ℝ≥0,(t:ℝ≥0∞)<r.life → HarmonicDist (M (r,t)) (r.residual t) ∧
          ∀ s<t,∀ φ : DiskTest,tsupport φ⊆r.residual s\r.dom s → M (r,s) φ=M (r,t) φ) ∧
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
  refine ⟨A,(IGBlueprint.Lib.N25_2.measurable_add_fld _).comp hMm,?_,?_⟩
  · filter_upwards [hW,hH,hS'] with r hw hh hseal
    refine ⟨fun φ => (hw φ).add continuousOn_const,fun t ht => ⟨hh t ht,?_⟩⟩
    intro s hst φ hφ
    change M (r,s) φ+_ = M (r,t) φ+_
    rw [hseal s t hst ht φ hφ]
  · exact diskGaussJoint_recordStop_of_common hq ha hs hLaw hc hBc hJ'm hJ' hG hEval hMm hStop

end IGBlueprint.Lib.N21_1Pair
