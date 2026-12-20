import IGBlueprint.Lib.N21_1DiskRestartExperimentMean
import IGBlueprint.Lib.N21_1DiskRestartExperimentGiven
import IGBlueprint.Lib.N21_1DiskRestartTransfer

set_option autoImplicit false
set_option maxHeartbeats 2000000
noncomputable section

open Set Filter Topology MeasureTheory ProbabilityTheory InteractingSLE
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N21_1Pair
open IGBlueprint.Lib.RMk (hullFilt le_hullFilt given_congr)
open InteractingSLE.Sec2.Assembly (PCode)
open IGBlueprint.Lib.N2_2Ito
open IGBlueprint.Lib.N2_2Noise (gam)
open IGBlueprint.Lib.N2_2Integrand (filt)

/-- The completed record-stop continuation identity for the common mean
and the common Borel joint kernel. -/
theorem diskRestart_recordStop {P : Measure PCode} {F : Filtration ℝ≥0 (inferInstance : MeasurableSpace PCode)}
    {X : PCode → Radial} {B : ℝ≥0 → PCode → ℝ}
    {q b C : ℝ} (hq : 0<q) {a : CircleWord} (ha : a.ordered)
    (hs : RadialSDE q (b/Real.sqrt q) a P F X B) (hLaw : P.map X=radial q (b/Real.sqrt q) a)
    (hc : ∀ ω,Continuous (X ω).W ∧ ∀ i,Continuous ((X ω).V i)) (hBc : ∀ ω,Continuous (B · ω))
    {J : DiskTest → PCode → ℝ} (hJm : ∀ φ,Measurable (J φ))
    (hJ : ∀ φ,TendstoInMeasure P (predSum (stoppedProcess B (Radial.life ∘ X)) (diskIntegrand a.data.length X φ)) atTop (J φ))
    (hG : (P.prod gam).map (diskGaussField a.data.length X (Radial.life ∘ X) J)=gffLaw dWin (fun _ => 0))
    (hEval : ∀ᵐ p ∂(P.prod gam),∀ n,diskGaussField a.data.length X (Radial.life ∘ X) J p (diskGen n)=diskGaussValues a.data.length X (Radial.life ∘ X) J p n)
    {M : Radial×ℝ≥0 → DiskField} (hMm : Measurable M)
    (hSealed : ∀ᵐ r ∂radial q (b/Real.sqrt q) a,r.sealedMeans a q b C (fun t => M (r,t)))
    {J₀ : DiskTest → Radial×ℝ≥0 → ℝ}
    (hStop : ∀ (T : PCode → ℝ≥0),IsStoppingTime (filt (hullFilt F P) P) (fun ω => (T ω:WithTop ℝ≥0)) →
      ∀ φ,TendstoInMeasure P (predSum (stoppedProcess B (fun ω => min (T ω:ℝ≥0∞) (X ω).life)) (diskIntegrand a.data.length X φ)) atTop (fun ω => J₀ φ (X ω,T ω)) ∧
      (∀ᵐ ω ∂P.restrict {ω | (T ω:ℝ≥0∞)<(X ω).life},M (X ω,T ω) φ=-J₀ φ (X ω,T ω)+against (a.harmonic q C) φ))
    {K : DiskTest → ParamWord a.data.length×Radial → ℝ} (hKm : ∀ φ,Measurable (K φ))
    (hK : ∀ u : ParamWord a.data.length,(paramWord a.data.length u).ordered → ∀ φ : DiskTest,
      TendstoInMeasure (radial q (b/Real.sqrt q) (paramWord a.data.length u))
        (fun n r => diskPredRead (paramWord a.data.length u) q b Radial.life φ n (encodeRadial r)) atTop (fun r => K φ (u,r)))
    {L : CircleWord → Measure DiskPair} (hL : Measurable L) (hLp : ∀ c : CircleWord,c.ordered → IsProbabilityMeasure (L c))
    (hMix : ∀ c : CircleWord,c.ordered → ∀ hlen : c.data.length=a.data.length,
      L c=diskGaussJoint c q C (radial q (b/Real.sqrt q) c) id Radial.life (fun φ r => K φ (readParamWord a.data.length c,r)))
    {τ : Radial → ℝ≥0} (hτ : RecordStop (radial q (b/Real.sqrt q) a) Radial.past τ) :
    let Q := diskGaussJoint a q C P X (Radial.life ∘ X) J
    Given (Q.restrict {p | (τ p.1:ℝ≥0∞)<p.1.life}) (fun p : DiskPair => p.1.record a (τ p.1))
      (fun p : DiskPair => (p.1.rest (τ p.1),p.1.rechart (a.strength q) (chi q) b (τ p.1) p.2)) (fun z => L z.2.2) := by
  letI : IsProbabilityMeasure P := hs.1
  let G := hullFilt F P
  have hsG : RadialSDE q (b/Real.sqrt q) a P G X B :=
    ⟨hs.1,hs.2.1,filteredBrownian_hull hs.2.2.1,fun t => (hs.2.2.2.1 t).mono (le_hullFilt F P t) le_rfl,hs.2.2.2.2⟩
  let σ := hτ.1.mk τ
  have hσ := hτ.1.measurable_mk
  have hτσ : τ=ᵐ[radial q (b/Real.sqrt q) a] σ := hτ.1.ae_eq_mk
  let T := σ ∘ X
  have hT : IsStoppingTime G (fun ω => (T ω:WithTop ℝ≥0)) :=
    isStoppingTime_radial_record hs.2.1 hs.2.2.2.1 (hLaw.symm ▸ hτ) hσ (hLaw.symm ▸ hτσ)
  have hTG : IsStoppingTime (filt G P) (fun ω => (T ω:WithTop ℝ≥0)) := fun t => Ito.le_usualAugmentation G P t _ (hT t)
  let A (ω : PCode) := M (X ω,T ω)
  have hAm : Measurable A := hMm.comp (hs.2.1.prodMk (hσ.comp hs.2.1))
  let E : Set PCode := {ω | (T ω:ℝ≥0∞)<(X ω).life}
  have hE : MeasurableSet E := measurableSet_lt (measurable_coe_nnreal_ennreal.comp (hσ.comp hs.2.1)) (IGBlueprint.Lib.OneUnique.measurable_life.comp hs.2.1)
  have hA : ∀ᵐ ω ∂P.restrict E,Represents (A ω) ((X ω).dom (T ω)) ((X ω).survivorMean a q b C (T ω)) := by
    have hS := ae_of_ae_map hs.2.1.aemeasurable (hLaw.symm ▸ hSealed)
    filter_upwards [ae_restrict_of_ae (s := E) hS,ae_restrict_mem hE] with ω hω hLive
    exact (hω (T ω) hLive).1
  have hAstop (φ : DiskTest) : ∃ I : PCode → ℝ,TendstoInMeasure P (predSum (stoppedProcess B (fun ω => min (T ω:ℝ≥0∞) (X ω).life))
      (diskIntegrand a.data.length X φ)) atTop I ∧ (∀ᵐ ω ∂P.restrict E,A ω φ=-I ω+against (a.harmonic q C) φ) :=
    ⟨fun ω => J₀ φ (X ω,T ω),hStop T hTG φ⟩
  obtain ⟨ψ,hψ,hMean⟩ := diskRestart_experiment_mean hq ha hsG hLaw hc hBc hJm hJ hEval hTG hAm hA hAstop hKm hK
  obtain ⟨_,hH,hR,hGiven,hWord⟩ := diskRestart_observations hq hsG hc hBc hTG
  have hCert := ae_of_ae_map hs.2.1.aemeasurable (hLaw.symm ▸ ae_radialValidityEvent hq ha)
  have hGiven' := diskRestart_experiment_given hq hs.2.1 (hσ.comp hs.2.1) hc hJm hEval hCert hAm hψ hKm hK hL hLp hMix hH hR hGiven hWord hMean
  have h := diskRestart_given_transfer hs.2.1 hc hJm hσ hGiven'
  let Q := diskGaussJoint a q C P X (Radial.life ∘ X) J
  let S : Set DiskPair := {p | (σ p.1:ℝ≥0∞)<p.1.life}
  let S' : Set DiskPair := {p | (τ p.1:ℝ≥0∞)<p.1.life}
  have hQfst := (diskGaussJoint_coupling a q b C hs.2.1 (IGBlueprint.Lib.OneUnique.measurable_life.comp hs.2.1) hJm hLaw hG).1
  have htQ : ∀ᵐ p ∂Q,τ p.1=σ p.1 := ae_of_ae_map measurable_fst.aemeasurable (hQfst.symm ▸ hτσ)
  have hSS : S=ᵐ[Q] S' := by
    filter_upwards [htQ] with p hp
    change ((σ p.1:ℝ≥0∞)<p.1.life)=((τ p.1:ℝ≥0∞)<p.1.life)
    rw [hp]
  have hν : Q.restrict S=Q.restrict S' := Measure.restrict_congr_set hSS
  change Given (Q.restrict S') _ _ _
  rw [← hν]
  apply given_congr h
  · filter_upwards [ae_restrict_of_ae (s := S) htQ] with p hp
    simp only [hp]
    rfl
  · filter_upwards [ae_restrict_of_ae (s := S) htQ] with p hp
    simp only [hp]
    rfl

end IGBlueprint.Lib.N21_1Pair
