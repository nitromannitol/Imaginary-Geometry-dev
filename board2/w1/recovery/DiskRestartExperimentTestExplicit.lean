import IGBlueprint.Lib.N21_1DiskRestartObservations
import IGBlueprint.Lib.N21_1DiskRestartMeanAt
import IGBlueprint.Lib.N21_1DiskRestartFixedTail
import IGBlueprint.Lib.N21_1DiskRestartParamConv
import IGBlueprint.Lib.N21_1DiskRestartParamFiber
import IGBlueprint.Lib.N21_1DiskCommonSealed

set_option autoImplicit false
set_option maxHeartbeats 2000000
noncomputable section

open Set Filter Topology MeasureTheory ProbabilityTheory InteractingSLE
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N21_1Pair
open IGBlueprint.Lib.RMk (Rec)
open IGBlueprint.Lib.N2_2Ito IGBlueprint.Lib.N2_2Avg
open IGBlueprint.Lib.N2_2Noise (gam)
open IGBlueprint.Lib.N2_2Integrand (filt)
open InteractingSLE.Sec2.Restart
open QuantumZipper.StrongMarkov
open LQGMetric

theorem exists_diskRestart_experiment_test {Ω : Type} [mΩ : MeasurableSpace Ω] [StandardBorelSpace Ω]
    {P : Measure Ω} {F : Filtration ℝ≥0 mΩ} {X : Ω → Radial} {B : ℝ≥0 → Ω → ℝ}
    {q b C : ℝ} (hq : 0<q) {a : CircleWord} (ha : a.ordered)
    (hs : RadialSDE q (b/Real.sqrt q) a P F X B) (hLaw : P.map X=radial q (b/Real.sqrt q) a)
    (hc : ∀ ω,Continuous (X ω).W ∧ ∀ i,Continuous ((X ω).V i)) (hBc : ∀ ω,Continuous (B · ω))
    {T : Ω → ℝ≥0} (hT : IsStoppingTime (filt F P) (fun ω => (T ω:WithTop ℝ≥0)))
    {D : Ω → DiskField} (hFixed : ∀ φ,TendstoInMeasure P
      (diskRestartTail a.data.length X (stoppedProcess B (Radial.life ∘ X)) T (fun _ => φ)) atTop (fun ω => D ω φ))
    (φ : DiskTest) {K : ParamWord a.data.length×Radial → ℝ} (hKm : Measurable K)
    (hK : ∀ u : ParamWord a.data.length,(paramWord a.data.length u).ordered →
      TendstoInMeasure (radial q (b/Real.sqrt q) (paramWord a.data.length u))
        (fun n r => diskPredRead (paramWord a.data.length u) q b Radial.life φ n (encodeRadial r)) atTop (fun r => K (u,r))) :
    ∃ ψ : Ω → DiskTest,(∀ z,Measurable[hT.measurableSpace] (fun ω => ψ ω z)) ∧
      (∀ ω,tsupport (ψ ω)⊆(X ω).dom (T ω) ∧
        (∀ h : DiskField,(X ω).rechart (a.strength q) (chi q) b (T ω) h φ=h (ψ ω)+against (diskRechartShift (X ω) a q b (T ω)) φ) ∧
        against ((X ω).survivorMean a q b C (T ω)) (ψ ω)+against (diskRechartShift (X ω) a q b (T ω)) φ=against (((X ω).atCut a (T ω)).harmonic q C) φ) ∧
      ∀ᵐ ω ∂P.restrict {ω | (T ω:ℝ≥0∞)<(X ω).life},D ω (ψ ω)=K (readParamWord a.data.length ((X ω).atCut a (T ω)),(X ω).rest (T ω)) := by
  letI : IsProbabilityMeasure P := hs.1
  let N := a.data.length
  let E : Set Ω := {ω | (T ω:ℝ≥0∞)<(X ω).life}
  let H (ω : Ω) := (X ω).record a (T ω)
  let R (ω : Ω) := (X ω).rest (T ω)
  let U (ω : Ω) := readParamWord N (H ω).2.2
  obtain ⟨hE,hH,hR,hGiven,hWord⟩ := diskRestart_observations (P := P) (F := F) (X := X) (B := B) (a := a) (T := T) hq hs hc hBc hT
  have hUm : Measurable U := (measurable_readParamWord N).comp hH.snd.snd
  let G := filt F P
  have had : Adapted G (fun t ω => (X ω).past t) := fun t => (hs.2.2.2.1 t).mono (Ito.le_usualAugmentation F P t) le_rfl
  have hInt (ω : Ω) (φ : DiskTest) := (isIntegrand_radial hq ha hs hLaw hc φ).memLp ω
  have hEnergy (ω : Ω) (φ : DiskTest) := (isIntegrand_radial hq ha hs hLaw hc φ).bound ω
  have hLife : IsStoppingTime G (Radial.life ∘ X) := fun t => Ito.le_usualAugmentation F P t _ (isStoppingTime_radial_life hs.2.2.2.1 t)
  have hY := isSqMart_radial_stopped hs hBc hLife
  have hτ := IGBlueprint.Lib.OneUnique.measurable_life.comp hs.2.1
  have hYc := MathFin.continuous_stoppedProcess hBc (Radial.life ∘ X)
  have hCertAE : ∀ᵐ ω ∂P,radialValidityEvent N (X ω) := ae_of_ae_map (p := radialValidityEvent N) hs.2.1.aemeasurable (hLaw.symm ▸ ae_radialValidityEvent hq ha)
  have hCertm : MeasurableSet {ω | radialValidityEvent N (X ω)} := measurableSet_setOfPred.2 ((measurable_radialValidityEvent N).comp hs.2.1)
  have hCert : MeasurableSet[G 0] {ω | radialValidityEvent N (X ω)} := by
    simpa only [compl_compl] using (Ito.measurableSet_usualAugmentation_of_null (𝓕 := F) hCertm.compl (ae_iff.1 hCertAE) 0).compl
  have hRest : ∀ᵐ ω ∂P.restrict E,radialValidityEvent N (R ω) := ae_restart_validity (P := P.restrict E) (H := H) (R := R) hq hGiven hWord
  have hAll : ∀ᵐ ω ∂P,ω∈E → radialValidityEvent N (X ω) ∧ radialValidityEvent N (R ω) ∧ (X ω).solves q (b/Real.sqrt q) a (B · ω) := by
    refine (ae_restrict_iff' (μ := P) (p := fun ω => radialValidityEvent N (X ω) ∧ radialValidityEvent N (R ω) ∧ (X ω).solves q (b/Real.sqrt q) a (B · ω)) hE).1 ?_
    filter_upwards [ae_restrict_of_ae hCertAE,hRest,ae_restrict_of_ae hs.2.2.2.2] with ω h₁ h₂ h₃
    exact ⟨h₁,h₂,h₃⟩
  obtain ⟨S,hSm,hS0,hS⟩ := exists_null_exception hAll
  have hS' : MeasurableSet[G 0] Sᶜ := (Ito.measurableSet_usualAugmentation_of_null (𝓕 := F) hSm hS0 0).compl
  have hSa : ∀ᵐ ω ∂P,ω∈Sᶜ := ae_iff.2 (by simpa using hS0)
  let f (n : ℕ) (p : ParamWord N×Radial) := diskPredRead (paramWord N p.1) q b Radial.life φ n (encodeRadial p.2)
  have hfm (n : ℕ) : Measurable (f n) := (measurable_paramDiskPredReadAt (N := N) q b φ n).comp
    ((measurable_fst.prodMk (measurable_encodeRadial.comp measurable_snd)).prodMk (IGBlueprint.Lib.OneUnique.measurable_life.comp measurable_snd))
  have hConv : TendstoInMeasure (P.restrict E) (fun n ω => f n (U ω,R ω)) atTop (fun ω => K (U ω,R ω)) :=
    diskRestart_paramConv (P := P.restrict E) (H := H) (R := R) hGiven hWord (f := f) (g := K) hfm hKm hK
  have hRead (n : ℕ) (ω : Ω) : f n (U ω,R ω)=diskPredRead ((X ω).atCut a (T ω)) q b Radial.life φ n (encodeRadial (R ω)) := by
    have he : paramWord N (U ω)=(X ω).atCut a (T ω) := paramWord_read N (cutWord_length (X ω) a (T ω))
    change diskPredRead (paramWord N (U ω)) q b Radial.life φ n (encodeRadial (R ω))=_
    exact congrArg (fun c => diskPredRead c q b Radial.life φ n (encodeRadial (R ω))) he
  have hResult := ae_diskRestart_meanAt (P := P) (X := X) (B := B) (F := G) (T := T) (C := C) (R := D)
    (f := fun k ω => f k (U ω,R ω)) (L := fun ω => K (U ω,R ω)) hq a had hc hCert hY hτ hYc hT hInt hEnergy hS' hSa
    (fun ω hw hLive => hS ω hw hLive) hFixed φ (fun k => (hfm k).comp (hUm.prodMk hR))
    (fun k ω _ _ => hRead k ω) hConv
  exact hResult

end IGBlueprint.Lib.N21_1Pair
