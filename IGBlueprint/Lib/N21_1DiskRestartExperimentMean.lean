import IGBlueprint.Lib.N21_1DiskRestartExperimentTest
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

/-- A fixed-realization mean equality on all countable new tests, and the
causal old tests used to read the actual rechart on the field. -/
theorem diskRestart_experiment_mean {Ω : Type} [mΩ : MeasurableSpace Ω] [StandardBorelSpace Ω]
    {P : Measure Ω} {F : Filtration ℝ≥0 mΩ} {X : Ω → Radial} {B : ℝ≥0 → Ω → ℝ}
    {q b C : ℝ} (hq : 0<q) {a : CircleWord} (ha : a.ordered)
    (hs : RadialSDE q (b/Real.sqrt q) a P F X B) (hLaw : P.map X=radial q (b/Real.sqrt q) a)
    (hc : ∀ ω,Continuous (X ω).W ∧ ∀ i,Continuous ((X ω).V i)) (hBc : ∀ ω,Continuous (B · ω))
    {J : DiskTest → Ω → ℝ} (hJm : ∀ φ,Measurable (J φ))
    (hJ : ∀ φ,TendstoInMeasure P (predSum (stoppedProcess B (Radial.life ∘ X)) (diskIntegrand a.data.length X φ)) atTop (J φ))
    (hEval : ∀ᵐ p ∂(P.prod gam),∀ n,diskGaussField a.data.length X (Radial.life ∘ X) J p (diskGen n)=diskGaussValues a.data.length X (Radial.life ∘ X) J p n)
    {T : Ω → ℝ≥0} (hT : IsStoppingTime (filt F P) (fun ω => (T ω:WithTop ℝ≥0)))
    {A : Ω → DiskField} (hAm : Measurable A)
    (hA : ∀ᵐ ω ∂P.restrict {ω | (T ω:ℝ≥0∞)<(X ω).life},Represents (A ω) ((X ω).dom (T ω)) ((X ω).survivorMean a q b C (T ω)))
    (hAstop : ∀ φ,∃ J₀ : Ω → ℝ,TendstoInMeasure P (predSum (stoppedProcess B (fun ω => min (T ω:ℝ≥0∞) (X ω).life))
      (diskIntegrand a.data.length X φ)) atTop J₀ ∧ (∀ᵐ ω ∂P.restrict {ω | (T ω:ℝ≥0∞)<(X ω).life},A ω φ=-J₀ ω+against (a.harmonic q C) φ))
    {K : DiskTest → ParamWord a.data.length×Radial → ℝ} (hKm : ∀ φ,Measurable (K φ))
    (hK : ∀ u : ParamWord a.data.length,(paramWord a.data.length u).ordered → ∀ φ : DiskTest,
      TendstoInMeasure (radial q (b/Real.sqrt q) (paramWord a.data.length u))
        (fun n r => diskPredRead (paramWord a.data.length u) q b Radial.life φ n (encodeRadial r)) atTop (fun r => K φ (u,r))) :
    let E := {ω | (T ω:ℝ≥0∞)<(X ω).life}
    let U (ω : Ω) := readParamWord a.data.length ((X ω).atCut a (T ω))
    let R (ω : Ω) := (X ω).rest (T ω)
    ∃ ψ : ℕ → Ω → DiskTest,(∀ n z,Measurable (fun ω => ψ n ω z)) ∧
      (∀ᵐ ω ∂P.restrict E,∀ n,
        (∀ h : DiskField,(X ω).rechart (a.strength q) (chi q) b (T ω) h (diskGen n)=h (ψ n ω)+
          (regular dWin (((X ω).atCut a (T ω)).harmonic q C)) (diskGen n)-A ω (ψ n ω)) ∧
        (X ω).rechart (a.strength q) (chi q) b (T ω) (diskMeanFromTests J ω+regular dWin (a.harmonic q C)) (diskGen n)=
          -K (diskGen n) (U ω,R ω)+(regular dWin (((X ω).atCut a (T ω)).harmonic q C)) (diskGen n)) := by
  letI : IsProbabilityMeasure P := hs.1
  let N := a.data.length
  let E : Set Ω := {ω | (T ω:ℝ≥0∞)<(X ω).life}
  let R (ω : Ω) := (X ω).rest (T ω)
  let U (ω : Ω) := readParamWord N ((X ω).atCut a (T ω))
  obtain ⟨J₀,hJ₀m,hJ₀,hM₀,hFixed⟩ := exists_diskRestart_fixedTail hq ha hs hLaw hc hBc hJm hJ hEval hT
  have hAeq : ∀ᵐ ω ∂P.restrict E,A ω=diskMeanFromTests J₀ ω+regular dWin (a.harmonic q C) := by
    have hGen (n : ℕ) : ∀ᵐ ω ∂P.restrict E,A ω (diskGen n)=(diskMeanFromTests J₀ ω+regular dWin (a.harmonic q C)) (diskGen n) := by
      obtain ⟨I,hI,hAI⟩ := hAstop (diskGen n)
      have hEq := tendstoInMeasure_ae_unique hI (hJ₀ (diskGen n))
      filter_upwards [hAI,ae_restrict_of_ae hEq,ae_restrict_of_ae (hM₀ (diskGen n))] with ω h₁ h₂ h₃
      rw [h₁,h₂,ContinuousLinearMap.add_apply,h₃,IGBlueprint.Lib.N25_2.regular_apply (locallyIntegrable_diskHarmonic a q C)]
      rfl
    filter_upwards [ae_all_iff.2 hGen] with ω hω
    have he : diskGenValues (A ω)=diskGenValues (diskMeanFromTests J₀ ω+regular dWin (a.harmonic q C)) := funext hω
    have hh := congrArg (pairJInv dWin ∘ diskGenLift) he
    simpa only [Function.comp_apply,diskGenLift_eval,pairJInv_pairJ] using hh
  have hTest (n : ℕ) := exists_diskRestart_experiment_test (C := C) (D := fun ω => diskMeanFromTests J₀ ω-diskMeanFromTests J ω)
    hq ha hs hLaw hc hBc hT hFixed (diskGen n) (hKm (diskGen n)) (fun u hu => hK u hu (diskGen n))
  choose ψ hψ hψRead hψLim using hTest
  refine ⟨ψ,fun n z => (hψ n z).mono hT.measurableSpace_le le_rfl,?_⟩
  filter_upwards [ae_all_iff.2 hψLim,hA,hAeq] with ω htail hrep hAω n
  obtain ⟨hSupp,hRe,hShift⟩ := hψRead n ω
  have hrep' := hrep (ψ n ω) hSupp
  have hcut : (regular dWin (((X ω).atCut a (T ω)).harmonic q C)) (diskGen n)=against (((X ω).atCut a (T ω)).harmonic q C) (diskGen n) :=
    IGBlueprint.Lib.N25_2.regular_apply (locallyIntegrable_diskHarmonic _ q C) _
  have hShift' : A ω (ψ n ω)+against (diskRechartShift (X ω) a q b (T ω)) (diskGen n)=
      (regular dWin (((X ω).atCut a (T ω)).harmonic q C)) (diskGen n) := by
    rw [hrep',hcut];exact hShift
  refine ⟨fun h => by rw [hRe];linarith,?_⟩
  rw [hRe]
  have hTail := htail n
  change diskMeanFromTests J₀ ω (ψ n ω)-diskMeanFromTests J ω (ψ n ω)=K (diskGen n) (U ω,R ω) at hTail
  rw [hAω] at hShift'
  change diskMeanFromTests J₀ ω (ψ n ω)+(regular dWin (a.harmonic q C)) (ψ n ω)+_ = _ at hShift'
  change diskMeanFromTests J ω (ψ n ω)+(regular dWin (a.harmonic q C)) (ψ n ω)+_ = _
  linarith

end IGBlueprint.Lib.N21_1Pair
