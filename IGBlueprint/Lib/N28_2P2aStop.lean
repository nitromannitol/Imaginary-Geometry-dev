import IGBlueprint.Lib.N4_6RestartFamily
import IGBlueprint.Lib.N43_1FinCnd
import IGBlueprint.Lib.N42_1FinCore
import IGBlueprint.Lib.N4_1Loc

/-!
# Node 28.2, piece P2a: a strand cut at the first return after a time

`Cut q N S a`: the capped first return `landingStopN a q N` is a positive time before the lifetime, and the stage
stopped there lies in `S`. `restart_product`: if the word at the cut is the word of the strand, then the lifted future
with its field has the paired law and is independent of the stopped stage.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped Real NNReal ENNReal

namespace IGBlueprint.Lib.N28_2P2a

open IGBlueprint InteractingSLE IGBlueprint.Lib.N4_6 IGBlueprint.Lib.N2_3KK IGBlueprint.Lib.N2_3
open IGBlueprint.Lib.N4_6RestartGen IGBlueprint.Lib.N4_6RestartActual IGBlueprint.Lib.N4_6Gen
open IGBlueprint.Lib.N4_6LandingStop IGBlueprint.Lib.N4_6TipClass
open Sec2.Assembly Exist.Param12 Sec7

/-- The capped first return after `q` is a positive time before the end, and the stopped stage lies in `S`. -/
def Cut (q N : ℝ≥0) (S : Set Stage) (a : Stage) : Prop :=
  0 < landingStopN a q N ∧ (landingStopN a q N : ℝ≥0∞) < a.life ∧ RootData.stopped a (landingStopN a q N) ∈ S

/-- An event of the past and an event with a constant conditional probability are independent. -/
theorem kernel_product {Ω V : Type} {M : MeasurableSpace Ω} [mΩ : MeasurableSpace Ω] [StandardBorelSpace Ω]
    [MeasurableSpace V] {P : Measure Ω} [IsProbabilityMeasure P] (hM : M ≤ mΩ) {S : Set Ω}
    (hS : MeasurableSet[M] S) {Y : Ω → V} (hY : Measurable Y) {ν : Measure V} [IsProbabilityMeasure ν]
    (h : ∀ᵐ ω ∂P, ω ∈ S → (condExpKernel P M ω).map Y = ν) {D : Set V} (hD : MeasurableSet D) :
    P (S ∩ Y ⁻¹' D) = P S * ν D := by
  have hYD := hY hD
  have h1 := condExpKernel_ae_eq_condExp (μ := P) hM hYD
  have h2 : Integrable ((Y ⁻¹' D).indicator fun _ => (1 : ℝ)) P := (integrable_const 1).indicator hYD
  have h3 := setIntegral_condExp hM h2 hS
  have h4 : ∫ ω in S, (P[(Y ⁻¹' D).indicator fun _ => (1 : ℝ) | M]) ω ∂P = ∫ _ in S, ν.real D ∂P := by
    refine setIntegral_congr_ae (hM _ hS) ?_
    filter_upwards [h1, h] with ω a1 a2 a3
    rw [← a1, ← a2 a3, map_measureReal_apply hY hD]
  rw [h4, setIntegral_const, setIntegral_indicator hYD, setIntegral_const, smul_eq_mul, smul_eq_mul, mul_one] at h3
  rw [← ENNReal.toReal_eq_toReal_iff' (measure_ne_top _ _) (ENNReal.mul_ne_top (measure_ne_top _ _)
    (measure_ne_top _ _)), ENNReal.toReal_mul]
  exact h3.symm

/-- **The future after the first return after `q` is independent of the stopped stage.** -/
theorem restart_product {k : ℝ} (hk : 0 < k) {w : Word} (hw : w.ordered) (q N : ℝ≥0) {S : Set Stage}
    (hS : ∀ ν : Measure Stage, (∀ᵐ a ∂ν, Continuous a.η) → NullMeasurableSet S ν) {D : Set (Curve × HField)}
    (hD : MeasurableSet D) {Z Z₀ : Set (Stage × HField)} (hZ : NullMeasurableSet Z (coupled k w))
    (hZ₀ : NullMeasurableSet Z₀ (coupled k w)) (h0 : ∀ᵐ p ∂coupled k w, p ∈ Z₀ ↔ Cut q N S p.1)
    (h1 : ∀ᵐ p ∂coupled k w, p ∈ Z ↔ Cut q N S p.1 ∧
      (p.1.liftedFuture (landingStopN p.1 q N), p.1.active k p.2 (landingStopN p.1 q N)) ∈ D)
    (h2 : ∀ (a : Stage) (B : ℝ≥0 → ℝ), a.generated → IsIntegratedSLEPath k w.xL w.xR w.ρL w.ρR a.W
      (fun i => a.toDrive.left w i) (fun j => a.toDrive.right w j) B a.life →
      Cut q N S a → a.reword w (landingStopN a q N) = w) :
    coupled k w Z = coupled k w Z₀ * paired k w D := by
  have hpr := N4_1.isProbabilityMeasure_paired hk hw
  obtain ⟨ν,hpc⟩ := exists_canonCond (ρL := w.ρL) (ρR := w.ρR) hk hw
  let ϖ : Measure (XCode w.left.length w.right.length × LQGMetric.DistOn upperHalfPlaneOpens) := ν
  have : IsProbabilityMeasure ϖ := by unfold ϖ; infer_instance
  let P := liftμ.{0} ϖ
  let Ω := ULift.{0} (XCode w.left.length w.right.length) × LQGMetric.DistOn upperHalfPlaneOpens
  have : StandardBorelSpace Ω := standardBorel_lift _ _
  have : IsProbabilityMeasure P := by unfold P liftμ; infer_instance
  let W (t : ℝ≥0) (p : Ω) := Wl t p.1
  let VL (i : Fin w.left.length) (t : ℝ≥0) (p : Ω) := cvL p.1.down i t
  let VR (j : Fin w.right.length) (t : ℝ≥0) (p : Ω) := cvR p.1.down j t
  let B (t : ℝ≥0) (p : Ω) := cb p.1.down t
  let ζ (p : Ω) := cζ p.1.down
  let A : Ω → Stage := stageOfC w W VL VR ζ
  let h : Ω → HField := fun p => p.2
  have hC := isOptionalHullCoupling_canon hk hpc
  have hX : IsMeasurableKilledDriving W VL VR ζ :=
    InteractingSLE.Coupling.IsIntegratedSLEEvolution.isMeasurableKilledDriving hC.1
  let c : Ω → Stage × HField := fun ω => (A ω, h ω)
  have hAm : Measurable A := measurable_stageOfC hC
  have hcm : Measurable c := hAm.prodMk hC.2.1
  have hcl : P.map c = coupled k w := by
    have h1 := isCoupledLaw_of_coupling hk hw hC
    exact N2_3.isCoupledLaw_unique hk hw h1 (Classical.epsilon_spec ⟨_, h1⟩)
  let T : Ω → ℝ≥0 := fun ω => landingStopN (A ω) q N
  have hT : IsStoppingTime (drivingFiltration P hX) fun ω => (T ω : WithTop ℝ≥0) :=
    isStoppingTime_landingStopN hk hw hC hX q N
  have hGen := ae_stageOfC_gen hk hw hC
  have hGood := ae_good_stageOfC hk hC
  obtain ⟨R, hR⟩ := restart_identified_at hk hw hC hX T hT
  -- the stopped stage is known at the stop
  have hX' := isMeasurableKilledDriving_of (w := w) (N2_3.measurable_toDrive.comp hAm)
  have hf : drivingFiltration P hX = drivingFiltration P hX' := by
    refine Exist.drivingFiltration_congr_ae hX hX' ?_
    filter_upwards [hGood] with ω hω
    exact ⟨rfl, fun t ht => hω.2.2 t ht⟩
  have hT' : IsStoppingTime (drivingFiltration P hX') fun ω => (T ω : WithTop ℝ≥0) := by rw [← hf]; exact hT
  let b : Ω → Stage := N37_3.readStage w A fun ω => (T ω : WithTop ℝ≥0)
  have hbm : Measurable[hT.measurableSpace] b := by
    rw [Exist.measurableSpace_congr hf hT hT']
    exact N37_3.measurable_readStage hT'
  have hbM : Measurable b := hbm.mono R.le le_rfl
  have hbe : ∀ᵐ ω ∂P, (T ω : ℝ≥0∞) < ζ ω → b ω = RootData.stopped (A ω) (T ω) := by
    filter_upwards [hGood, hGen] with ω h3 h4 h5
    exact N37_3.readStage_eq (w := w) (X := A) (τ := fun ω => (T ω : WithTop ℝ≥0)) h5 h3.1 (generated_of_mem h4)
      h4.1.2.1
  obtain ⟨S', hS'm, hS'e⟩ := hS (P.map b) ((ae_map_iff hbM.aemeasurable PathMeasurable.measurableSet_cont).2
    (Eventually.of_forall fun ω => StageLaw.continuous_creg _))
  have hS'e' : ∀ᵐ ω ∂P, b ω ∈ S ↔ b ω ∈ S' := by
    filter_upwards [ae_of_ae_map hbM.aemeasurable hS'e] with ω h3
    exact iff_of_eq h3
  -- the event of the past
  have hTm : Measurable[hT.measurableSpace] T := by
    exact N37_3.measurable_untopD_stop hT
  let F : Set Ω := {ω | 0 < T ω} ∩ {ω | (T ω : ℝ≥0∞) < ζ ω} ∩ b ⁻¹' S'
  have hF : MeasurableSet[hT.measurableSpace] F :=
    ((hTm measurableSet_Ioi).inter (measurableSet_lt_life (P := P) hX hT)).inter (hbm hS'm)
  have hFe : ∀ᵐ ω ∂P, ω ∈ F ↔ Cut q N S (A ω) := by
    filter_upwards [hbe, hS'e'] with ω h3 h4
    constructor
    · rintro ⟨⟨h5, h6⟩, h7⟩
      exact ⟨h5, h6, h3 h6 ▸ h4.2 h7⟩
    · rintro ⟨h5, h6, h7⟩
      exact ⟨⟨h5, h6⟩, h4.1 ((h3 h6).symm ▸ h7)⟩
  have t0 := ae_of_ae_map hcm.aemeasurable (hcl.symm ▸ h0)
  have t1 := ae_of_ae_map hcm.aemeasurable (hcl.symm ▸ h1)
  have t2 : ∀ᵐ ω ∂P, Cut q N S (A ω) → (A ω).reword w (T ω) = w := by
    filter_upwards [hGood, hGen] with ω h3 h4 h5
    exact h2 (A ω) _ (generated_of_mem h4) h3.2.1 h5
  have key := kernel_product (P := P) R.le hF R.mY (ν := paired k w) (by
    filter_upwards [hFe, t2, hR, R.law] with ω a1 a2 a3 a4 a5
    obtain ⟨b1, b2, b3⟩ := a3 a5.1.1 a5.1.2
    have b4 : R.u ω = w := b2.trans (a2 (a1.1 a5))
    exact (a4 b1 (by rw [b4]; exact hw)).trans (congrArg (paired k) b4)) hD
  have e0 : coupled k w Z₀ = P F := by
    rw [← hcl, Measure.map_apply₀ hcm.aemeasurable (hcl.symm ▸ hZ₀)]
    refine measure_congr ?_
    filter_upwards [hFe, t0] with ω a1 a2
    exact propext (a2.trans a1.symm)
  have e1 : coupled k w Z = P (F ∩ R.Y ⁻¹' D) := by
    rw [← hcl, Measure.map_apply₀ hcm.aemeasurable (hcl.symm ▸ hZ)]
    refine measure_congr ?_
    filter_upwards [hFe, t1, hR] with ω a1 a2 a3
    refine propext (a2.trans ?_)
    constructor
    · rintro ⟨b1, b2⟩
      have b3 := a1.2 b1
      exact ⟨b3, by show R.Y ω ∈ D; rw [(a3 b3.1.1 b3.1.2).2.2]; exact b2⟩
    · rintro ⟨b3, b2⟩
      refine ⟨a1.1 b3, ?_⟩
      have b4 : R.Y ω ∈ D := b2
      rwa [(a3 b3.1.1 b3.1.2).2.2] at b4
  rw [e0, e1, key]

end IGBlueprint.Lib.N28_2P2a
