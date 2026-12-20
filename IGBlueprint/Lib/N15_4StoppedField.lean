import IGBlueprint.Couplings
import InteractingSLE.Spec.Restart.DomainMarkovLocKer
import InteractingSLE.Spec.Exist.StagedLawStep
import InteractingSLE.Spec.Sec7.Lemma725RefK2

set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option synthInstance.maxHeartbeats 400000
noncomputable section
open Set Filter Topology MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal

namespace IGBlueprint.Lib.N15_4

open IGBlueprint InteractingSLE InteractingSLE.LocalExt InteractingSLE.Sec7

/-- Given the actual stopped driving record, the field transported to the
centered hydrodynamic chart has the current word's GFF law. The chart in
the conditional law is fixed at the conditioned realization. -/
theorem stopped_chart_field {Ω : Type} {mΩ : MeasurableSpace Ω} [StandardBorelSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {k : ℝ} (hk : 0<k) {nL nR : ℕ}
    {xL : Fin nL → ℝ} {xR : Fin nR → ℝ} {ρL : Fin nL → ℝ} {ρR : Fin nR → ℝ}
    {F : Filtration ℝ≥0 mΩ} {W : ℝ≥0 → Ω → ℝ} {VL : Fin nL → ℝ≥0 → Ω → ℝ}
    {VR : Fin nR → ℝ≥0 → Ω → ℝ} {B : ℝ≥0 → Ω → ℝ} {ζ : Ω → ℝ≥0∞} {H₀ : Ω → HField}
    (hC : IsOptionalHullCoupling k xL xR ρL ρR P F W VL VR B ζ H₀)
    (hX : IsMeasurableKilledDriving W VL VR ζ) {T : Ω → ℝ≥0}
    (hT : IsStoppingTime (drivingFiltration P hX) fun ω => (T ω : WithTop ℝ≥0)) :
    ∃ K : Ω → DrivingHist nL nR, Measurable[hT.measurableSpace] K ∧
      (∀ᵐ ω ∂P, (T ω : ℝ≥0∞)<ζ ω →
        K ω = stoppedHistory (completedState W VL VR ζ) (fun ω => (T ω : WithTop ℝ≥0)) ω) ∧
      ∀ᵐ ω₀ ∂P, (T ω₀ : ℝ≥0∞)<ζ ω₀ →
        IsGFFWithBoundaryData (condExpKernel P hT.measurableSpace ω₀)
          (fun ω => restartField k (H₀ ω,K ω₀))
          (forceBoundaryData k ρL ρR (fun i => VL i (T ω₀) ω₀-W (T ω₀) ω₀)
            (fun j => VR j (T ω₀) ω₀-W (T ω₀) ω₀))
          (forceJumpSet (fun i => VL i (T ω₀) ω₀-W (T ω₀) ω₀)
            (fun j => VR j (T ω₀) ω₀-W (T ω₀) ω₀)) := by
  obtain ⟨K,hKm,hK⟩ := exists_measurable_stoppedHistory_version
    (κ := k) (xL := xL) (xR := xR) (ρL := ρL) (ρR := ρR) (B := B) hX hT
  have hKae : ∀ᵐ ω ∂P, (T ω : ℝ≥0∞)<ζ ω →
      K ω = stoppedHistory (completedState W VL VR ζ) (fun ω => (T ω : WithTop ℝ≥0)) ω :=
    hC.1.2.2.2.2.mono fun ω hp => hK ω hp
  have hG := Restart.DomainMarkov.ae_isZBGFFProcess_restartField hk hC hX hT hKm hKae
  have hle := hT.measurableSpace_le
  have hKt := Lemma725RefK2.ae_ae_condExpKernel_eq_self (P := P) hle hKm.fst
  have hKq (q : ℚ≥0) := Lemma725RefK2.ae_ae_condExpKernel_eq_self (P := P) hle
    ((measurable_pi_apply q).comp hKm.snd)
  have hKv : ∀ᵐ ω₀ ∂P, ∀ᵐ ω ∂condExpKernel P hT.measurableSpace ω₀, K ω = K ω₀ := by
    filter_upwards [hKt, ae_all_iff.mpr hKq] with ω₀ ht hq
    filter_upwards [ht, ae_all_iff.mpr hq] with ω ht hq
    exact Prod.ext ht (funext hq)
  have hm : Measurable fun ω => restartField k (H₀ ω,K ω) :=
    (measurable_restartField k).comp (hC.2.1.prodMk (hKm.mono hle le_rfl))
  refine ⟨K,hKm,hKae,?_⟩
  filter_upwards [hG,hKv] with ω₀ hg hfix hlt
  have hG₀ : IsGFFWithBoundaryData (condExpKernel P hT.measurableSpace ω₀)
      (fun ω => restartField k (H₀ ω,K ω)) _ _ := ⟨hm,hg hlt⟩
  exact Exist.StagedLaw.isGFFWithBoundaryData_congr_ae hG₀
    ((measurable_restartField k).comp (hC.2.1.prodMk measurable_const))
    (hfix.mono fun ω he => by change restartField k (H₀ ω,K ω) = restartField k (H₀ ω,K ω₀); rw [he])

end IGBlueprint.Lib.N15_4
