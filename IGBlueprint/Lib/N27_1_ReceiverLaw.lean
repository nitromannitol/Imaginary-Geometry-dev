import IGBlueprint.Lib.N27_1Seq
import IGBlueprint.Lib.N25_1Root
import IGBlueprint.Lib.N25_1Locality
import IGBlueprint.Lib.N21_2GivenCondDistrib
import IGBlueprint.Lib.RMkGiven

/-! 27.1: the conditional law of a later ray given the field and the zeroth ray. -/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped NNReal ENNReal Real Classical ProbabilityTheory

namespace IGBlueprint.Lib.N27_1
open IGBlueprint IGBlueprint.Lib LQGMetric


theorem ReceiverLaw {Ω G Y : Type} [MeasurableSpace Ω] [MeasurableSpace G] [MeasurableSpace Y]
    [Nonempty Y] {P : Measure Ω} [IsProbabilityMeasure P] {F : Ω → G}
    {Γ : Ω → ℕ → Y} {K : Kernel G (ℕ → Y)} [IsMarkovKernel K]
    (hk : Given P F Γ K)
    (hi : ∀ᵐ g ∂P.map F, iIndepFun (fun i (w : ℕ → Y) => w i) (K g))
    {i : ℕ} (hi0 : i ≠ 0) :
    Given P (fun ω => (F ω, Γ ω 0)) (fun ω => Γ ω i)
      (fun q => (K q.1).map (fun w => w i)) := by
  have hF := hk.1
  have hΓ := hk.2.1
  have h0 : AEMeasurable (fun ω => Γ ω 0) P := (measurable_pi_apply 0).comp_aemeasurable hΓ
  have hX : AEMeasurable (fun ω => (F ω, Γ ω 0)) P := hF.prodMk h0
  have hY : AEMeasurable (fun ω => Γ ω i) P := (measurable_pi_apply i).comp_aemeasurable hΓ
  have hm : Measurable (fun q : G × Y => (K q.1).map (fun w : ℕ → Y => w i)) :=
    (Measure.measurable_map _ (measurable_pi_apply i)).comp (K.measurable.comp measurable_fst)
  refine ⟨hX, hY, hm.aemeasurable, Eventually.of_forall fun q =>
    (Measure.isProbabilityMeasure_map_iff (measurable_pi_apply i).aemeasurable).2
      inferInstance, fun A B hA hB => ?_⟩
  have hE : MeasurableSet {q : Y × (ℕ → Y) | q.2 (i - 1) ∈ B} :=
    ((measurable_pi_apply (i - 1)).comp measurable_snd) hB
  have h := setLIntegral_trial_eq hF hΓ hk hi hA hE
  have hn : i - 1 + 1 = i := by omega
  simp only [mem_setOf_eq, hn] at h
  refine h.symm.trans ?_
  exact lintegral_congr fun ω => (Measure.map_apply (measurable_pi_apply i) hB).symm

end IGBlueprint.Lib.N27_1
