import IGBlueprint.Lib.N22_1SharedObservationCoupling
import IGBlueprint.Lib.N2_8Transfer

/-! Two random stages with one law can be coupled with equal traces (Node 27.4, card 99). -/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Metric Complex
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N27_4

open IGBlueprint IGBlueprint.Lib InteractingSLE

theorem couple_continuous_traces {Ω Ξ : Type} [MeasurableSpace Ω] [MeasurableSpace Ξ]
    [StandardBorelSpace Ξ] {P : Measure Ω} [IsProbabilityMeasure P]
    {ν : Measure Ξ} [IsProbabilityMeasure ν] {U : Ω → Stage} {Q : Ξ → Stage}
    (hu : Measurable U) (hq : Measurable Q) (hl : P.map U = ν.map Q)
    (hc : ∀ᵐ ω ∂P, Continuous (U ω).η) (hc' : ∀ᵐ x ∂ν, Continuous (Q x).η) :
    ∃ R : Measure (Ω × Ξ), IsProbabilityMeasure R ∧ R.map Prod.fst = P ∧ R.map Prod.snd = ν ∧
      ∀ᵐ a ∂R, (U a.1).η = (Q a.2).η := by
  have hobs : Measurable fun (S : Stage) (n : ℕ) => S.η (TopologicalSpace.denseSeq ℝ≥0 n) :=
    measurable_pi_iff.2 fun n => N2_8Transfer.measurable_eta_at _
  have hlaw : P.map (fun ω (n : ℕ) => (U ω).η (TopologicalSpace.denseSeq ℝ≥0 n)) =
      ν.map (fun x (n : ℕ) => (Q x).η (TopologicalSpace.denseSeq ℝ≥0 n)) := by
    have h1 := Measure.map_map (μ := P) hobs hu
    have h2 := Measure.map_map (μ := ν) hobs hq
    rw [hl] at h1
    exact h1.symm.trans h2
  haveI : Nonempty Ξ := nonempty_of_isProbabilityMeasure ν
  haveI : IsProbabilityMeasure
      (ν.map (fun x (n : ℕ) => (Q x).η (TopologicalSpace.denseSeq ℝ≥0 n))) :=
    ⟨(Measure.map_apply (μ := ν) (hobs.comp hq) MeasurableSet.univ).trans
      (by rw [preimage_univ, measure_univ])⟩
  obtain ⟨R, h1, h2, h3⟩ := N22_1.shared_observation_coupling (hobs.comp hu) (hobs.comp hq) hlaw
  have hR : IsProbabilityMeasure R := ⟨by
    have h := congrArg (fun m : Measure Ω => m univ) h1
    change (R.map Prod.fst) univ = P univ at h
    rw [Measure.map_apply measurable_fst MeasurableSet.univ, preimage_univ] at h
    exact h.trans measure_univ⟩
  have e1 : ∀ᵐ a ∂R, Continuous (U a.1).η :=
    ae_of_ae_map (p := fun ω => Continuous (U ω).η) measurable_fst.aemeasurable (by rw [h1]; exact hc)
  have e2 : ∀ᵐ a ∂R, Continuous (Q a.2).η :=
    ae_of_ae_map (p := fun x => Continuous (Q x).η) measurable_snd.aemeasurable (by rw [h2]; exact hc')
  refine ⟨R, hR, h1, h2, ?_⟩
  filter_upwards [h3, e1, e2] with a ha c1 c2
  refine Continuous.ext_on (TopologicalSpace.denseRange_denseSeq ℝ≥0) c1 c2 ?_
  rintro _ ⟨n, rfl⟩
  exact congrFun ha n

end IGBlueprint.Lib.N27_4
