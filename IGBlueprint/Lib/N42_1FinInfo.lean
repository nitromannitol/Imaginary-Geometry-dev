import IGBlueprint.Lib.N42_1FinInit

/-!
# Node 42.1: the record of a stage is an observation

* `cont_chart`: along a good path the chart of every stage is continuous on the closed half-plane.
* `aem_info`: hence the record of a stage, which contains the chart at uncountably many points, is almost
  everywhere measurable.
-/

set_option autoImplicit false

noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N42_1Fin

open IGBlueprint

variable {k : ℝ} {b : Steps} {u : BoundaryPlan}

theorem step_chart {c : Outward} (hd : (c.step k u).state.done = true) :
    (c.step k u).state.chart = c.state.chart := by
  by_cases he : c.ended u
  · rw [step_ended he]
  obtain ⟨-, i, -, hi⟩ := exists_turn he
  by_cases hr : c.state.runs k i.θ
  · rw [step_flow he hi hr] at hd ⊢
    rcases (le_top : ftime c k i ≤ ⊤).lt_or_eq with h | h
    · rw [flow_fin h] at hd
      exact absurd hd Bool.false_ne_true
    · rw [flow_top h]
  · rw [step_walk he hi hr] at hd ⊢
    rcases (le_top : wtime c k i ≤ ⊤).lt_or_eq with h | h
    · rw [walk_fin h] at hd
      exact absurd hd Bool.false_ne_true
    · rw [walk_top h]

/-- **The charts of a good path are continuous on the closed half-plane.** -/
theorem cont_chart {h : HField} (hp : Path k b u h) (n : ℕ) :
    ContinuousOn (Outward.atStage k b u h n).state.chart (closure half) := by
  induction n with
  | zero => exact ((hp.st 0).live rfl).1.geo.cont
  | succ n ih =>
    by_cases hd : (Outward.atStage k b u h (n + 1)).state.done = false
    · exact ((hp.st (n + 1)).live hd).1.geo.cont
    · have h1 : (Outward.atStage k b u h (n + 1)).state.done = true := by simpa using hd
      rw [atStage_succ n] at h1 ⊢
      rw [step_chart h1]
      exact ih

section Meas

attribute [local instance] CurveBorel.sphMetric CurveBorel.sph_secondCountable PathMeasurable.sph_borel

theorem aem_info {Q : Measure HField} {c : HField → Outward} (h : MO c Q)
    (hc : ∀ᵐ ω ∂Q, ContinuousOn (c ω).state.chart (closure half)) :
    AEMeasurable (Outward.info ∘ c) Q := by
  have hne : (closure half : Set Sph).Nonempty := ⟨pt Complex.I, subset_closure ⟨Complex.I, by simp [QuantumZipper.H, IGBlueprint.H], rfl⟩⟩
  obtain ⟨G, hG, hGm, he⟩ := exists_version hne hc h.chart
  have h1 : AEMeasurable (fun ω => fun z : Sph => if z ∈ closure half then (c ω).state.chart z else pole) Q := by
    refine ⟨fun ω z => if hz : z ∈ closure half then G ω ⟨z, hz⟩ else pole, ?_, ?_⟩
    · refine measurable_pi_iff.2 fun z => ?_
      by_cases hz : z ∈ closure half
      · simp only [hz, dite_true]
        exact hGm _
      · simp only [hz, dite_false]
        exact measurable_const
    · filter_upwards [he] with ω a1
      funext z
      by_cases hz : z ∈ closure half
      · simp only [hz, ite_true, dite_true]
        exact (a1 ⟨z, hz⟩).symm
      · simp only [hz, ite_false, dite_false]
  exact h.log.prodMk (h.idx.prodMk (h.last.prodMk (h.past.prodMk (h.w.prodMk (h.done.prodMk h1)))))

end Meas

end IGBlueprint.Lib.N42_1Fin
