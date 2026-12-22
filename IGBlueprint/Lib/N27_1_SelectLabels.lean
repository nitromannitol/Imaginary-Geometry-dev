import IGBlueprint.Lib.N27_1_MarkFactor

/-! 27.1: a measurable, injective, nonzero version of the recovered labels. -/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N27_1
open IGBlueprint IGBlueprint.Lib LQGMetric

theorem SelectLabels {Ω : Type} [mΩ : MeasurableSpace Ω] {P : Measure Ω} {V : Window} {X : Ω → Ray} {T : Ω → ℝ}
    (hc : ∀ᵐ x ∂P, ∀ i, X x i ∈ N20_0.planeCont)
    (ht : Ray.individual V P X T)
    {s : Ω → ℝ} {i : Ω → ℕ → ℕ}
    (hr : Recovers P (Ray.markedRecord V X T) (fun x => (s x,i x))) (z : ℕ → ℂ) :
    ∃ jf : Ray → ℕ → ℕ, (∀ n, Measurable fun r => jf r n) ∧
      (∀ r n, jf r n ≠ 0) ∧ (∀ r, Function.Injective (jf r)) ∧
      ∀ᵐ x ∂P, Function.Injective (z ∘ i x) → (∀ n, i x n ≠ 0) → jf (X x) = i x := by

  obtain ⟨g, hg, he⟩ := MarkFactor hc ht hr
  have hm : ∀ n, Measurable fun r => (g r).2 n := fun n => (measurable_pi_apply n).comp hg.snd
  refine ⟨safeLabels fun r => (g r).2, measurable_safeLabels hm,
    safeLabels_ne_zero _, safeLabels_injective _, ?_⟩
  filter_upwards [he] with x hx hz h0
  exact safeLabels_eq (congrArg Prod.snd hx.symm) h0 hz

end IGBlueprint.Lib.N27_1
