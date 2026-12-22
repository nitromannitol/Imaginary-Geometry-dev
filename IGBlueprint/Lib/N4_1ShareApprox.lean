import IGBlueprint.Lib.N4_1ShareLimit
import IGBlueprint.Lib.N4_1ShareSubsequence

/-! Transfer absolute continuity from active charts even when each
ambient test must be approximated separately at an irregular cut. -/
set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Filter Topology
namespace IGBlueprint.Lib.N4_1
open LQGMetric

theorem ac_of_approximate_tests {U V : Window} {μ ν : Measure (Fld U)} {α β : Measure (Fld V)}
    {P : Measure (CoordJ → ℝ)} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    [IsProbabilityMeasure α] [IsProbabilityMeasure β] [IsProbabilityMeasure P]
    (h : α ≪ β) {f : ℕ → Fld V → CoordJ → ℝ} (hf : ∀ n, Measurable (f n))
    (hi : ∀ n j, Integrable (fun x => f n x j) β)
    (hc : ∀ j, ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ n ≥ N, ∀ k ≥ N,
      (∫ x, ‖f n x j - f k x j‖ ∂β) ≤ ε)
    (hμ : ∀ J u, Tendsto (fun n => (∫ x, testWave J u (f n x) ∂α) * ∫ y, testWave J u y ∂P)
      atTop (𝓝 (∫ T, testWave J u (pairJ U T) ∂μ)))
    (hν : ∀ J u, Tendsto (fun n => (∫ x, testWave J u (f n x) ∂β) * ∫ y, testWave J u y ∂P)
      atTop (𝓝 (∫ T, testWave J u (pairJ U T) ∂ν))) :
    μ ≪ ν := by
  obtain ⟨m,hm,ha⟩ := common_reading_subsequence (f := f) hi hc
  exact ac_of_limiting_tests (f := fun n => f (m n)) (P := P) h (fun _ => hf _) ha
    (fun J u => (hμ J u).comp hm) (fun J u => (hν J u).comp hm)

end IGBlueprint.Lib.N4_1
