import IGBlueprint.Lib.N25_6Clock
import IGBlueprint.Lib.N29_1V

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N27_1
open IGBlueprint IGBlueprint.Lib LQGMetric
open N29_1

theorem StageOrder {U : Window} {γ : Ray} (he : Exhausts U (exhauster U))
    (hc : Ray.consistent (exhauster U) γ)
    (hr : ∀ n, γ n ∈ N20_0.planeCont ∧ Tendsto (γ n).η atBot (𝓝 0)) (n : ℕ) :
    Ray.endTime U γ n < Ray.endTime U γ (n+1) ∧
    ∀ t ≤ Ray.endTime U γ n, (γ n).absolute t = (γ (n+1)).absolute t := by
  let V := exhauster U n
  let O := exhauster U (n+1)
  let e := γ (n+1)
  have hcont : ∀ m, Continuous (γ m).η := fun m => (hr m).1.1.2
  have hclip := N22_1.stoppedAt_restrict (he.1 n).1.1
    (subset_closure.trans (he.1 n).2.2) (hc (n+1)).1 (hcont (n+1)) (hr (n+1)).2
  have htime : Ray.endTime U γ n = e.exitTime V := by
    change (γ n).exitTime V = e.exitTime V
    rw [← (hc n).2]
    exact hclip.2.1
  have hle : Ray.endTime U γ n ≤ Ray.endTime U γ (n+1) := htime.symm ▸ hclip.1
  have hrec (t : ℝ) (ht : t ≤ Ray.endTime U γ n) : (γ n).absolute t = e.absolute t := by
    rw [← (hc n).2]
    change (e.absolute (e.exitTime V)).absolute t = e.absolute t
    rw [N22_1.absolute_absolute, min_eq_right (htime ▸ ht)]
  refine ⟨lt_of_le_of_ne hle ?_, hrec⟩
  intro hEq
  have hFront : (γ n).η (Ray.endTime U γ n) ∈ closure (points V) := by
    apply mem_closure_of_tendsto (f := (γ n).η) (b := 𝓝[<] (Ray.endTime U γ n))
    · exact (hcont n).continuousAt.tendsto.mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with s hs
      exact (hc n).1.2.1 s hs
  have hinside : (γ n).η (Ray.endTime U γ n) ∈ points O := (he.1 n).2.2 hFront
  have hpoint : (γ n).η (Ray.endTime U γ n) = e.η (Ray.endTime U γ n) := by
    have h := congrArg (fun a : PlaneRay => a.η (Ray.endTime U γ n))
      (hrec (Ray.endTime U γ n) le_rfl)
    simpa [PlaneRay.absolute] using h
  have hOut : e.η (Ray.endTime U γ (n+1)) ∉ points O := (hc (n+1)).1.1
  exact hOut (by rw [← hEq, ← hpoint]; exact hinside)

end IGBlueprint.Lib.N27_1
