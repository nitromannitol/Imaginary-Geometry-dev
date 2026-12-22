import IGBlueprint.Lib.N27_1Pieces2
import IGBlueprint.Lib.N21_3Kern
set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology Metric Complex
open scoped NNReal ENNReal Real Classical
namespace IGBlueprint.Lib.N27_1.Q025
open IGBlueprint IGBlueprint.Lib LQGMetric
open IGBlueprint.Lib.N27_1
open IGBlueprint.Lib.N21_3
namespace Items

variable {s : ℝ} {b : PlaneRay} {ψ : ℂ → ℂ}

/-- IG 27.1 piece 2.11: the exterior logarithm stays off the past. -/
theorem avoidsPast {l : Passage} (hb : Before s b l) (ho : OuterLog b s ψ) :
    ∀ r ≤ s, ∀ w : ℂ, 0 < w.re → ψ w ≠ l.pos r := by
  intro r hr w hw heq
  have hexp : Complex.exp (l.pos r) = b.η r := hb.2.2.2.2.2.2.2.2.2 r hr
  have hin := ho.1.2.2.2.1 w hw
  have h1 := congrArg Complex.exp heq
  rw [hin.1, hexp] at h1
  have h2 : pt (diskLogPt b s w) ∈ unboundedComp (b.trace s) := hin.2.1
  rw [h1] at h2
  have hηt : b.η r ∈ b.trace s := mem_insert_of_mem _ ⟨r, hr, rfl⟩
  exact unboundedComp_subset _ h2 ⟨_, hηt, rfl⟩

end Items
end IGBlueprint.Lib.N27_1.Q025
