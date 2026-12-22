import IGBlueprint.Lib.N27_1HalfData
import IGBlueprint.Lib.N27_1_WindowRoom
import IGBlueprint.Lib.N27_1_BridgeCrosscut
import IGBlueprint.Lib.N27_1_WallOrder
set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology Metric Complex
open scoped NNReal ENNReal Real Classical
namespace IGBlueprint.Lib.N27_1.Q025
open IGBlueprint IGBlueprint.Lib LQGMetric
open IGBlueprint.Lib.N27_1 IGBlueprint.Lib.N25_6

variable {i : ℕ} {s : ℚ} {k d y : ℝ} {e : Side} {r : Rec}
    {f : ℂ → ℂ} {a m : ℂ → ℝ} {I : Set ℝ} {obs : Window}

/-- IG 27.1 piece 3.02: the room contains a crosscut from the tip to the receiving point. -/
theorem roomArc (hr : ReadyAt i s k e r y f a) :
    ∃ c : Curve, Crosscut half c ∧ c.start = pt 0 ∧ c.finish = realPt y ∧
      c.trace ⊆ pt '' room f := by
  obtain ⟨t0, b⟩ := r
  obtain ⟨hrs, -, -, hball, c, j, q, d', U, F, S, -, -, -, hbank, -⟩ := hr
  obtain ⟨hside, hdf, -, -, -, -, -, -, hf0, hfy, hroute⟩ := hbank
  change t0 = (s : ℝ) at hrs
  subst hrs
  change b.trace s ⊆ closedBall 0 (1/2) at hball
  have hηs : b.η s ∈ b.trace s := mem_insert_of_mem _ ⟨s, le_refl (s:ℝ), rfl⟩
  have hp : ‖b.η s + I‖ < 2 := by
    have h1 : ‖b.η s‖ ≤ 1/2 := mem_closedBall_zero_iff.1 (hball hηs)
    have h2 := norm_add_le (b.η s) I
    rw [norm_I] at h2
    linarith
  obtain ⟨h0r, hyr, hS⟩ := WindowRoom hdf.continuousOn hf0 hp hfy
  obtain ⟨S', hc, hH, h0, h1, hS'⟩ := hroute
  exact BridgeCrosscut isOpen_interior hc (fun z hz => ⟨hS z (hH hz) (hS' z hz), hH hz⟩)
    (wallPoint_ne hside) h0 h1 h0r hyr

end IGBlueprint.Lib.N27_1.Q025
