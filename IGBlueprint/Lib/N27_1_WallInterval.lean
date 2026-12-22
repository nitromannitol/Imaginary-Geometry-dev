import IGBlueprint.Lib.N27_1_WallEnd
set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped NNReal ENNReal Real Classical
namespace IGBlueprint.Lib.N27_1
open IGBlueprint IGBlueprint.Lib LQGMetric

/-- IG 27.1 card 206: the three tests on an open receiving interval. -/
theorem WallInterval {e : Side} {y k : ℝ} (hy : y ∈ e.ray) (hk : flowing k) {r : ℝ} (hr : 0 < r) (hs : r ≤ |y|/2) :
    let J := Ioo (y-r) (y+r)
    y ∈ J ∧ OpenReading (wallWord k e y) e J (k-4) ∧
      Disjoint J (wallWord k e y).marks ∧ k-4 ∈ Ioo (crit k) (avoid k) := by
  intro J
  have key : ∀ t ∈ J, |t-y| < |y|/2 := fun t ht =>
    lt_of_lt_of_le (abs_lt.2 ⟨by linarith [ht.1], by linarith [ht.2]⟩) hs
  have hyJ : y ∈ J := ⟨by linarith, by linarith⟩
  refine ⟨hyJ, ⟨isOpen_Ioo, isConnected_Ioo (by linarith),
      fun t ht => (WallEnd hy hk (key t ht)).1, fun t ht => (WallEnd hy hk (key t ht)).2.2.1⟩,
    Set.disjoint_left.2 (fun t ht => (WallEnd hy hk (key t ht)).2.1), N27_1.wall_reading_mem hk⟩

end IGBlueprint.Lib.N27_1
