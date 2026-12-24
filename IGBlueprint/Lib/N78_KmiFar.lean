import IGBlueprint.Lib.N78_KmnTxt
import IGBlueprint.Lib.N9_8D

/-!
# Node 78.1, sub-part E0: the points far from the trace

`far δ`: a measurable set of pairs (curve, point). If `(c, z)` is in it, the closed ball of radius `δ` at `z` does not meet the
trace; if not, some point of the trace is at distance at most `2 δ` from `z`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped NNReal ENNReal Real

namespace IGBlueprint.Lib.N78_Kmi

open IGBlueprint IGBlueprint.E3 IGBlueprint.Lib.CurveBorel

/-- The pairs of a curve and a point which a rational ball separates from the trace, with room `δ`. -/
def far (δ : ℝ) : Set (Curve × ℂ) :=
  ⋃ (i : ℕ) (q : ℚ), {c : Curve | c.trace ⊆ (pt '' ball (TopologicalSpace.denseSeq ℂ i) q)ᶜ} ×ˢ
    {z : ℂ | dist z (TopologicalSpace.denseSeq ℂ i) + δ < q}

theorem mem_far {δ : ℝ} {c : Curve} {z : ℂ} : (c, z) ∈ far δ ↔
    ∃ (i : ℕ) (q : ℚ), c.trace ⊆ (pt '' ball (TopologicalSpace.denseSeq ℂ i) q)ᶜ ∧
      dist z (TopologicalSpace.denseSeq ℂ i) + δ < q := by
  simp only [far, mem_iUnion, mem_prod, mem_ofPred_eq]

theorem measurableSet_far (δ : ℝ) : MeasurableSet (far δ) := by
  refine MeasurableSet.iUnion fun i => MeasurableSet.iUnion fun q => MeasurableSet.prod ?_ ?_
  · have h : IsOpen (pt '' ball (TopologicalSpace.denseSeq ℂ i) (q : ℝ)) :=
      OnePoint.isOpenEmbedding_coe.isOpenMap _ isOpen_ball
    exact (N17_2Chart.isClosed_traceIn h.isClosed_compl).measurableSet
  · exact (isOpen_lt ((continuous_id.dist continuous_const).add continuous_const) continuous_const).measurableSet

theorem far_mono {δ δ' : ℝ} (h : δ' ≤ δ) : far δ ⊆ far δ' := by
  rintro ⟨c, z⟩ hz
  obtain ⟨i, q, h1, h2⟩ := mem_far.1 hz
  exact mem_far.2 ⟨i, q, h1, by linarith⟩

theorem far_ball {δ : ℝ} {c : Curve} {z : ℂ} (h : (c, z) ∈ far δ) {y : ℂ} (hy : y ∈ closedBall z δ) :
    pt y ∉ c.trace := by
  obtain ⟨i, q, h1, h2⟩ := mem_far.1 h
  intro ht
  refine h1 ht ⟨y, ?_, rfl⟩
  rw [mem_ball]
  rw [mem_closedBall] at hy
  linarith [dist_triangle y z (TopologicalSpace.denseSeq ℂ i)]

theorem near_of_not_far {δ : ℝ} (hδ : 0 < δ) {c : Curve} {z : ℂ} (h : (c, z) ∉ far δ) :
    ∃ y : ℂ, pt y ∈ c.trace ∧ dist z y ≤ 2 * δ := by
  by_contra hne
  push Not at hne
  obtain ⟨i, hi⟩ := (TopologicalSpace.denseRange_denseSeq ℂ).exists_dist_lt z (show 0 < δ / 4 by positivity)
  obtain ⟨q, hq1, hq2⟩ := exists_rat_btwn (show δ + δ / 4 < 2 * δ - δ / 4 by linarith)
  refine h (mem_far.2 ⟨i, q, ?_, by linarith⟩)
  rintro _ ht ⟨y, hy, rfl⟩
  have h1 := hne y ht
  rw [mem_ball] at hy
  linarith [dist_triangle_right z y (TopologicalSpace.denseSeq ℂ i)]

theorem not_far_sub {K : Set ℂ} {δ : ℝ} (hδ : 0 < δ) (c : Curve) :
    {z ∈ K | (c, z) ∉ far δ} ⊆ nearTrace K c (2 * δ) :=
  fun _ hz => ⟨hz.1, near_of_not_far hδ hz.2⟩

theorem isOpen_off (c : Curve) : IsOpen (points hWin \ pt ⁻¹' c.trace) :=
  hWin.isOpen.sdiff ((N9_8.isClosed_trace c).preimage OnePoint.continuous_coe)

end IGBlueprint.Lib.N78_Kmi
