import IGBlueprint.Lib.N7_3
import IGBlueprint.Lib.N7_2Algebra
import IGBlueprint.Lib.N9_3_FlipLevels
import IGBlueprint.Lib.N9_3_JumpCount
import IGBlueprint.Lib.N9_3_ArcCells
import IGBlueprint.Lib.N9_3_ExposedBreaks

set_option autoImplicit false

/-! 9.3/42. The second pass wall is bounded. -/

noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N9_3
open IGBlueprint IGBlueprint.Lib InteractingSLE LQGMetric
open IGBlueprint.Lib.N7_3Geometry IGBlueprint.Lib.N7_3Base

theorem DownBound {p : Pass} (hk : ordinary p.k) (hp : p.good)
    (hf : ∀ n : ℕ, N7_3Geometry.CursorGeom p.k p.side p.data p.field (p.cursor n) ∧
      ((p.cursor n).done = false → N7_3Base.sepSiteCount p.side (p.cursor n).w + n ≤ p.data.steps.length) ∧
      ((p.cursor n).done = false → (p.cursor n).w.ready →
        let a := sampleStage (p.k,(p.cursor n).w,(p.cursor n).h)
        a.generated ∧ Continuous a.W ∧ a.W 0 = 0 ∧ a.path.Simple ∧
        Disjoint a.path.trace p.side.opp.physicalRay ∧ (a.life = ⊤ → a.path.finish = pole)))
    {n : ℕ} {B : ℝ} (hb : p.data.bounded n B) :
    p.down.data.bounded (n+1) B := by
  obtain ⟨m, b, hm, hc⟩ := ExposedBreaks hp (ArcCells hk hp hf)
  have hd : p.describes p.remaining := hp.2.2.2.2.2.2.1
  have hl : p.remaining.steps.length ≤ m := JumpCount hd.1 hd.2.1 hd.2.2 hc
  have hln : p.remaining.steps.length ≤ n+1 := by
    have := hb.1; omega
  refine FlipLevels hd.1 hln ?_
  filter_upwards [hd.2.2] with r hr
  rw [hr]
  unfold Pass.exposed
  split_ifs
  · exact hb.2 _ (abs_nonneg _)
  · rw [abs_zero]
    exact (abs_nonneg _).trans (hb.2 0 le_rfl)

end IGBlueprint.Lib.N9_3
