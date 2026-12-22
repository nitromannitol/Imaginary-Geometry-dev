import IGBlueprint.Lib.N30_1DiskEmbedding
import IGBlueprint.Lib.N25_6JordanEnds
import IGBlueprint.Lib.N5_4ChartCollar
import IGBlueprint.Lib.N27_3_RealWindow

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N27_1
open IGBlueprint IGBlueprint.Lib LQGMetric
open InteractingSLE.WangWu (jordanIn)
open N30_1Arc

theorem FaceInverse {G : SphereMap} {p : ℂ} (hc : ContinuousOn G (closure half))
    (hi : InjOn G (closure half)) (h0 : G (pt 0) = pt p)
    {w : ℕ → ℂ} (hw : ∀ᶠ n in atTop, w n ∈ IGBlueprint.H)
    (hz : Tendsto (fun n => G (pt (w n))) atTop (𝓝 (pt p))) :
    Tendsto w atTop (𝓝 0) := by
  have hm : ∀ᶠ n in atTop, pt (w n) ∈ closure half :=
    hw.mono fun n hn => subset_closure ⟨w n, hn, rfl⟩
  have h0K : pt 0 ∈ closure half := N4_5.pt_mem_closure_half (by simp)
  have : CompactSpace (closure half) := isCompact_iff_compactSpace.1 isClosed_closure.isCompact
  have hg : Topology.IsClosedEmbedding ((closure half).restrict G) :=
    (continuousOn_iff_continuous_restrict.1 hc).isClosedEmbedding (injOn_iff_injective.1 hi)
  let x : ℕ → closure half := fun n =>
    if h : pt (w n) ∈ closure half then ⟨_, h⟩ else ⟨pt 0, h0K⟩
  have hx : Tendsto x atTop (𝓝 ⟨pt 0, h0K⟩) := by
    rw [hg.isInducing.tendsto_nhds_iff]
    change Tendsto _ atTop (𝓝 (G (pt 0)))
    rw [h0]
    refine hz.congr' (hm.mono fun n hn => ?_)
    change G (pt (w n)) = G (x n).1
    rw [show x n = ⟨pt (w n), hn⟩ from dif_pos hn]
  have h2 : Tendsto (fun n => pt (w n)) atTop (𝓝 (pt 0)) :=
    ((continuous_subtype_val.tendsto _).comp hx).congr' (hm.mono fun n hn => by
      change (x n).1 = pt (w n)
      rw [show x n = ⟨pt (w n), hn⟩ from dif_pos hn])
  exact OnePoint.isOpenEmbedding_coe.isEmbedding.tendsto_nhds_iff.2 h2

end IGBlueprint.Lib.N27_1
