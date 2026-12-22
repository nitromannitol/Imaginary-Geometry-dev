import IGBlueprint.Lib.N27_1WallGap
import IGBlueprint.Lib.N27_2Turn

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N27_1
open IGBlueprint IGBlueprint.Lib LQGMetric

theorem LiftLimit {K : Set ℂ} {L : ℂ → ℂ → ℝ} {g : ℂ → ℂ} (hl : PairLift K g L)
    {x w : ℂ} (hw : w ∈ K) (hx : x ∈ K) (hn : w ≠ x)
    {u : ℝ → ℂ} {t : ℝ} (hu : Tendsto u (𝓝[<] t) (𝓝 x)) (hm : ∀ᶠ v in 𝓝[<] t, u v ∈ K) :
    Tendsto (L w ∘ u) (𝓝[<] t) (𝓝 (L w x)) := by
  have hp : (w, x) ∈ {z : ℂ × ℂ | z.1 ∈ K ∧ z.2 ∈ K ∧ z.1 ≠ z.2} := ⟨hw, hx, hn⟩
  have hmap : Tendsto (fun v => (w, u v)) (𝓝[<] t)
      (𝓝[{z : ℂ × ℂ | z.1 ∈ K ∧ z.2 ∈ K ∧ z.1 ≠ z.2}] (w, x)) := by
    refine tendsto_nhdsWithin_iff.2 ⟨tendsto_const_nhds.prodMk_nhds hu, ?_⟩
    filter_upwards [hm, hu (isOpen_compl_singleton.mem_nhds hn.symm)] with v hv hne
    exact ⟨hw, hv, fun h => hne h.symm⟩
  exact (hl.1 (w, x) hp).tendsto.comp hmap

end IGBlueprint.Lib.N27_1
