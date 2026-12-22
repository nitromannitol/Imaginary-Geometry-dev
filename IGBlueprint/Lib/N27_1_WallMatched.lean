import IGBlueprint.Lib.N27_1_StartLimit
import IGBlueprint.Lib.N27_1_StartBound
set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped NNReal ENNReal Real Classical
namespace IGBlueprint.Lib.N27_1
open IGBlueprint IGBlueprint.Lib LQGMetric

/-- IG 27.1 card 211: the wall word matches the chart on both contacts. -/
theorem WallMatched {V obs : Window} {f : ℂ → ℂ} {a m : ℂ → ℝ} {e : Side} {y k : ℝ}
    (hfit : (Corridor.mk hWin obs 0 y f a).fits V) (hm : Harmonic (points V) m)
    (hb : ∃ M : ℝ, ∀ᶠ z in 𝓝[IGBlueprint.H] (0 : ℂ), |m (f z) - chi k * a z| ≤ M)
    (hl : ∀ u ∈ (Corridor.mk hWin obs 0 y f a).contacts, ∃ r : ℝ, 0 < r ∧
      ∀ t ∈ Ioo (u-r) (u+r), wallLimit k e y f a m t) :
    (Corridor.mk hWin obs 0 y f a).matched k (wallWord k e y) m := by
  refine N25_6.terminal_corridor_matched (N25_6.terminal_corridor_harmonic hfit hm)
    (finite_singleton (0:ℝ)) ?_
  intro u hu
  obtain ⟨r, hr, h⟩ := hl u hu
  refine ⟨r, hr, fun z hz => hz.2, fun t ht htE => ?_, fun t _ htE => ?_⟩
  · have h1 := h t ht (fun h0 => htE (mem_singleton_iff.2 h0))
    exact CorridorPlace.tendsto_matched_of_tendsto h1.2 h1.1 rfl
  · obtain ⟨δ, hδ, M, hM⟩ := StartBound (wallWord k e y) hb
    rw [mem_singleton_iff.1 htE]
    exact ⟨δ, hδ, M, by simpa only [Complex.ofReal_zero] using hM⟩

end IGBlueprint.Lib.N27_1
