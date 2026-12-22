import IGBlueprint.Lib.N27_1WallGap
import IGBlueprint.Lib.N27_2Turn
import IGBlueprint.Lib.N25_1Root
import IGBlueprint.Lib.N27_1_CoverExit
import IGBlueprint.Lib.N27_1_ArcSample
import IGBlueprint.Lib.N27_1_StageOrder
import IGBlueprint.Lib.N27_1_ReadLogStage

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N27_1
open IGBlueprint IGBlueprint.Lib LQGMetric

/-- The arc leaves every compact subset of the window. -/
def hitsOutside (a : Passage) (U : Window) : Prop :=
  ∀ C ⊆ points U, IsCompact C → ∃ t ∈ a.I, a.pos t ∉ C

theorem ExitWitness {U : Window} {z : ℂ} {γ : Ray} {k θ : ℝ}
    (he : Exhausts (around U z) (exhauster (around U z)))
    (hc : Ray.consistent (exhauster (around U z)) γ)
    (hr : ∀ n, γ n ∈ N20_0.planeCont ∧ Tendsto (γ n).η atBot (𝓝 0))
    (hv : regularLog (around U z) γ) :
    hitsOutside (Passage.ray U z γ k θ) U := by
  intro C hu hC
  obtain ⟨n, hn⟩ := CoverExit he hC hu
  set t := Ray.endTime (around U z) γ n with ht
  have hlive : Ray.live (around U z) γ t := ⟨n, le_rfl⟩
  have hmem : t ∈ (Passage.ray U z γ k θ).I := hlive
  refine ⟨t, hmem, fun hC' => ?_⟩
  rw [(ArcSample hv k θ).2 t hmem] at hC'
  have hread := (ReadLogStage (fun m => StageOrder he hc hr m) (n := n) (t := t) le_rfl).2
  have hη : (Ray.atClock (around U z) γ t).η t = (γ n).η t := by
    rw [hread]
    show (γ n).η (min t t) = (γ n).η t
    rw [min_self]
  have hin : (γ n).η t ∈ points (exhauster (around U z) n) := by
    apply hn
    rw [← hη]
    exact hC'
  exact (hc n).1.1 hin

end IGBlueprint.Lib.N27_1
