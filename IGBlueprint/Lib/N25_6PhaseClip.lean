import IGBlueprint.Lib.N25_6AbsoluteChartLift
import IGBlueprint.Lib.N22_1GroundClip

set_option autoImplicit false
noncomputable section
open Set
namespace IGBlueprint.Lib.N25_6
open IGBlueprint IGBlueprint.Lib N22_1

/-- All reciprocal chart quantities appearing in the geometric lift
are literal functions of the selected earlier absolute record. -/
theorem phase_absolute_at {e : PlaneRay} {T s : ℝ} (hs : s≤T) :
    (e.absolute T).trace s=e.trace s ∧
      (e.absolute T).exterior s=e.exterior s ∧
      (e.absolute T).jCoord s=e.jCoord s ∧
      exteriorPhase (e.absolute T) s=exteriorPhase e s := by
  have htrace : (e.absolute T).trace s=e.trace s := by
    rw [trace_absolute,min_eq_right hs]
  have hext : (e.absolute T).exterior s=e.exterior s := by
    rw [exterior_absolute,min_eq_right hs]
  have hinv : (e.absolute T).inv s=e.inv s := by
    unfold PlaneRay.inv
    rw [htrace]
  have hj : (e.absolute T).jCoord s=e.jCoord s := by
    unfold PlaneRay.jCoord PlaneRay.j
    rw [hinv]
  have hlog : (e.absolute T).extLog s=e.extLog s := by
    unfold PlaneRay.extLog
    rw [hext]
  exact ⟨htrace,hext,hj,funext fun z=>by simp only [exteriorPhase,hj,hlog]⟩

end IGBlueprint.Lib.N25_6
