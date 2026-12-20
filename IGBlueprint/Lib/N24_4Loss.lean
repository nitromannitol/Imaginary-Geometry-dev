import IGBlueprint.Lib.N24_4Exterior
import IGBlueprint.Lib.N22_1StartExterior

/-! A nonzero point starts in the unbounded component. On losing it,
the exit capacity translates exactly under a view change. -/
set_option autoImplicit false
noncomputable section
open Set Filter Topology Metric
namespace IGBlueprint.Lib.N24_4
open N21_3 SphereTopology

variable {e : PlaneRay} (he : e.generated)
include he

theorem starts_exterior {x : ℂ} (hx : x ≠ 0) : ∃ t, x ∈ e.exterior t :=
  N22_1.starts_exterior_of_tendsto (he 0).1 hx

omit he in
theorem before_loss {s : ℝ} {x : ℂ} (hx : x ∉ e.exterior s) :
    BddAbove {t | x ∈ e.exterior t} :=
  ⟨s,fun _ ht => le_of_not_gt fun h => hx (unboundedComp_anti (trace_mono e h.le) ht)⟩

end IGBlueprint.Lib.N24_4
