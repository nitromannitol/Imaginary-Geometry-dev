import IGBlueprint.Lib.N22_1CapacityUpper
import IGBlueprint.Lib.N22_1CutContinuity

set_option autoImplicit false
noncomputable section
open Set Filter Topology Metric
namespace IGBlueprint.Lib.N22_1
open IGBlueprint N21_3

/-- The entire stopped trace lies in the compact closure of its
exit window, including the first boundary hit. -/
theorem stopped_trace_subset_closure {V : Window} (hV : 0∈points V)
    {e : PlaneRay} (hstop : e.stoppedAt V) (he : e.admissibleTo (e.exitTime V))
    {t : ℝ} (ht : t≤e.exitTime V) : e.trace t⊆closure (points V) := by
  have hη := (continuous_stopped_plane hstop he).1.2
  have hexit : e.η (e.exitTime V)∈closure (points V) := by
    apply hη.continuousWithinAt (s:=Iio (e.exitTime V)) |>.mem_closure
    · rw [closure_Iio]
      exact mem_Iic.2 le_rfl
    · intro s hs
      exact hstop.2.1 s hs
  intro z hz
  rcases hz with rfl|⟨s,hs,rfl⟩
  · exact subset_closure hV
  · rcases lt_or_eq_of_le (hs.trans ht) with h|h
    · exact subset_closure (hstop.2.1 s h)
    · rw [h]
      exact hexit

/-- A fixed ball containing the exit window bounds the stopped capacity
and every earlier trace. -/
theorem stopped_capacity_upper {V : Window} (hV : 0∈points V)
    {e : PlaneRay} (hstop : e.stoppedAt V) (he : e.admissibleTo (e.exitTime V))
    {R : ℝ} (hR : 0<R) (hVR : points V⊆closedBall (0:ℂ) R) :
    e.exitTime V≤Real.log R ∧
      ∀ t≤e.exitTime V,e.trace t⊆closedBall (0:ℂ) R := by
  have hcl : closure (points V)⊆closedBall (0:ℂ) R :=
    closure_minimal hVR isClosed_closedBall
  have htrace (t : ℝ) (ht : t≤e.exitTime V) :=
    (stopped_trace_subset_closure hV hstop he ht).trans hcl
  refine ⟨capacity_le_log_radius hR (htrace _ le_rfl) ?_,htrace⟩
  exact (he.1.2.2.2 _ le_rfl).2.1.1

end IGBlueprint.Lib.N22_1
