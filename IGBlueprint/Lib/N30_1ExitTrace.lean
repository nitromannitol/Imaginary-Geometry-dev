import IGBlueprint.Lib.N30_1SelectedCut

/-! The compact-exit level stays within the closure of its exit window,
and hence its full cut trace is inside an ambient containing window. -/

set_option autoImplicit false
noncomputable section

open Set Filter Topology

namespace IGBlueprint.Lib.N30_1ExitTrace

/-- For a genuine continuous geometric exit, the entire closed past is
contained in the closure of the exit window. -/
theorem trace_subset_closure_of_stoppedAt {a : PlaneRay} {V : Window}
    (h0 : 0 ∈ points V) (hs : a.stoppedAt V) (hg : a.geometricTo (a.exitTime V)) :
    a.trace (a.exitTime V) ⊆ closure (points V) := by
  rintro p (rfl | ⟨u,hu,rfl⟩)
  · exact subset_closure h0
  · rcases (mem_Iic.1 hu).lt_or_eq with h | h
    · exact subset_closure (hs.2.1 u h)
    · subst u
      apply mem_closure_of_tendsto ((hg.2.2.1 _ (mem_Iic.2 le_rfl)).mono Iio_subset_Iic_self)
      filter_upwards [self_mem_nhdsWithin] with t ht
      exact hs.2.1 t ht

/-- At every level of a compact exhaustion, the genuine geometric exit
trace is inside the background window, including its terminal tip. -/
theorem trace_inside_of_exit {U : Window} {γ : Ray} (hE : Exhausts U (exhauster U))
    (hs : ∀ n, (γ n).stoppedAt (exhauster U n))
    (hg : ∀ n, (γ n).geometricTo (Ray.endTime U γ n)) :
    ∀ n, (γ n).trace (Ray.endTime U γ n) ⊆ points U := by
  intro n
  have hx := (hE.1 n).1
  exact (trace_subset_closure_of_stoppedAt hx.1 (hs n) (hg n)).trans hx.2.2.2

end IGBlueprint.Lib.N30_1ExitTrace
