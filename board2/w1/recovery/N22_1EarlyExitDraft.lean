import IGBlueprint.Lib.N22_1Clip
import IGBlueprint.Lib.KoebeAreaBound

set_option autoImplicit false
noncomputable section
open Set Filter Topology Metric
open scoped Real Classical
namespace IGBlueprint.Lib.N22_1
open IGBlueprint IGBlueprint.Lib

/-- A compact exit cannot occur before a deterministic capacity at
which the universal Koebe hull bound is still inside the exit window. -/
theorem early_before_exit {e : PlaneRay} {V : Window} (he : e.stoppedAt V)
    (hg : e.geometricTo (e.exitTime V)) {ε t : ℝ}
    (hV : closedBall (0:ℂ) ε⊆points V) (hε : 4*Real.exp t≤ε) : t<e.exitTime V := by
  by_contra! ht
  let T := e.exitTime V
  have hTip := (hg.2.2.2 T le_rfl).2.1.1
  have hb := (KoebeAreaBound.exterior_estimates hTip (mem_insert _ _)).1
  have hη : e.η T∈e.trace T := mem_insert_of_mem _ ⟨T,le_rfl,rfl⟩
  have hn : pt (e.η T)∉e.domain T := fun h=>connectedComponentIn_subset _ _ h ⟨_,hη,rfl⟩
  have he' : ‖e.η T‖≤ε := (hb _ hn).trans ((mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ht) (by norm_num)).trans hε)
  exact he.1 (hV (by simpa [mem_closedBall,dist_zero_right] using he'))

/-- Every traced point of a stopped generated segment lies in the
closed exit window. -/
theorem trace_subset_closure_exit {e : PlaneRay} {V : Window} (h0 : 0∈points V) (he : e.stoppedAt V)
    (hg : e.geometricTo (e.exitTime V)) : e.trace (e.exitTime V)⊆closure (points V) := by
  intro z hz
  rcases hz with rfl|⟨u,hu,rfl⟩
  · exact subset_closure h0
  · by_cases h : u<e.exitTime V
    · exact subset_closure (he.2.1 u h)
    · have hu' : u=e.exitTime V := le_antisymm hu (le_of_not_gt h)
      subst u
      have hc : Tendsto e.η (𝓝[<] (e.exitTime V)) (𝓝 (e.η (e.exitTime V))) :=
        (hg.2.2.1 _ le_rfl).mono_left (nhdsWithin_mono _ Iio_subset_Iic_self)
      apply isClosed_closure.mem_of_tendsto hc
      filter_upwards [self_mem_nhdsWithin (s:=Iio (e.exitTime V))] with u hu
      exact subset_closure (he.2.1 u hu)

end IGBlueprint.Lib.N22_1
