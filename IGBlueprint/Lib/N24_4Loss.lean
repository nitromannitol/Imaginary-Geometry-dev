import IGBlueprint.Lib.N24_4Exterior

/-! A nonzero point starts in the unbounded component. On losing it,
the exit capacity translates exactly under a view change. -/
set_option autoImplicit false
noncomputable section
open Set Filter Topology Metric
namespace IGBlueprint.Lib.N24_4
open N21_3 SphereTopology

variable {e : PlaneRay} (he : e.generated)
include he

theorem starts_exterior {x : ℂ} (hx : x ≠ 0) : ∃ t, x ∈ e.exterior t := by
  have hp := norm_pos_iff.mpr hx
  obtain ⟨t,ht⟩ := eventually_atBot.1 ((he 0).1.eventually (ball_mem_nhds _ hp))
  have hsmall : e.trace t ⊆ ball 0 ‖x‖ := by
    rintro z (rfl|⟨s,hs,rfl⟩)
    · exact mem_ball_self hp
    · exact ht s hs
  let f := fun w : ℂ => invert (pt w)
  let C := closedBall (0 : ℂ) ‖x⁻¹‖
  have hc : IsPreconnected (f '' C) :=
    (convex_closedBall (0 : ℂ) ‖x⁻¹‖).isPreconnected.image f continuous_invPt.continuousOn
  have h0 : pole ∈ f '' C := ⟨0,mem_closedBall_self (norm_nonneg _),invert_pt_zero⟩
  have hsub : f '' C ⊆ (pt '' e.trace t)ᶜ := by
    rintro _ ⟨w,hw,rfl⟩ ⟨z,hz,hzw⟩
    change pt z = invert (pt w) at hzw
    by_cases hw0 : w = 0
    · rw [hw0,invert_pt_zero] at hzw
      exact pt_ne_pole z hzw
    rw [invert_pt_of_ne hw0] at hzw
    obtain rfl := pt_injective hzw
    have hu := hsmall hz
    rw [mem_ball,dist_zero_right,norm_inv] at hu
    unfold C at hw
    rw [mem_closedBall,dist_zero_right,norm_inv] at hw
    exact (inv_anti₀ (norm_pos_iff.mpr hw0) hw).not_gt (by simpa using hu)
  refine ⟨t,hc.subset_connectedComponentIn h0 hsub ⟨x⁻¹,?_,?_⟩⟩
  · exact mem_closedBall.2 (by rw [dist_zero_right])
  · unfold f
    rw [invert_pt_of_ne (inv_ne_zero hx),inv_inv]

omit he in
theorem before_loss {s : ℝ} {x : ℂ} (hx : x ∉ e.exterior s) :
    BddAbove {t | x ∈ e.exterior t} :=
  ⟨s,fun _ ht => le_of_not_gt fun h => hx (unboundedComp_anti (trace_mono e h.le) ht)⟩

end IGBlueprint.Lib.N24_4
