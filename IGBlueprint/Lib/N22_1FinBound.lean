import IGBlueprint.Lib.N74_1Kernel
import IGBlueprint.Lib.N21_3Kern
import IGBlueprint.Lib.N22_1FinExit

/-!
# Node 22.1: the exit time of a bounded window is bounded

The trace at the capacity time `s` is not contained in the disk of radius less than `exp s`
(Schwarz), so a ray leaves a window of radius `r` before the time `log r`.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric

namespace IGBlueprint.Lib.N22_1Fin

open IGBlueprint IGBlueprint.Lib.N21_3

theorem exp_le_of_hull {K : Set ℂ} {s : ℝ} {F : SphereMap} (hF : reciprocalDisk K s F)
    (h0 : (0 : ℂ) ∈ K) {r : ℝ} (hr : 0 < r) (hKr : K ⊆ closedBall 0 r) : Real.exp s ≤ r := by
  have hsub : ball (0 : ℂ) r⁻¹ ⊆ recipDom K := by
    have hc : IsPreconnected ((fun w : ℂ => invert (pt w)) '' ball 0 r⁻¹) :=
      (convex_ball (0 : ℂ) r⁻¹).isPreconnected.image _ continuous_invPt.continuousOn
    have h0b : (0 : ℂ) ∈ ball (0 : ℂ) r⁻¹ := mem_ball_self (inv_pos.2 hr)
    have hp : (fun w : ℂ => invert (pt w)) 0 = pole := by
      show invert (pt 0) = pole
      rw [invert_pt]; exact if_pos rfl
    have hdis : (fun w : ℂ => invert (pt w)) '' ball 0 r⁻¹ ⊆ (pt '' K)ᶜ := by
      rintro _ ⟨v, hv, rfl⟩ ⟨z, hz, hzv⟩
      change pt z = invert (pt v) at hzv
      rw [invert_pt] at hzv
      by_cases hv0 : v = 0
      · rw [if_pos hv0] at hzv
        exact OnePoint.coe_ne_infty _ hzv
      · rw [if_neg hv0] at hzv
        have h1 : z = v⁻¹ := OnePoint.coe_injective hzv
        have h2 := mem_closedBall_zero_iff.1 (hKr hz)
        have h3 := mem_ball_zero_iff.1 hv
        rw [h1, norm_inv] at h2
        have := (lt_inv_comm₀ (norm_pos_iff.2 hv0) hr).1 h3
        linarith
    have h1 := hc.subset_connectedComponentIn ⟨0, h0b, hp⟩ hdis
    exact fun v hv => h1 ⟨v, hv, rfl⟩
  rw [← image_recipChart hF h0] at hsub
  have h := N74_1Kernel.radius_le hF h0 (inv_pos.2 hr) hsub
  rw [Real.exp_neg] at h
  exact (inv_le_inv₀ hr (Real.exp_pos s)).1 h

/-- **The exit time of a bounded window.** -/
theorem exit_le_log {e : PlaneRay} (he : e.generated) {V : Window} {r : ℝ} (hr : 0 < r)
    (h0 : (0 : ℂ) ∈ points V) (hV : points V ⊆ closedBall 0 r) (hl : Leaves V e) :
    e.exitTime V ≤ Real.log r := by
  refine le_of_forall_lt fun s hs => ?_
  obtain ⟨t, hst, ht⟩ := exists_between hs
  refine hst.trans_le ?_
  have h1 : e.trace t ⊆ closedBall 0 r := by
    rintro z (rfl | ⟨u, hu, rfl⟩)
    · exact hV h0
    · exact hV (hl.2 u ((mem_Iic.1 hu).trans_lt ht))
  have h2 := exp_le_of_hull ((he t).2.2.2 t le_rfl).2.1.1 (mem_insert _ _) hr h1
  exact (Real.le_log_iff_exp_le hr).2 h2

end IGBlueprint.Lib.N22_1Fin
