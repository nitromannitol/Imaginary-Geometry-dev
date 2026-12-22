import IGBlueprint.Lib.N24_3TransitionLimit

set_option autoImplicit false
noncomputable section
open Set Filter Topology Metric
namespace IGBlueprint.Lib.N24_3
open IGBlueprint IGBlueprint.Lib N21_3 SphereTopology

/-- Normalized reciprocal maps converging on the disk have a
uniform small-image disk at their common centre. Accordingly, any
preimage of a reciprocal point bounded away from zero has a
uniformly positive radius. -/
theorem uniform_nonzero_preimage {g : ℕ→ℂ→ℂ} {g₀ : ℂ→ℂ}
    (hlim : TendstoLocallyUniformlyOn g g₀ atTop D)
    (hgc : ContinuousAt g₀ 0) (h0 : g₀ 0=0)
    {ε : ℝ} (hε : 0<ε) :
    ∃ m>0,m<1 ∧ ∀ᶠ n in atTop,∀ z : ℂ, ε≤‖g n z‖→ m≤‖z‖ := by
  obtain ⟨r,hr,hrg⟩ := Metric.continuousAt_iff.1 hgc (ε/2) (half_pos hε)
  let m := min (r/2) (1/2)
  have hm : 0< m := lt_min (half_pos hr) (by norm_num)
  have hm1 : m<1 := (min_le_right _ _).trans_lt (by norm_num)
  have hmr : m< r := (min_le_left _ _).trans_lt (half_lt_self hr)
  have hu := (tendstoLocallyUniformlyOn_iff_forall_isCompact isOpen_ball).1 hlim
    (closedBall 0 m) (closedBall_subset_ball hm1) (isCompact_closedBall _ _)
  refine ⟨m,hm,hm1,?_⟩
  filter_upwards [(Metric.tendstoUniformlyOn_iff.1 hu) (ε/2) (half_pos hε)] with n hn z hz
  by_contra hnot
  have hz' : z∈closedBall (0:ℂ) m := mem_closedBall_zero_iff.2 (le_of_lt (lt_of_not_ge hnot))
  have hdist : dist z 0< r := by rw [dist_zero_right];exact (lt_of_not_ge hnot).trans hmr
  have hgn := hrg hdist
  rw [h0,dist_zero_right] at hgn
  have hdiff := hn z hz'
  have htriangle : ‖g n z‖≤ dist (g n z) (g₀ z)+‖g₀ z‖ := by
    rw [dist_eq_norm]
    simpa only [sub_add_cancel] using norm_add_le (g n z-g₀ z) (g₀ z)
  rw [dist_comm] at hdiff
  linarith

/-- A uniform bounded physical chart collar therefore has reciprocal
transition values a uniformly positive distance from its centre,
when the normalized target charts converge. -/
theorem reciprocal_transition_uniform_lower
    {L : ℕ→ Set ℂ} {L₀ : Set ℂ} {t : ℕ→ℝ} {t₀ : ℝ}
    {g : ℕ→ SphereMap} {g₀ : SphereMap}
    (hL : ∀ n,(0:ℂ)∈L n) (hL₀ : (0:ℂ)∈L₀)
    (hLc : IsCompact L₀) (hg : ∀ n,reciprocalDisk (L n) (t n) (g n))
    (hg₀ : reciprocalDisk L₀ t₀ g₀) (hLH : HConv L L₀)
    {T : ℕ→ℂ→ℂ} {V : Set ℂ} (hTD : ∀ n,MapsTo (T n) V D)
    {M : ℝ} (hM : 0<M)
    (hbound : ∀ n,∀ z∈V, ∃ w : ℂ, w≠0 ∧ ‖w‖≤M ∧ g n (pt (T n z))=pt w) :
    ∃ m>0,m<1 ∧ ∀ᶠ n in atTop,∀ z∈V,m≤‖T n z‖ := by
  have hlim := tendstoLocallyUniformlyOn_recipChart hg hg₀ hL hL₀ hLc hLH
  obtain ⟨m,hm,hm1,hsmall⟩ := uniform_nonzero_preimage hlim
    ((differentiableOn_recipChart hg₀ hL₀).continuousOn.continuousAt (isOpen_ball.mem_nhds (mem_ball_self one_pos)))
    (recipChart_zero hg₀) (inv_pos.2 hM)
  refine ⟨m,hm,hm1,?_⟩
  filter_upwards [hsmall] with n hn z hz
  apply hn
  obtain ⟨w,hw,hwn,hwe⟩ := hbound n z hz
  rw [recipChart_apply,hwe,N24_5Ray.value_invert,show value (pt w)=w from rfl,norm_inv]
  exact (inv_le_inv₀ hM (norm_pos_iff.2 hw)).2 hwn

end IGBlueprint.Lib.N24_3
