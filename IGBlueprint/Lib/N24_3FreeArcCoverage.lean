import IGBlueprint.Lib.N24_3ShrinkingGenerator
import Mathlib.Topology.MetricSpace.Contracting

set_option autoImplicit false
noncomputable section
open Set Filter Topology Metric
namespace IGBlueprint.Lib.N24_3
open IGBlueprint IGBlueprint.Lib

/-- A holomorphic mapping-out extension close to the identity
covers a smaller doubled ball. The derivative estimate supplies
a contraction on the larger compact ball. -/
theorem near_identity_covers_ball {g : ℂ→ℂ} {c : ℂ} {r : ℝ} (hr : 0< r)
    (hd : DifferentiableOn ℂ g (ball c (2*r)))
    (hval : ∀ z∈closedBall c r,‖g z-z‖≤ r/4)
    (hder : ∀ z∈closedBall c r,‖deriv g z-1‖≤1/2) :
    ball c (r/2)⊆g '' closedBall c r := by
  intro w hw
  let T : ℂ→ℂ := fun z=>w-(g z-z)
  have hmaps : MapsTo T (closedBall c r) (closedBall c r) := by
    intro z hz
    have hw' : ‖w-c‖< r/2 := by simpa only [mem_ball,dist_eq_norm] using hw
    rw [mem_closedBall,dist_eq_norm]
    change ‖w-(g z-z)-c‖≤ r
    rw [show w-(g z-z)-c=w-c-(g z-z) by ring]
    exact (norm_sub_le _ _).trans (by linarith [hval z hz])
  have hsub : closedBall c r⊆ball c (2*r) := closedBall_subset_ball (by linarith)
  have hlip (u v : ℂ) (hu : u∈closedBall c r) (hv : v∈closedBall c r) :
      dist (T u) (T v)≤(1/2)*dist u v := by
    rw [dist_eq_norm,dist_eq_norm]
    refine (convex_closedBall c r).norm_image_sub_le_of_norm_hasDerivWithin_le
      (f:=T) (f':=fun z=> -(deriv g z-1)) (fun z hz=>?_ )
      (fun z hz=>by rw [norm_neg];exact hder z hz) hv hu
    have hg := (hd.differentiableAt (isOpen_ball.mem_nhds (hsub hz))).hasDerivAt
    exact ((hasDerivAt_const z w).sub (hg.sub (hasDerivAt_id z))).hasDerivWithinAt.congr_deriv
      (by ring)
  let K : NNReal := 1/2
  have hK : ContractingWith K (hmaps.restrict T _ _) := by
    refine ⟨by norm_num [K],LipschitzWith.of_dist_le_mul fun u v=>?_⟩
    exact_mod_cast hlip u v u.2 v.2
  obtain ⟨z,hz,hfix,-⟩ := ContractingWith.exists_fixedPoint' isClosed_closedBall.isComplete
    hmaps hK (mem_closedBall_self hr.le) (edist_ne_top _ _)
  refine ⟨z,hz,?_⟩
  change w-(g z-z)=z at hfix
  linear_combination -hfix

/-- On an arc covered by a mapping-out reflection, every inverse
image of a nearby disk point is in the corresponding source
collar. Its modulus tends to one at the free boundary point. -/
theorem inverse_free_arc_modulus {f g G : ℂ→ℂ} {A : Set ℂ}
    {c : ℂ} {r : ℝ} (hr : 0< r)
    (hA : D∩closedBall c r⊆A)
    (hG : EqOn G g (D∩closedBall c r))
    (hGd : DifferentiableOn ℂ G (ball c (2*r)))
    (hval : ∀ z∈closedBall c r,‖G z-z‖≤ r/4)
    (hder : ∀ z∈closedBall c r,‖deriv G z-1‖≤1/2)
    (hsign : ∀ z∈closedBall c r,(‖G z‖<1→‖z‖<1) ∧
      (‖G z‖=1→‖z‖=1))
    (hfg : LeftInvOn f g A)
    {q : ℂ} (hq : ‖q‖=1) (hqc : q∈ball c (r/2)) :
    Tendsto (fun z=>‖f z‖) (𝓝[D] q) (𝓝 1) := by
  have hcov := near_identity_covers_ball hr hGd hval hder
  apply Metric.tendsto_nhds.2
  intro ε hε
  by_contra! hn
  have hfreq : ∃ᶠ z in 𝓝[D] q, ε≤ dist ‖f z‖ 1 := hn
  have hK : IsCompact (closedBall c r) := isCompact_closedBall _ _
  have hclosed : IsClosed {z : ℂ|ε≤ dist ‖z‖ 1} :=
    isClosed_le continuous_const (continuous_norm.dist continuous_const)
  let K := closedBall c r∩{z : ℂ|ε≤ dist ‖z‖ 1}
  have hKc : IsCompact K := hK.inter_right hclosed
  have hGK : IsClosed (G '' K) :=
    (hKc.image_of_continuousOn (hGd.continuousOn.mono
      (fun z hz=>closedBall_subset_ball (by linarith : r<2*r) hz.1))).isClosed
  have hfre : ∃ᶠ z in 𝓝 q,z∈G '' K := by
    apply Frequently.filter_mono _ (nhdsWithin_le_nhds (s:=D))
    have hE₁ : ∀ᶠ z in 𝓝[D] q,z∈D := eventually_mem_nhdsWithin
    have hE₂ := mem_nhdsWithin_of_mem_nhds (t:=D) (isOpen_ball.mem_nhds hqc)
    apply (hfreq.and_eventually (hE₁.and hE₂)).mono
    intro z hz
    obtain ⟨v,hv,he⟩ := hcov hz.2.2
    have hvD : v∈D := mem_ball_zero_iff.2 ((hsign v hv).1
      (by rw [he];exact mem_ball_zero_iff.1 hz.2.1))
    have hEq : f z=v := by
      rw [←he,hG ⟨hvD,hv⟩]
      exact hfg (hA ⟨hvD,hv⟩)
    exact ⟨v,⟨hv,by rw [←hEq];exact hz.1⟩,he⟩
  have hqin : q∈G '' K := hGK.closure_subset (mem_closure_iff_frequently.2 hfre)
  obtain ⟨v,hv,hvq⟩ := hqin
  have hunit := (hsign v hv.1).2 (by rw [hvq,hq])
  have hbad := hv.2
  change ε≤ dist ‖v‖ 1 at hbad
  rw [hunit,dist_self] at hbad
  linarith

end IGBlueprint.Lib.N24_3
