import IGBlueprint.Lib.N24_3IncrementIdentity

set_option autoImplicit false
noncomputable section
open Set Filter Topology Metric
namespace IGBlueprint.Lib.N24_3
open IGBlueprint IGBlueprint.Lib

/-- Convergence of the actual normalized logarithmic generators
of shrinking hull increments, from reflection across the free
source circle arcs. All bounds are on the actual inverse and
mapping-out transitions. -/
theorem shrinking_hull_generator {h : ℕ→ℝ} (hh : Tendsto h atTop (𝓝 0))
    (hhp : ∀ n,0< h n) {F g Q : ℕ→ℂ→ℂ} {A : ℕ→ Set ℂ}
    {p : ℂ} (hp : ‖p‖=1)
    (hFd : ∀ n,DifferentiableOn ℂ (F n) D) (hF0 : ∀ n,F n 0=0)
    (hFD : ∀ n,MapsTo (F n) D D)
    (hQd : ∀ n,DifferentiableOn ℂ (Q n) D) (hQ0 : ∀ n,Q n 0=1)
    (hQp : ∀ n z,z∈D→0≤(Q n z).re)
    (hF : ∀ n z,z∈D→ F n z=z*Complex.exp (-(h n:ℂ)*Q n z))
    (hgD : ∀ n,MapsTo (g n) (A n) D)
    (hfg : ∀ n,LeftInvOn (F n) (g n) (A n))
    (hgf : ∀ n,LeftInvOn (g n) (F n) D)
    (hfree : ∀ q : ℂ,‖q‖=1→ q≠p→
      ∃ r>0,r<1 ∧ ∀ᶠ n in atTop,D∩ball q r⊆A n ∧
        ∃ G : ℂ→ℂ,DifferentiableOn ℂ G (ball q r) ∧
          EqOn G (g n) (D∩ball q r) ∧
          ∀ z∈ball q r,(‖z‖<1→‖G z‖<1) ∧ (‖z‖=1→‖G z‖=1) ∧
            (1<‖z‖→1<‖G z‖)) :
    TendstoLocallyUniformlyOn Q (fun z=>herglotzRieszKernel 0 z p) atTop D := by
  have hFlim := shrinking_inverse_identity hh hQd hQ0 hQp hF
  have hglim (z : ℂ) (hz : z∈D) :=
    shrinking_forward_identity hFd hFlim hgf hz
  have hfree' (q : ℂ) (hq : ‖q‖=1) (hqp : q≠p) :
      ∃ r>0,∃ G : ℕ→ℂ→ℂ,
        (∀ᶠ n in atTop,D∩closedBall q r⊆A n ∧
          EqOn (G n) (g n) (D∩closedBall q r) ∧
          DifferentiableOn ℂ (G n) (ball q (2*r)) ∧
          (∀ z∈closedBall q r,(‖G n z‖<1→‖z‖<1) ∧
            (‖G n z‖=1→‖z‖=1))) ∧
        TendstoUniformlyOn G id atTop (closedBall q r) ∧
        TendstoUniformlyOn (fun n=>deriv (G n)) (fun _=>1) atTop (closedBall q r) := by
    obtain ⟨r,hr,hr1,hfr⟩ := hfree q hq hqp
    let P := fun n (G : ℂ→ℂ)=>D∩ball q r⊆A n ∧ DifferentiableOn ℂ G (ball q r) ∧
      EqOn G (g n) (D∩ball q r) ∧
      ∀ z∈ball q r,(‖z‖<1→‖G z‖<1) ∧ (‖z‖=1→‖G z‖=1) ∧
        (1<‖z‖→1<‖G z‖)
    have hex : ∀ᶠ n in atTop,∃ G,P n G := hfr.mono fun n hn=>by
      obtain ⟨ha,G,hd,he,hs⟩ := hn
      exact ⟨G,ha,hd,he,hs⟩
    classical
    let G := fun n=>if hh : ∃ G,P n G then Classical.choose hh else id
    have hG (n : ℕ) (hn : ∃ G,P n G) : P n (G n) := by
      simp only [G,dif_pos hn]
      exact Classical.choose_spec hn
    have hGd (n : ℕ) : DifferentiableOn ℂ (G n) (ball q (r/2)) := by
      by_cases hn : ∃ G,P n G
      · exact (hG n hn).2.1.mono (ball_subset_ball (by linarith))
      · simp [G,hn,differentiable_id.differentiableOn]
    have hGb (n : ℕ) (z : ℂ) (hz : z∈ball q (r/2)) : ‖G n z‖≤2 := by
      by_cases hn : ∃ G,P n G
      · obtain ⟨hA,hd,hEq,hs⟩ := hG n hn
        exact free_arc_reflection_bound hq hr hr1 hd (fun z hz=>(hs z hz).2.1)
          (fun z hz=>(hs z hz).2.2) (fun z hz hz1=>by
            have hzD := mem_ball_zero_iff.2 hz1
            have hzA := hA ⟨hzD,hz⟩
            have hg := hgD n hzA
            have hnorm := Complex.norm_le_norm_of_mapsTo_ball (hFd n)
              ((hFD n).mono_right ball_subset_closedBall) (hF0 n) (mem_ball_zero_iff.1 hg)
            rw [hfg n hzA] at hnorm
            rw [hEq ⟨hzD,hz⟩]
            exact ⟨hnorm,mem_ball_zero_iff.1 hg⟩) z hz
      · simp only [G,dif_neg hn,id_eq]
        have hh := norm_sub_norm_le z q
        have hb := mem_ball.1 hz
        rw [hq] at hh
        rw [dist_eq_norm] at hb
        linarith
    let U := ball q (r/2)
    let I := D∩U
    have hI : I.Nonempty := by
      let z := ((1-r/4:ℝ):ℂ)*q
      have hpos : 0<1-r/4 := by linarith
      have hzD : z∈D := by
        rw [show (D:Set ℂ)=Metric.ball 0 1 from rfl,mem_ball_zero_iff,show z=((1-r/4:ℝ):ℂ)*q from rfl,norm_mul,Complex.norm_real,Real.norm_eq_abs,
          abs_of_pos hpos,hq,mul_one]
        linarith
      have hzU : z∈U := by
        change dist z q< r/2
        rw [dist_eq_norm,show z-q=(-(r/4:ℝ):ℂ)*q by dsimp [z];push_cast;ring,
          norm_mul,norm_neg,Complex.norm_real,Real.norm_of_nonneg (by positivity : 0≤ r/4),hq,mul_one]
        linarith
      exact ⟨z,hzD,hzU⟩
    have hlim (z : ℂ) (hz : z∈I) : Tendsto (fun n=>G n z) atTop (𝓝 (id z)) := by
      apply (hglim z hz.1).congr'
      exact hex.mono fun n hn=>(hG n hn).2.2.1
        ⟨hz.1,ball_subset_ball (by linarith) hz.2⟩ |>.symm
    obtain ⟨hGc,hGdc⟩ := collar_normal_family (U:=U) (I:=I) isOpen_ball isPreconnected_ball
      (isOpen_ball.inter isOpen_ball) hI inter_subset_right hGd differentiable_id.differentiableOn
      (fun K hKU _=>⟨2,fun n z hz=>hGb n z (hKU hz)⟩) hlim
    let s := r/8
    have hs : 0< s := by dsimp [s];positivity
    have hsU : closedBall q s⊆U := closedBall_subset_ball (by dsimp [s];linarith)
    have hsB : closedBall q s⊆ball q r := closedBall_subset_ball (by dsimp [s];linarith)
    refine ⟨s,hs,G,hex.mono (fun n hn=>?_),
      (tendstoLocallyUniformlyOn_iff_forall_isCompact isOpen_ball).1 hGc _ hsU (isCompact_closedBall _ _),
      ?_⟩
    · obtain ⟨ha,hd,he,hsg⟩ := hG n hn
      exact ⟨fun z hz=>ha ⟨hz.1,hsB hz.2⟩,he.mono (inter_subset_inter_right D hsB),
        hd.mono (ball_subset_ball (by dsimp [s];linarith)),
        fun z hz=>⟨fun h=>by
          rcases lt_trichotomy ‖z‖ 1 with hz1|hz1|hz1
          · exact hz1
          · exact False.elim (by rw [(hsg z (hsB hz)).2.1 hz1] at h;exact (lt_irrefl _ h))
          · exact False.elim ((not_lt_of_ge ((hsg z (hsB hz)).2.2 hz1).le) h),
          fun h=>by
            rcases lt_trichotomy ‖z‖ 1 with hz1|hz1|hz1
            · have hh := (hsg z (hsB hz)).1 hz1
              rw [h] at hh;exact False.elim (lt_irrefl _ hh)
            · exact hz1
            · have hh := (hsg z (hsB hz)).2.2 hz1
              rw [h] at hh;exact False.elim (lt_irrefl _ hh)⟩⟩
    · simpa only [deriv_id'] using
        (tendstoLocallyUniformlyOn_iff_forall_isCompact isOpen_ball).1 hGdc _ hsU (isCompact_closedBall _ _)
  have hs := increment_support hhp hF hfg hfree'
  have hpoint (w : ℂ) (hw : w∈D) := herglotz_shrinking_support hp hQd hQ0 hQp hs hw
  have hk : DifferentiableOn ℂ (fun z=>herglotzRieszKernel 0 z p) D := by
    unfold herglotzRieszKernel
    simp only [sub_zero]
    apply DifferentiableOn.div ((differentiableOn_const p).add differentiableOn_id)
      ((differentiableOn_const p).sub differentiableOn_id)
    intro w hw
    exact sub_ne_zero.mpr (fun he=>by
      have hh := mem_ball_zero_iff.1 hw
      change p=w at he
      rw [←he,hp] at hh;exact (lt_irrefl _ hh))
  refine (collar_normal_family (U:=D) (I:=D) isOpen_ball isPreconnected_ball isOpen_ball
    ⟨0,mem_ball_self one_pos⟩ subset_rfl hQd hk ?_ hpoint).1
  intro K hKD hK
  by_cases hn : K.Nonempty
  · obtain ⟨z,hz,hmax⟩ := hK.exists_isMaxOn hn continuous_norm.continuousOn
    have hz1 : ‖z‖<1 := mem_ball_zero_iff.1 (hKD hz)
    refine ⟨(1+‖z‖)/(1-‖z‖),fun n w hw=>?_⟩
    have hw1 : ‖w‖<1 := mem_ball_zero_iff.1 (hKD hw)
    have h : ‖w‖≤‖z‖ := hmax hw
    exact (herglotz_interior_bound (hQd n) (hQ0 n) (hQp n) (hKD hw)).trans
      (div_le_div₀ (by positivity) (by linarith) (sub_pos.2 hz1) (by linarith))
  · exact ⟨0,fun n w hw=>False.elim (hn ⟨w,hw⟩)⟩

end IGBlueprint.Lib.N24_3
