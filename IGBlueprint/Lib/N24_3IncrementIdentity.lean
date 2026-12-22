import IGBlueprint.Lib.N24_3FreeArcBound

set_option autoImplicit false
noncomputable section
open Set Filter Topology Metric
namespace IGBlueprint.Lib.N24_3
open IGBlueprint IGBlueprint.Lib

/-- The normalized inverse of a small capacity increment converges
locally uniformly to the identity. The logarithmic generator is
uniformly bounded on compact subdisks by the Schwarz estimate. -/
theorem shrinking_inverse_identity {h : ℕ→ℝ} {F Q : ℕ→ℂ→ℂ}
    (hh : Tendsto h atTop (𝓝 0))
    (hd : ∀ n,DifferentiableOn ℂ (Q n) D) (h0 : ∀ n,Q n 0=1)
    (hp : ∀ n z,z∈D→0≤(Q n z).re)
    (he : ∀ n z,z∈D→ F n z=z*Complex.exp (-(h n:ℂ)*Q n z)) :
    TendstoLocallyUniformlyOn F id atTop D := by
  rw [tendstoLocallyUniformlyOn_iff_forall_isCompact (show IsOpen D from isOpen_ball)]
  intro K hKD hK
  by_cases hn : K.Nonempty
  · obtain ⟨z,hz,hmax⟩ := hK.exists_isMaxOn hn continuous_norm.continuousOn
    have hz1 : ‖z‖<1 := mem_ball_zero_iff.1 (hKD hz)
    let M := (1+‖z‖)/(1-‖z‖)
    have hM : 0<M := by dsimp [M];positivity
    have hb (n : ℕ) (w : ℂ) (hw : w∈K) : ‖Q n w‖≤M := by
      have hwn : ‖w‖<1 := mem_ball_zero_iff.1 (hKD hw)
      have h : ‖w‖≤‖z‖ := hmax hw
      exact (herglotz_interior_bound (hd n) (h0 n) (hp n) (hKD hw)).trans
        (div_le_div₀ (by positivity) (by linarith) (sub_pos.2 hz1) (by linarith))
    rw [Metric.tendstoUniformlyOn_iff]
    intro ε hε
    obtain ⟨δ,hδ,hδ'⟩ := Metric.continuousAt_iff.1 (Complex.continuous_exp.continuousAt (x:=0))
      ε hε
    have hsmall : ∀ᶠ n in atTop,‖h n‖<δ/M := by
      apply hh.eventually (p:=fun x=>‖x‖<δ/M)
      exact (isOpen_lt continuous_norm continuous_const).mem_nhds
        (by simpa using div_pos hδ hM)
    filter_upwards [hsmall] with n hhn w hw
    have harg : ‖-(h n:ℂ)*Q n w‖<δ := by
      rw [norm_mul,norm_neg,Complex.norm_real]
      exact (mul_le_mul_of_nonneg_left (hb n w hw) (norm_nonneg _)).trans_lt
        ((lt_div_iff₀ hM).1 hhn)
    have hExp := hδ' (show dist (-(h n:ℂ)*Q n w) 0<δ by rwa [dist_zero_right])
    rw [Complex.exp_zero,dist_eq_norm] at hExp
    rw [dist_eq_norm,he n w (hKD hw),id_eq,norm_sub_rev,show w*Complex.exp (-(h n:ℂ)*Q n w)-w=
      w*(Complex.exp (-(h n:ℂ)*Q n w)-1) by ring,norm_mul]
    exact (mul_le_of_le_one_left (norm_nonneg _) (mem_ball_zero_iff.1 (hKD hw)).le).trans_lt hExp
  · exact Metric.tendstoUniformlyOn_iff.2 (fun ε hε=>Eventually.of_forall fun n w hw=>False.elim (hn ⟨w,hw⟩))

/-- A locally uniformly identity-like inverse transition has its
mapping-out coordinates converging to the identity at every
interior point. This uses coverage and inverse uniqueness. -/
theorem shrinking_forward_identity {F g : ℕ→ℂ→ℂ}
    (hd : ∀ n,DifferentiableOn ℂ (F n) D)
    (hl : TendstoLocallyUniformlyOn F id atTop D)
    (hinv : ∀ n z,z∈D→ g n (F n z)=z) {w : ℂ} (hw : w∈D) :
    Tendsto (fun n=>g n w) atTop (𝓝 w) := by
  apply Metric.tendsto_nhds.2
  intro ε hε
  let r := min (ε/2) ((1-‖w‖)/4)
  have hr : 0< r := lt_min (half_pos hε) (by
    have h := mem_ball_zero_iff.1 hw
    positivity)
  have hrε : r<ε := (min_le_left _ _).trans_lt (half_lt_self hε)
  have hsub : ball w (2*r)⊆D := by
    intro z hz
    have hdist := mem_ball.1 hz
    rw [dist_eq_norm] at hdist
    have hh := norm_sub_norm_le z w
    have hr' := min_le_right (ε/2) ((1-‖w‖)/4)
    change r≤(1-‖w‖)/4 at hr'
    exact mem_ball_zero_iff.2 (by linarith [hdist,hh,norm_nonneg w])
  have hsub' := (closedBall_subset_ball (by linarith : r<2*r)).trans hsub
  have hval := (tendstoLocallyUniformlyOn_iff_forall_isCompact isOpen_ball).1 hl
    (closedBall w r) hsub' (isCompact_closedBall _ _)
  have hder := (tendstoLocallyUniformlyOn_iff_forall_isCompact isOpen_ball).1
    (hl.deriv (Eventually.of_forall hd) isOpen_ball) (closedBall w r) hsub' (isCompact_closedBall _ _)
  filter_upwards [Metric.tendstoUniformlyOn_iff.1 hval (r/4) (by positivity),
    Metric.tendstoUniformlyOn_iff.1 hder (1/2) (by norm_num)] with n hv hd'
  have hcover := near_identity_covers_ball hr ((hd n).mono hsub)
    (fun z hz=>by rw [norm_sub_rev];simpa only [dist_eq_norm,id_eq] using (hv z hz).le)
    (fun z hz=>by
      rw [norm_sub_rev];simpa only [dist_eq_norm,deriv_id,Function.comp_apply] using (hd' z hz).le)
  obtain ⟨v,hv,he⟩ := hcover (mem_ball_self (half_pos hr))
  have he' := hinv n v (hsub' hv)
  rw [he] at he'
  rw [he']
  exact (mem_closedBall.1 hv).trans_lt hrε

end IGBlueprint.Lib.N24_3
