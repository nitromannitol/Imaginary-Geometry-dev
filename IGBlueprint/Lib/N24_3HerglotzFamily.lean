import IGBlueprint.Lib.N24_3Herglotz
import IGBlueprint.Lib.N24_3CollarNormal

set_option autoImplicit false
noncomputable section
open Set Filter Topology Metric Complex
namespace IGBlueprint.Lib.N24_3
open IGBlueprint IGBlueprint.Lib

/-- The Schwarz estimate for positive-real-part functions,
normalized at the centre. The bound is uniform on compact
subdisks and gives a normal family of radial generators. -/
theorem herglotz_interior_bound {Q : ℂ→ℂ}
    (hd : DifferentiableOn ℂ Q D) (h0 : Q 0=1)
    (hp : ∀ z∈D,0≤(Q z).re) {z : ℂ} (hz : z∈D) :
    ‖Q z‖≤(1+‖z‖)/(1-‖z‖) := by
  let F := fun w=>(1-Q w)/(1+Q w)
  have hn (w : ℂ) (hw : w∈D) : 1+Q w≠0 := by
    intro he
    have h := congrArg Complex.re he
    simp only [Complex.add_re,Complex.one_re,Complex.zero_re] at h
    linarith [hp w hw]
  have hFd : DifferentiableOn ℂ F D :=
    ((differentiableOn_const (1:ℂ)).sub hd).div ((differentiableOn_const (1:ℂ)).add hd) hn
  have hF0 : F 0=0 := by simp [F,h0]
  have hmap : MapsTo F D (closedBall (F 0) 1) := by
    intro w hw
    rw [hF0,mem_closedBall_zero_iff]
    change ‖(1-Q w)/(1+Q w)‖≤1
    rw [norm_div,div_le_one (norm_pos_iff.2 (hn w hw))]
    apply (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).1
    rw [Complex.sq_norm,Complex.sq_norm,Complex.normSq_apply,Complex.normSq_apply]
    simp only [Complex.sub_re,Complex.one_re,Complex.sub_im,Complex.one_im,
      Complex.add_re,Complex.add_im]
    nlinarith [hp w hw]
  have hsch := Complex.dist_le_dist_of_mapsTo_ball hFd hmap hz
  rw [hF0,dist_zero_right,dist_zero_right] at hsch
  have hz1 : ‖z‖<1 := mem_ball_zero_iff.1 hz
  have hFz : ‖F z‖<1 := hsch.trans_lt hz1
  have hden : 1+F z≠0 := by
    intro he
    have h : F z=-1 := by linear_combination he
    rw [h,norm_neg,norm_one] at hFz
    exact (lt_irrefl _ hFz)
  have hQ : Q z=(1-F z)/(1+F z) := by
    apply (eq_div_iff hden).2
    dsimp [F]
    field_simp [hn z hz]
    ring
  have hdenlb : 1-‖F z‖≤‖1+F z‖ := by
    have h := norm_sub_norm_le (1:ℂ) (-F z)
    simpa only [norm_one,norm_neg,sub_neg_eq_add] using h
  rw [hQ,norm_div]
  calc
    ‖1-F z‖/‖1+F z‖ ≤ (1+‖F z‖)/(1-‖F z‖) :=
      div_le_div₀ (by positivity) (by simpa only [norm_one] using norm_sub_le (1:ℂ) (F z))
        (sub_pos.2 hFz) hdenlb
    _≤(1+‖z‖)/(1-‖z‖) :=
      div_le_div₀ (by positivity) (by linarith) (sub_pos.2 hz1) (by linarith)


end IGBlueprint.Lib.N24_3
