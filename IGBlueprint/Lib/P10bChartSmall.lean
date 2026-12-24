import IGBlueprint.Lib.P10bChartMean
import IGBlueprint.Lib.N8_2ArcFarChart

/-! # Estimates for small hulls

The turn of a hull and the logarithm of its normalized quotient vanish at the origin of the
disk uniformly in the hull, and a chart at the origin changes the capacity by a bounded factor. -/

set_option autoImplicit false
noncomputable section
open Set Filter Topology Metric
open scoped NNReal Real ComplexConjugate

namespace IGBlueprint.PrintedIV.P10bChart
open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N24_3Fin
open IGBlueprint.Lib.N21_3 (chart puncDisc recipChart HConv)
open IGBlueprint.Lib.N8_2Arc (koebe_near)
open QuantumZipper.CA.Koebe (koebeGrowthConst koebeGrowthConst_pos)

/-- The normalized univalent map of a hull. -/
def phi (K : Set ℂ) (w : ℂ) : ℂ := (Real.exp (capOf K) : ℂ) * R K w

section
variable {K : Set ℂ} (h : Hull K)
include h

theorem phi_diff : DifferentiableOn ℂ (phi K) (ball 0 1) := h.R_diff.const_mul _

theorem phi_inj : InjOn (phi K) (ball 0 1) := fun x hx y hy he =>
  h.R_inj hx hy (mul_left_cancel₀ (Complex.ofReal_ne_zero.2 (Real.exp_pos _).ne') he)

theorem phi_zero : phi K 0 = 0 := by rw [phi,h.R_zero,mul_zero]

theorem phi_deriv_zero : deriv (phi K) 0 = 1 := by
  have h1 : DifferentiableAt ℂ (R K) 0 := h.R_diff.differentiableAt (ball_mem_nhds 0 one_pos)
  show deriv (fun w => (Real.exp (capOf K) : ℂ) * R K w) 0 = 1
  rw [deriv_const_mul _ h1,h.R_deriv,← Complex.ofReal_mul,← Real.exp_add,add_neg_cancel,Real.exp_zero,
    Complex.ofReal_one]

theorem phi_near {w : ℂ} (hw : ‖w‖ ≤ 1/2) :
    ‖phi K w - w‖ ≤ (2 * koebeGrowthConst + 2) * ‖w‖ ^ 2 := by
  have := koebe_near one_pos (phi_diff h) (phi_inj h) (phi_zero h) hw
  rwa [phi_deriv_zero h,one_mul,norm_one,mul_one,div_one] at this

theorem denQ_near {x : ℂ} (hx : ‖x‖ ≤ 1/2) : ‖denQ K x - 1‖ ≤ (2 * koebeGrowthConst + 2) * ‖x‖ := by
  have hC : 0 ≤ 2 * koebeGrowthConst + 2 := by linarith [koebeGrowthConst_pos]
  rcases eq_or_ne x 0 with rfl | h0
  · rw [h.denQ_props.2.2,sub_self]; simp
  · have h1 : denQ K x - 1 = (phi K x - x) / x := by
      rw [denQ,dslope_of_ne _ h0,slope_def_field,h.R_zero,sub_zero,sub_zero,phi]
      field_simp
    rw [h1,norm_div,div_le_iff₀ (norm_pos_iff.2 h0)]
    exact (phi_near h hx).trans (le_of_eq (by ring))

theorem denL_near {x : ℂ} {r : ℝ} (hr : 0 < r) (hr4 : r ≤ 1/4) (hx : ‖x‖ < r) :
    ‖denL K x - 1‖ ≤ 4 * (2 * koebeGrowthConst + 2) * r := by
  have hC : 0 ≤ 2 * koebeGrowthConst + 2 := by linarith [koebeGrowthConst_pos]
  have hsub : closedBall x r ⊆ ball (0 : ℂ) 1 := fun z hz => by
    rw [mem_closedBall,dist_eq_norm] at hz
    rw [mem_ball_zero_iff]
    linarith [norm_le_norm_add_norm_sub' z x]
  have hx1 : x ∈ ball (0 : ℂ) 1 := hsub (mem_closedBall_self hr.le)
  have hd : DifferentiableOn ℂ (fun z => phi K z - z) (ball 0 1) := (phi_diff h).sub differentiableOn_id
  have h1 := Complex.norm_deriv_le_of_forall_mem_sphere_norm_le (c := x) (R := r)
    (C := (2 * koebeGrowthConst + 2) * (2*r)^2) (f := fun z => phi K z - z) hr
    (hd.mono (closure_ball_subset_closedBall.trans hsub)).diffContOnCl (fun z hz => by
      rw [mem_sphere,dist_eq_norm] at hz
      have h2 : ‖z‖ ≤ 2*r := by linarith [norm_le_norm_add_norm_sub' z x]
      refine (phi_near h (by linarith)).trans ?_
      exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) h2 2) hC)
  have h3 : deriv (fun z => phi K z - z) x = denL K x - 1 := by
    have h4 : DifferentiableAt ℂ (R K) x := h.R_diff.differentiableAt (isOpen_ball.mem_nhds hx1)
    have h5 : HasDerivAt (fun z => phi K z - z) ((Real.exp (capOf K) : ℂ) * deriv (R K) x - 1) x :=
      (h4.hasDerivAt.const_mul _).sub (hasDerivAt_id x)
    rw [h5.deriv,denL]
  rw [h3] at h1
  refine h1.trans (le_of_eq ?_)
  field_simp
  ring

omit h in
theorem logD_eq_log {p : ℂ → ℂ} (hp : DifferentiableOn ℂ p (ball 0 1)) (hp0 : ∀ w ∈ ball (0 : ℂ) 1, p w ≠ 0)
    (hp1 : p 0 = 1) {r : ℝ} (hr : 0 < r) (hr1 : r ≤ 1) (hn : ∀ w ∈ ball (0 : ℂ) r, ‖p w - 1‖ < 1)
    {x : ℂ} (hx : x ∈ ball (0 : ℂ) r) : logD p x = Complex.log (p x) := by
  obtain ⟨l1,l2,l3⟩ := logD_spec ⟨hp,hp0,hp1⟩
  have hsub : ball (0 : ℂ) r ⊆ ball 0 1 := ball_subset_ball hr1
  have hs : ∀ w ∈ ball (0 : ℂ) r, p w ∈ Complex.slitPlane := fun w hw => by
    have := Complex.mem_slitPlane_of_norm_lt_one (hn w hw)
    rwa [add_sub_cancel] at this
  have hb : ContinuousOn (fun w => Complex.log (p w)) (ball 0 r) := fun w hw =>
    ((hp.continuousOn.mono hsub) w hw).clog (hs w hw)
  refine eqOn_of_exp (convex_ball (0 : ℂ) r).isPreconnected (l1.continuousOn.mono hsub) hb
    (fun w hw => ?_) (mem_ball_self hr) ?_ hx
  · rw [l3 w (hsub hw),Complex.exp_log (hp0 w (hsub hw))]
  · rw [l2,hp1,Complex.log_one]

end

/-- The turn and the angle of the normalized quotient vanish at the origin, uniformly. -/
theorem turn_small {ε : ℝ} (hε : 0 < ε) : ∃ δ > 0, ∀ K, Hull K → ∀ x : ℂ, ‖x‖ < δ →
    |(qq K x).im| < ε ∧ |turnD K x| < ε := by
  have hC : 0 < 2 * koebeGrowthConst + 2 := by linarith [koebeGrowthConst_pos]
  obtain ⟨η,hη,harg⟩ := Metric.continuousAt_iff.1 (Complex.continuousAt_arg (x := 1) (by simp))
    (ε/4) (by positivity)
  set C := 2 * koebeGrowthConst + 2 with hCdef
  set r := min (1/4) (min η 1 / (8*C)) with hr
  have hr0 : 0 < r := lt_min (by norm_num) (div_pos (lt_min hη one_pos) (by positivity))
  have hr4 : r ≤ 1/4 := min_le_left _ _
  have hrC : 4 * C * r ≤ min η 1 / 2 := by
    have h1 : r ≤ min η 1 / (8*C) := min_le_right _ _
    rw [le_div_iff₀ (by positivity)] at h1
    linarith
  have hm1 : min η 1 ≤ 1 := min_le_right _ _
  have hmη : min η 1 ≤ η := min_le_left _ _
  have hm0 : 0 < min η 1 := lt_min hη one_pos
  refine ⟨r,hr0,fun K h x hx => ?_⟩
  have hQ : ∀ w ∈ ball (0 : ℂ) r, ‖denQ K w - 1‖ < min η 1 := fun w hw => by
    rw [mem_ball_zero_iff] at hw
    refine (denQ_near h (by linarith)).trans_lt ?_
    rw [← hCdef]
    have h1 : C * ‖w‖ ≤ C * r := mul_le_mul_of_nonneg_left hw.le hC.le
    have h2 : 0 ≤ C * r := by positivity
    linarith
  have hL : ∀ w ∈ ball (0 : ℂ) r, ‖denL K w - 1‖ < min η 1 := fun w hw => by
    rw [mem_ball_zero_iff] at hw
    refine (denL_near h hr0 hr4 hw).trans_lt ?_
    rw [← hCdef]; linarith
  have hxb : x ∈ ball (0 : ℂ) r := mem_ball_zero_iff.2 hx
  have key : ∀ p : ℂ → ℂ, DifferentiableOn ℂ p (ball 0 1) → (∀ w ∈ ball (0 : ℂ) 1, p w ≠ 0) → p 0 = 1 →
      (∀ w ∈ ball (0 : ℂ) r, ‖p w - 1‖ < min η 1) → |(logD p x).im| < ε/4 := by
    intro p hp hp0 hp1 hn
    rw [logD_eq_log hp hp0 hp1 hr0 (by linarith) (fun w hw => (hn w hw).trans_le hm1) hxb,Complex.log_im]
    have h1 := harg (x := p x) (by rw [dist_eq_norm]; exact (hn x hxb).trans_le hmη)
    rwa [Real.dist_eq,Complex.arg_one,sub_zero] at h1
  obtain ⟨q1,q2,q3⟩ := h.denQ_props
  obtain ⟨l1,l2,l3⟩ := h.denL_props
  have h1 := key _ q1 q2 q3 hQ
  have h2 := key _ l1 l2 l3 hL
  refine ⟨h1.trans (by linarith),?_⟩
  unfold turnD
  have h3 := abs_sub (logD (denL K) x).im (2*(logD (denQ K) x).im)
  rw [abs_mul,abs_two] at h3
  linarith

/-- A hull lies in the disk of radius a multiple of its capacity. -/
theorem hull_norm {K : Set ℂ} (h : Hull K) : K ⊆ closedBall 0 (48 * Real.exp (capOf K)) := by
  intro y hy
  rw [mem_closedBall_zero_iff]
  by_contra! hc
  have hcov := QuantumZipper.CA.Koebe.ball_subset_image_koebe (c := 0) (r := 1) h.R_diff h.R_inj
  rw [h.R_zero,h.R_deriv,Complex.norm_real,Real.norm_of_nonneg (Real.exp_pos _).le,mul_one] at hcov
  have he := Real.exp_pos (capOf K)
  have hy0 : y ≠ 0 := norm_pos_iff.1 (lt_trans (by positivity) hc)
  have h1 : y⁻¹ ∈ ball (0 : ℂ) (QuantumZipper.CA.Koebe.koebeCovConst * Real.exp (-capOf K)) := by
    rw [mem_ball_zero_iff,norm_inv,Real.exp_neg,
      show QuantumZipper.CA.Koebe.koebeCovConst = 1/48 from rfl,
      show (1:ℝ)/48 * (Real.exp (capOf K))⁻¹ = (48 * Real.exp (capOf K))⁻¹ by
        rw [mul_inv]; ring]
    exact inv_strictAnti₀ (by positivity) hc
  obtain ⟨w,hw,hwy⟩ := hcov h1
  have hw0 : w ≠ 0 := by
    rintro rfl
    rw [h.R_zero] at hwy
    exact hy0 (inv_eq_zero.1 hwy.symm)
  have hwp : w ∈ (puncDisc : Set ℂ) := mem_punc.2 ⟨mem_ball_zero_iff.1 hw,hw0⟩
  rw [h.R_eq hwp,inv_inj] at hwy
  exact Hull.ext_disjoint (hwy ▸ h.F_mem hwp) hy

theorem F_le {K : Set ℂ} (h : Hull K) {w : ℂ} (hw : ‖w‖ ≤ 1) (h0 : w ≠ 0) :
    ‖F K w‖ ≤ 6 * Real.exp (capOf K) / ‖w‖ := by
  have h1 := h.F_est hw h0
  have h2 : 0 < ‖w‖ := norm_pos_iff.2 h0
  have h3 : ‖(Real.exp (capOf K) : ℂ)/w‖ = Real.exp (capOf K) / ‖w‖ := by
    rw [norm_div,Complex.norm_real,Real.norm_of_nonneg (Real.exp_pos _).le]
  have h4 := norm_le_norm_add_norm_sub' (F K w) ((Real.exp (capOf K) : ℂ)/w)
  have h5 : Real.exp (capOf K) ≤ Real.exp (capOf K) / ‖w‖ := by
    rw [le_div_iff₀ h2]
    exact mul_le_of_le_one_right (Real.exp_pos _).le hw
  rw [h3] at h4
  have h6 : 6 * Real.exp (capOf K) / ‖w‖ = 6 * (Real.exp (capOf K) / ‖w‖) := by ring
  rw [h6]
  linarith

end IGBlueprint.PrintedIV.P10bChart
