import IGBlueprint.Lib.N24_3CommonAnnulusLimit
import Mathlib.Analysis.Calculus.MeanValue

set_option autoImplicit false
noncomputable section
open Set Filter Topology Metric
namespace IGBlueprint.Lib.N24_3

/-- The derivative limit of actual holomorphic families also controls
the divided difference when both arguments move to the same access.
The estimate is taken on a single compact convex neighborhood. -/
theorem moving_dslope_same {U : Set ℂ} (hU : IsOpen U)
    {F : ℕ→ℂ→ℂ} {F₀ : ℂ→ℂ}
    (hFd : ∀ n,DifferentiableOn ℂ (F n) U)
    (hF₀d : DifferentiableOn ℂ F₀ U)
    (hlim : TendstoLocallyUniformlyOn (fun n=>deriv (F n)) (deriv F₀) atTop U)
    {x y : ℕ→ℂ} {q : ℂ} (hq : q∈U)
    (hx : Tendsto x atTop (𝓝 q)) (hy : Tendsto y atTop (𝓝 q)) :
    Tendsto (fun n=>dslope (F n) (x n) (y n)) atTop (𝓝 (deriv F₀ q)) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  have hc := ((hF₀d.deriv hU).continuousOn q hq).tendsto
  have hev := hc.eventually (ball_mem_nhds (deriv F₀ q) (by positivity : 0<ε/4))
  obtain ⟨V,hV,hVU⟩ := mem_nhdsWithin_iff_exists_mem_nhds_inter.1 hev
  obtain ⟨r,hr,hrB⟩ := Metric.mem_nhds_iff.1 (inter_mem hV (hU.mem_nhds hq))
  let K := closedBall q (r/2)
  have hKb : K⊆ball q r := closedBall_subset_ball (half_lt_self hr)
  have hKU : K⊆U := fun z hz=>(hrB (hKb hz)).2
  have hK : IsCompact K := isCompact_closedBall _ _
  have hbound := (Metric.tendstoUniformlyOn_iff.1
    ((tendstoLocallyUniformlyOn_iff_forall_isCompact hU).1 hlim K hKU hK))
      (ε/4) (by positivity)
  have hKnhd : K∈𝓝 q := closedBall_mem_nhds _ (half_pos hr)
  filter_upwards [hbound,hx.eventually hKnhd,hy.eventually hKnhd] with n hn hxn hyn
  let G (z : ℂ) := F n z-deriv F₀ q*z
  have hGd (z : ℂ) (hz : z∈K) : DifferentiableAt ℂ G z :=
    ((hFd n).differentiableAt (hU.mem_nhds (hKU hz))).sub
      ((differentiableAt_const _).mul differentiableAt_id)
  have hGder (z : ℂ) (hz : z∈K) : deriv G z=deriv (F n) z-deriv F₀ q := by
    exact ((((hFd n).differentiableAt (hU.mem_nhds (hKU hz))).hasDerivAt).sub
      ((hasDerivAt_id z).const_mul (deriv F₀ q))).deriv.trans (by rw [mul_one])
  have hGbound (z : ℂ) (hz : z∈K) : ‖deriv G z‖≤3*ε/4 := by
    rw [hGder z hz]
    have h1 := hn z hz
    have h2 := hVU ⟨(hrB (hKb hz)).1,hKU hz⟩
    change dist (deriv F₀ z) (deriv F₀ q)<ε/4 at h2
    rw [dist_eq_norm] at h2
    rw [dist_eq_norm,norm_sub_rev] at h1
    calc
      ‖deriv (F n) z-deriv F₀ q‖ ≤
          ‖deriv (F n) z-deriv F₀ z‖+‖deriv F₀ z-deriv F₀ q‖ := by simpa only [dist_eq_norm] using dist_triangle (deriv (F n) z) (deriv F₀ z) (deriv F₀ q)
      _ ≤ 3*ε/4 := by linarith
  by_cases he : y n=x n
  · rw [he,dslope_same,dist_eq_norm,←hGder _ hxn]
    exact (hGbound _ hxn).trans_lt (by linarith)
  · have hmv := (convex_closedBall q (r/2)).norm_image_sub_le_of_norm_deriv_le
      hGd hGbound hxn hyn
    rw [dslope_of_ne _ he,slope_def_field,dist_eq_norm]
    have hne : y n-x n≠0 := sub_ne_zero.mpr he
    rw [show (F n (y n)-F n (x n))/(y n-x n)-deriv F₀ q =
        (G (y n)-G (x n))/(y n-x n) by dsimp [G];field_simp [hne];ring,
      norm_div,div_lt_iff₀ (norm_pos_iff.2 hne)]
    exact hmv.trans_lt (mul_lt_mul_of_pos_right (by linarith) (norm_pos_iff.2 hne))

end IGBlueprint.Lib.N24_3
