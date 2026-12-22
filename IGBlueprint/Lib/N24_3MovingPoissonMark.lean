import IGBlueprint.Lib.N24_3MovingDividedDifference
import IGBlueprint.Lib.N24_3PoissonJump

set_option autoImplicit false
noncomputable section
open Set Filter Topology Metric
namespace IGBlueprint.Lib.N24_3
open IGBlueprint

/-- A paired Poisson jump at a moving mark tends to zero as the
interior observation approaches that same access. Even when the
individual principal arguments have no limit, their difference
has this limit by the true oriented divided difference. -/
theorem moving_poisson_at_mark {U : Set ℂ} (hU : IsOpen U)
    {F : ℕ→ℂ→ℂ} {F₀ : ℂ→ℂ}
    (hFd : ∀ n,DifferentiableOn ℂ (F n) U)
    (hF₀d : DifferentiableOn ℂ F₀ U)
    (hlim : TendstoLocallyUniformlyOn F F₀ atTop U)
    (hderlim : TendstoLocallyUniformlyOn (fun n=>deriv (F n)) (deriv F₀) atTop U)
    {y z : ℕ→ℂ} {q : ℂ} (hq : q∈U) (hq1 : ‖q‖=1)
    (hFq : ‖F₀ q‖=1) (hy : Tendsto y atTop (𝓝 q)) (hz : Tendsto z atTop (𝓝 q))
    (hy1 : ∀ n,‖y n‖=1) (hzD : ∀ n,z n∈D)
    (hFy : ∀ n,‖F n (y n)‖=1) (hFz : ∀ n,F n (z n)∈D)
    {d : ℝ} (hd : 0< d) (hder : deriv F₀ q=(d:ℂ)*(F₀ q/q)) :
    Tendsto (fun n=>(1-F n (z n)/F n (y n)).arg-(1-z n/y n).arg) atTop (𝓝 0) := by
  have hq0 : q≠0 := norm_pos_iff.1 (by rw [hq1];norm_num)
  have hFq0 : F₀ q≠0 := norm_pos_iff.1 (by rw [hFq];norm_num)
  have hY : Tendsto (fun n=>F n (y n)) atTop (𝓝 (F₀ q)) :=
    hlim.tendsto_comp (hF₀d.continuousOn q hq) hq
      (tendsto_nhdsWithin_iff.2 ⟨hy,hy.eventually (hU.mem_nhds hq)⟩)
  have hds := moving_dslope_same hU hFd hF₀d hderlim hq hy hz
  have hP := (hy.div hY hFq0).mul hds
  rw [hder,show q/F₀ q*((d:ℂ)*(F₀ q/q))=(d:ℂ) by field_simp [hq0,hFq0]] at hP
  have harg := (Complex.continuousAt_arg
    (Complex.mem_slitPlane_iff.2 (Or.inl (by simpa using hd)))).tendsto.comp hP
  rw [Complex.arg_ofReal_of_nonneg hd.le] at harg
  apply harg.congr'
  filter_upwards with n
  have hy0 : y n≠0 := norm_pos_iff.1 (by rw [hy1 n];norm_num)
  have hFy0 : F n (y n)≠0 := norm_pos_iff.1 (by rw [hFy n];norm_num)
  have hzn : z n≠y n := by
    intro he
    have hh := mem_ball_zero_iff.1 (hzD n)
    rw [he,hy1 n] at hh
    exact (lt_irrefl _ hh)
  have hpos {a b : ℂ} (ha : ‖a‖<1) (hb : ‖b‖=1) : 0<(1-a/b).re := by
    have hh := Complex.re_le_norm (a/b)
    rw [norm_div,hb,div_one] at hh
    simp only [Complex.sub_re,Complex.one_re]
    linarith
  have hr1 := hpos (mem_ball_zero_iff.1 (hFz n)) (hFy n)
  have hr2 := hpos (mem_ball_zero_iff.1 (hzD n)) (hy1 n)
  have heq : y n/F n (y n)*dslope (F n) (y n) (z n)=
      (1-F n (z n)/F n (y n))/(1-z n/y n) := by
    rw [dslope_of_ne _ hzn,slope_def_field]
    have hn : 1-z n/y n≠0 := by
      intro he
      have hh := (eq_div_iff hy0).1 (sub_eq_zero.mp he)
      exact hzn (by simpa using hh.symm)
    field_simp [hy0,hFy0,sub_ne_zero.mpr hzn,hn] <;> ring
  simp only [Function.comp_apply,Pi.div_apply]
  rw [heq,right_half_arg_div hr1 hr2]

end IGBlueprint.Lib.N24_3
