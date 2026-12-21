import IGBlueprint.Lib.N28_2CalibratedSeedLogs
import IGBlueprint.Lib.N28_2RemoteChartCorrection

set_option autoImplicit false
noncomputable section

open Set Filter Topology

namespace IGBlueprint.Lib.N28_2
open IGBlueprint N29_1

/-- A single actual early marked cut fixes the integer in the
relative logarithmic path. The same exact read holds for all
remaining live times of the confined trial. -/
theorem calibrated_relative_path {I : Set ℝ} (hI : IsPreconnected I) (hIn : I.Nonempty)
    {a b : ℝ→ℂ} (ha : ContinuousOn a I) (hb : ContinuousOn b I)
    {U : Set ℂ} {F K : ℂ→ℂ} {x : ℂ}
    (hK : ContinuousOn K U) (hU : MapsTo (fun t=>Complex.exp (a t)+x) I U)
    (hKe : ∀ z∈U,Complex.exp (K z)=N4_2.dd F z x)
    (hPos : ∀ t∈I,Complex.exp (b t)=F (Complex.exp (a t)+x)-F x)
    {s : ℝ} (hs : s∈I)
    (hMark : (b s).im-(a s).im=(K (Complex.exp (a s)+x)).im) :
    ∀ t∈I,b t=a t+K (Complex.exp (a t)+x) := by
  obtain ⟨n,hn⟩ := actual_relative_log_path hI hIn ha hb hK hU hKe hPos
  have h := congrArg Complex.im (hn s hs)
  simp only [Complex.add_im,Complex.mul_im,Complex.ofReal_im,Complex.ofReal_re,
    Complex.intCast_im,Complex.intCast_re,Complex.I_im,Complex.I_re,mul_zero,mul_one,zero_mul,add_zero] at h
  have hn0 : (n:ℝ)=0 := by
    have he : (n:ℝ)*(2*Real.pi)=0 := by linarith
    exact (mul_eq_zero.1 he).resolve_right (by positivity)
  have hnZ : n=0 := by exact_mod_cast hn0
  intro t ht
  simpa [hnZ] using hn t ht

/-- Exact early marks together with the analytic seed
normalization give the initial real derivative comparison
required by the diagonal transport of the actual secants. -/
theorem calibrated_mark_eventually {I : Set ℝ} (hIn : I.Nonempty)
    (hDown : ∀ t∈I,Iic t⊆I) {a b : ℝ→ℂ} (ha0 : Tendsto (Complex.re∘a) atBot atBot)
    {U : Set ℂ} (hU : IsOpen U) {x : ℂ} (hx : x∈U)
    {K : ℂ→ℂ} {α : ℂ→ℝ} (hK : ContinuousOn K U) (hα : ContinuousOn α U)
    (hKx : (K x).im=α x)
    (hEq : ∀ t∈I,b t=a t+K (Complex.exp (a t)+x)) :
    ∀ᶠ t in atBot,|(b t).im-(a t).im-α (Complex.exp (a t)+x)|<Real.pi/2 := by
  have hExp : Tendsto (fun t=>Complex.exp (a t)) atBot (𝓝 0) := by
    apply tendsto_zero_iff_norm_tendsto_zero.2
    simpa only [Complex.norm_exp] using Real.tendsto_exp_atBot.comp ha0
  have hP : Tendsto (fun t=>Complex.exp (a t)+x) atBot (𝓝 x) := by
    simpa only [zero_add] using hExp.add_const x
  have hk := Complex.continuous_im.continuousAt.tendsto.comp
    ((hK.continuousAt (hU.mem_nhds hx)).tendsto.comp hP)
  have hα' := (hα.continuousAt (hU.mem_nhds hx)).tendsto.comp hP
  have hh := hk.sub hα'
  rw [hKx,sub_self] at hh
  have hSmall := Metric.tendsto_nhds.1 hh (Real.pi/2) (by positivity)
  obtain ⟨s,hs⟩ := hIn
  filter_upwards [hSmall,eventually_le_atBot s] with t ht hts
  rw [hEq t (hDown s hs hts),Complex.add_im]
  simpa [Real.dist_eq,add_sub_cancel_left] using ht

end IGBlueprint.Lib.N28_2
