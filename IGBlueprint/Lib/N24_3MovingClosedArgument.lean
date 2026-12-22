import IGBlueprint.Lib.N24_3CombinedPhaseLimit

set_option autoImplicit false
noncomputable section
open Set Filter Topology Metric
namespace IGBlueprint.Lib.N24_3
open IGBlueprint

/-- An inner absolute argument as read from actual normalized
logs extends jointly to moving closed accesses along a shared
annulus. One fixed inner point suffices to fix the lift on the
entire compact half-neighborhood of the limiting access. -/
theorem moving_closed_argument {U : Set ℂ} (hU : IsOpen U)
    {A : ℕ→ℂ→ℂ} {A₀ : ℂ→ℂ}
    (hA : ∀ n,DifferentiableOn ℂ (A n) U) (hAi : ∀ n,InjOn (A n) U)
    (hA₀ : DifferentiableOn ℂ A₀ U) (hA₀i : InjOn A₀ U)
    (hz0 : ∀ z∈U,z≠0) (hAn : ∀ n z,z∈U→ A n z≠0)
    (hA₀n : ∀ z∈U,A₀ z≠0)
    (hAlim : TendstoLocallyUniformlyOn A A₀ atTop U)
    (hDlim : TendstoLocallyUniformlyOn (fun n=>deriv (A n)) (deriv A₀) atTop U)
    {b : ℕ→ℂ→ℝ} {b₀ : ℂ→ℝ}
    (hb : ∀ n,ContinuousOn (b n) (D∩U)) (hb₀ : ContinuousOn b₀ (D∩U))
    (hArg : ∀ n z,z∈D∩U→ ArgOf (b n z) ((A n z/z)^2/deriv (A n) z))
    (hArg₀ : ∀ z∈D∩U,ArgOf (b₀ z) ((A₀ z/z)^2/deriv A₀ z))
    (hanchor : ∀ w∈D∩U,Tendsto (fun n=>b n w) atTop (𝓝 (b₀ w)))
    {q : ℕ→ℂ} {q₀ : ℂ} (hq : ∀ n,q n∈closure D)
    (hq₀ : ‖q₀‖=1) (hqU : q₀∈U) (hqlim : Tendsto q atTop (𝓝 q₀)) :
    Tendsto (fun n=>closedArgument (b n) (q n)) atTop (𝓝 (closedArgument b₀ q₀)) := by
  obtain ⟨r,hr,hrU⟩ := Metric.mem_nhds_iff.1 (hU.mem_nhds hqU)
  let K := closure D∩closedBall q₀ (r/2)
  have hKD : K⊆closure D := inter_subset_left
  have hKU : K⊆U := fun z hz=>hrU (closedBall_subset_ball (half_lt_self hr) hz.2)
  have hKc : IsCompact K := by
    rw [show K=closedBall (0:ℂ) 1∩closedBall q₀ (r/2) by simp [K,show (D:Set ℂ)=Metric.ball 0 1 from rfl,closure_ball _ one_ne_zero]]
    exact (isCompact_closedBall _ _).inter_right isClosed_closedBall
  have hKconn : IsPreconnected K := by
    rw [show K=closedBall (0:ℂ) 1∩closedBall q₀ (r/2) by simp [K,show (D:Set ℂ)=Metric.ball 0 1 from rfl,closure_ball _ one_ne_zero]]
    exact ((convex_closedBall _ _).inter (convex_closedBall _ _)).isPreconnected
  have hqcl := N20_2.mem_closure_D hq₀
  have hqK : q₀∈K := ⟨hqcl,mem_closedBall_self (by positivity)⟩
  have hq' : ∀ᶠ n in atTop,q n∈K := by
    filter_upwards [hqlim.eventually (closedBall_mem_nhds q₀ (half_pos hr))] with n hn
    exact ⟨hq n,hn⟩
  obtain ⟨w,hwB,hwD⟩ := mem_closure_iff_nhds.1 hqcl (ball q₀ (r/2))
    (ball_mem_nhds _ (half_pos hr))
  have hwK : w∈K := ⟨subset_closure hwD,ball_subset_closedBall hwB⟩
  let P (n : ℕ) (z : ℂ) := (A n z/z)^2/deriv (A n) z
  let P₀ (z : ℂ) := (A₀ z/z)^2/deriv A₀ z
  have hphase {F : ℂ→ℂ} (hd : DifferentiableOn ℂ F U) (hi : InjOn F U)
      (hn : ∀ z∈U,F z≠0) :
      DifferentiableOn ℂ (fun z=>(F z/z)^2/deriv F z) U ∧
      ∀ z∈U,(F z/z)^2/deriv F z≠0 := by
    have hden (z : ℂ) (hz : z∈U) : deriv F z≠0 :=
      QuantumZipper.CA.deriv_ne_zero_of_injOn hU hd hi hz
    exact ⟨((hd.div differentiableOn_id hz0).pow 2).div (hd.deriv hU) hden,
      fun z hz=>div_ne_zero (pow_ne_zero _ (div_ne_zero (hn z hz) (hz0 z hz))) (hden z hz)⟩
  have hP := fun n=>hphase (hA n) (hAi n) (hAn n)
  have hP₀ := hphase hA₀ hA₀i hA₀n
  have hB := fun n=>closedArgument_spec hU (hP n).1 (hP n).2 (hb n) (hArg n)
  have hB₀ := closedArgument_spec hU hP₀.1 hP₀.2 hb₀ hArg₀
  have hK' : K⊆closure D∩U := fun z hz=>⟨hKD hz,hKU hz⟩
  have hanchor' : Tendsto (fun n=>closedArgument (b n) w) atTop (𝓝 (closedArgument b₀ w)) := by
    simpa only [closedArgument,if_pos hwD] using hanchor w ⟨hwD,hKU hwK⟩
  exact anchored_argument_moving_limit hKc hKconn hwK
    (fun n=>(hP n).1.continuousOn.mono hKU) (hP₀.1.continuousOn.mono hKU)
    (fun n=>(hB n).1.mono hK') (hB₀.1.mono hK')
    (fun n z hz=>(hB n).2 z (hK' hz)) (fun z hz=>hB₀.2 z (hK' hz))
    (combined_phase_uniform_limit hU hKc hKU hA₀ hA₀i (fun z hz=>hz0 z (hKU hz)) hAlim hDlim)
    hanchor' hq' hqK hqlim

end IGBlueprint.Lib.N24_3
