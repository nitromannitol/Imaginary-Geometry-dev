import IGBlueprint.Lib.N25_6CollarLift
import IGBlueprint.Lib.N4_6PositiveReal

set_option autoImplicit false
noncomputable section
open Set Filter Topology Metric Complex
namespace IGBlueprint.Lib.N25_6
open IGBlueprint IGBlueprint.Lib QuantumZipper

/-- A real-increasing analytic launch admits the unique derivative
argument normalized to zero throughout a short real interval. -/
theorem real_collar_lift {f F : ℂ→ℂ} {r : ℝ} (hr : 0<r)
    (hf : DifferentiableOn ℂ f H) (hfi : InjOn f H)
    (hF : DifferentiableOn ℂ F (ball 0 r)) (hFe : EqOn F f (ball 0 r∩H))
    (hFd : ∀ w∈ball 0 r,w.im=0→∃ a:ℝ,0<a∧deriv F w=(a:ℂ)) :
    ∃ ε>0,ε≤r∧∃ b : ℂ→ℝ,Lift H f b∧
      ∀ t∈Ioo (-ε) ε,Tendsto b (𝓝[H] (t:ℂ)) (𝓝 0) := by
  have hfd : ContinuousOn (deriv f) H := (hf.analyticOnNhd isOpen_H).deriv.continuousOn
  have hfn : ∀ w∈H,deriv f w≠0:=fun w hw=>QuantumZipper.CA.deriv_ne_zero_of_injOn isOpen_H hf hfi hw
  have hFdC : ContinuousOn (deriv F) (ball 0 r):=(hF.analyticOnNhd isOpen_ball).deriv.continuousOn
  obtain ⟨a,ha,ha'⟩:=hFd 0 (mem_ball_self hr) (by simp)
  have hF0n : deriv F 0≠0:=by rw [ha'];exact Complex.ofReal_ne_zero.2 ha.ne'
  obtain ⟨d,hd,hdf⟩:=Metric.eventually_nhds_iff.1
    ((hFdC.continuousAt (ball_mem_nhds _ hr)).eventually_ne hF0n)
  let ε:=min r d/2
  have hε : 0<ε:=half_pos (lt_min hr hd)
  have hεr : ε≤r:=by dsimp [ε];linarith [min_le_left r d]
  have hεd : ε≤d:=by dsimp [ε];linarith [min_le_right r d]
  have hsub := ball_subset_ball (x:= (0:ℂ)) hεr
  have hD : EqOn (deriv F) (deriv f) (ball 0 ε∩H) := by
    intro w hw
    exact (eventuallyEq_of_mem ((isOpen_ball.inter isOpen_H).mem_nhds ⟨hsub hw.1,hw.2⟩) hFe).deriv_eq
  have h0arg : ArgOf 0 (deriv F 0) := by rw [ha'];exact N4_5X.argOf_pos ha
  obtain ⟨b,b₀,hb,hba,hb₀,hb0,hbarg,hbe⟩:=exists_argument_with_collar hε hfd hfn
    (hFdC.mono hsub) (fun w hw=>hdf (ball_subset_ball hεd hw)) hD h0arg
  have hreal (t:ℝ) (ht:t∈Ioo (-ε) ε) : b₀ t=0 := by
    let S:=Ioo (-ε) ε
    have hS (u:ℝ) (hu:u∈S) : (u:ℂ)∈ball 0 ε := by
      rw [mem_ball_zero_iff,Complex.norm_real,Real.norm_eq_abs,abs_lt];exact hu
    have hc : ContinuousOn (fun u:ℝ=>b₀ u) S :=
      hb₀.comp continuous_ofReal.continuousOn hS
    have harg (u:ℝ) (hu:u∈S) : ArgOf 0 (deriv F u) := by
      obtain ⟨a,ha,he⟩:=hFd _ (hsub (hS u hu)) (by simp)
      rw [he];exact N4_5X.argOf_pos ha
    have h := N5_3LiftBase.arg_lifts_eqOn (convex_Ioo (-ε) ε).isPreconnected hc continuousOn_const
      (fun u hu=>hbarg _ (hS u hu)) harg (show (0:ℝ)∈S from ⟨neg_lt_zero.2 hε,hε⟩)
      (by simpa using hb0)
    exact h ht
  refine ⟨ε,hε,hεr,b,⟨hb,hba⟩,?_⟩
  intro t ht
  have hB : (t:ℂ)∈ball 0 ε := by rw [mem_ball_zero_iff,Complex.norm_real,Real.norm_eq_abs,abs_lt];exact ht
  have h : Tendsto b₀ (𝓝[H] (t:ℂ)) (𝓝 (b₀ (t:ℂ))) :=
    (hb₀.continuousAt (Metric.isOpen_ball.mem_nhds hB)).tendsto.mono_left nhdsWithin_le_nhds
  rw [hreal t ht] at h
  refine h.congr' ?_
  filter_upwards [self_mem_nhdsWithin,nhdsWithin_le_nhds (isOpen_ball.mem_nhds hB)] with w hw hb
  exact (hbe ⟨hb,hw⟩).symm

end IGBlueprint.Lib.N25_6
