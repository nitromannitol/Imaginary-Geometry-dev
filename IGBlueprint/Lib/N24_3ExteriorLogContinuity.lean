import IGBlueprint.Lib.N24_3NormalizedLogContinuity
import IGBlueprint.Lib.N29_2ExteriorCorrection
import IGBlueprint.Lib.N24_3TransitionLimit

set_option autoImplicit false
noncomputable section
open Set Filter Topology Metric
namespace IGBlueprint.Lib.N24_3
open IGBlueprint N21_3 N29_2 InteractingSLE

/-- Both actual normalized exterior logarithms converge under
Hausdorff kernel convergence of the retained hulls, including moving
interior evaluation points. -/
theorem exterior_logs_moving_limit {e : ℕ→ PlaneRay} {e₀ : PlaneRay}
    {s : ℕ→ℝ} {s₀ : ℝ} (hs : Tendsto s atTop (𝓝 s₀))
    (hf : ∀ n,reciprocalDisk ((e n).trace (s n)) (s n) ((e n).inv (s n)))
    (hf₀ : reciprocalDisk (e₀.trace s₀) s₀ (e₀.inv s₀))
    (hK : IsCompact (e₀.trace s₀))
    (hH : HConv (fun n=>(e n).trace (s n)) (e₀.trace s₀))
    {w : ℕ→ℂ} {w₀ : ℂ} (hw₀ : w₀∈D) (hwlim : Tendsto w atTop (𝓝 w₀)) :
    Tendsto (fun n=>extQ (e n) (s n) (w n)) atTop (𝓝 (extQ e₀ s₀ w₀)) ∧
    Tendsto (fun n=>extL (e n) (s n) (w n)) atTop (𝓝 (extL e₀ s₀ w₀)) := by
  let R := (‖w₀‖+1)/2
  have hR : 0<R := by dsimp [R];linarith [norm_nonneg w₀]
  have hR1 : R<1 := by dsimp [R];linarith [mem_ball_zero_iff.1 hw₀]
  let K := closedBall (0:ℂ) R
  have hKD : K⊆D := closedBall_subset_ball hR1
  have hwK : w₀∈K := mem_closedBall_zero_iff.2 (by dsimp [R];linarith [mem_ball_zero_iff.1 hw₀])
  have hwK' : ∀ᶠ n in atTop,w n∈K := hwlim.eventually
    (closedBall_mem_nhds_of_mem (mem_ball_zero_iff.2 (by dsimp [R];linarith [mem_ball_zero_iff.1 hw₀])))
  have hflim := tendstoLocallyUniformlyOn_recipChart hf hf₀
    (fun n=>zero_mem_trace (e n) (s n)) (zero_mem_trace e₀ s₀) hK hH
  have hfd (n : ℕ) := differentiableOn_recipChart (hf n) (zero_mem_trace (e n) (s n))
  have hf₀d := differentiableOn_recipChart hf₀ (zero_mem_trace e₀ s₀)
  have hu := (tendstoLocallyUniformlyOn_iff_forall_isCompact isOpen_ball).1 hflim K hKD
    (isCompact_closedBall _ _)
  have hdu := (tendstoLocallyUniformlyOn_iff_forall_isCompact isOpen_ball).1
    (hflim.deriv (Eventually.of_forall hfd) isOpen_ball) K hKD (isCompact_closedBall _ _)
  have hqu := tendstoUniformlyOn_dslope hR hR1 hfd hf₀d hu
  have hscale : Tendsto (fun n=>(Real.exp (s n):ℂ)) atTop (𝓝 (Real.exp s₀:ℂ)) :=
    (Complex.continuous_ofReal.comp Real.continuous_exp).continuousAt.tendsto.comp hs
  obtain ⟨Mq,hMq⟩ := (isCompact_closedBall (0:ℂ) R).exists_bound_of_continuousOn
    (((Complex.differentiableOn_dslope (ball_mem_nhds 0 one_pos)).2 hf₀d).continuousOn.mono hKD)
  obtain ⟨Ml,hMl⟩ := (isCompact_closedBall (0:ℂ) R).exists_bound_of_continuousOn
    ((hf₀d.deriv isOpen_ball).continuousOn.mono hKD)
  have hQlim : TendstoUniformlyOn (fun n=>denQ (e n) (s n)) (denQ e₀ s₀) atTop K := by
    have h := tendstoUniformlyOn_const_mul_add hMq hqu hscale
      (tendsto_const_nhds : Tendsto (fun _ : ℕ=>(0:ℂ)) atTop (𝓝 0))
    simp only [add_zero] at h
    exact h
  have hLlim : TendstoUniformlyOn (fun n=>denL (e n) (s n)) (denL e₀ s₀) atTop K := by
    have h := tendstoUniformlyOn_const_mul_add hMl hdu hscale
      (tendsto_const_nhds : Tendsto (fun _ : ℕ=>(0:ℂ)) atTop (𝓝 0))
    simp only [add_zero] at h
    exact h
  have hQ (a : PlaneRay) (u : ℝ) (hh : reciprocalDisk (a.trace u) u (a.inv u)) :
      ContinuousOn (fun z=> -extQ a u z) K ∧ -extQ a u 0=0 ∧
      ∀ z∈K,Complex.exp (-extQ a u z)=denQ a u z := by
    refine ⟨((differentiableOn_extDisc hh (extLog_Q_spec hh).1 (extLog_Q_spec hh).2.1).continuousOn.mono hKD).neg,
      by simp [extQ,extDisc_zero],?_⟩
    intro z hz
    rw [Complex.exp_neg,exp_extQ_eq hh (hKD hz),inv_inv]
  have hL (a : PlaneRay) (u : ℝ) (hh : reciprocalDisk (a.trace u) u (a.inv u)) :
      ContinuousOn (fun z=> -extL a u z) K ∧ -extL a u 0=0 ∧
      ∀ z∈K,Complex.exp (-extL a u z)=denL a u z := by
    refine ⟨((differentiableOn_extDisc hh (extLog_L_spec hh).1 (extLog_L_spec hh).2.1).continuousOn.mono hKD).neg,
      by simp [extL,extDisc_zero],?_⟩
    intro z hz
    rw [Complex.exp_neg,exp_extL_eq hh (hKD hz),inv_inv]
  have hq := normalized_log_moving_limit hR (fun n=>(hQ _ _ (hf n)).1) (hQ _ _ hf₀).1
    (fun n=>(hQ _ _ (hf n)).2.1) (hQ _ _ hf₀).2.1
    (fun n=>(hQ _ _ (hf n)).2.2) (hQ _ _ hf₀).2.2 hQlim hwK' hwK hwlim
  have hl := normalized_log_moving_limit hR (fun n=>(hL _ _ (hf n)).1) (hL _ _ hf₀).1
    (fun n=>(hL _ _ (hf n)).2.1) (hL _ _ hf₀).2.1
    (fun n=>(hL _ _ (hf n)).2.2) (hL _ _ hf₀).2.2 hLlim hwK' hwK hwlim
  exact ⟨by simpa only [neg_neg] using hq.neg,by simpa only [neg_neg] using hl.neg⟩

end IGBlueprint.Lib.N24_3
