import IGBlueprint.Lib.N25_6AngularDerivative

set_option autoImplicit false
noncomputable section
open Set Filter Topology Metric Complex
open scoped Real
namespace IGBlueprint.Lib.N25_6
open IGBlueprint IGBlueprint.Lib InteractingSLE QuantumZipper

/-- Continue both disk arguments from the actual absolute driver
and its positive angular derivative at the reflected launch. -/
theorem calibrated_launch_arguments {g G : ℂ→ℂ} {r W : ℝ} (hr : 0<r)
    (hg : DifferentiableOn ℂ g H) (hgi : InjOn g H)
    (hgn : ∀ w∈H,g w≠0) (hgm : MapsTo g H (ball 0 1))
    (hG : DifferentiableOn ℂ G (ball 0 r)) (hGe : EqOn G g (ball 0 r∩H))
    (hGr : ∀ w∈ball 0 r,w.im=0→‖G w‖=1) (hG0 : G 0=cis W) :
    ∃ ε>0,ε≤r∧∃ δ θ δ₀ θ₀ : ℂ→ℝ,
      ContinuousOn δ H∧(∀ w∈H,ArgOf (δ w) (g w))∧Lift H g θ∧
      ContinuousOn δ₀ (ball 0 ε)∧ContinuousOn θ₀ (ball 0 ε)∧
      δ₀ 0=W∧θ₀ 0=W+π/2∧
      (∀ w∈ball 0 ε,ArgOf (δ₀ w) (G w))∧
      (∀ w∈ball 0 ε,ArgOf (θ₀ w) (deriv G w))∧
      EqOn δ δ₀ (ball 0 ε∩H)∧EqOn θ θ₀ (ball 0 ε∩H)∧
      (∀ t∈Ioo (-ε) ε,θ₀ t=δ₀ t+π/2) := by
  have hGm : MapsTo G (ball 0 r∩H) (ball 0 1) := fun w hw=>by rw [hGe hw];exact hgm hw.2
  have hGi : InjOn G (ball 0 r∩H) := by
    intro u hu v hv he;rw [hGe hu,hGe hv] at he;exact hgi hu.2 hv.2 he
  obtain ⟨d,hd,hder⟩:=disk_angular_derivative_at_zero hr hG hGr hGm hGi
  have hG0n : G 0≠0 := by rw [hG0];exact Complex.exp_ne_zero _
  have hd0n : deriv G 0≠0 := by
    rw [hder]
    exact mul_ne_zero
      (mul_ne_zero (Complex.ofReal_ne_zero.2 hd.ne') Complex.I_ne_zero) hG0n
  have hGdc : ContinuousOn (deriv G) (ball 0 r):=(hG.analyticOnNhd isOpen_ball).deriv.continuousOn
  obtain ⟨d₀,hd₀,hdGn⟩:=Metric.eventually_nhds_iff.1
    ((hG.continuousOn.continuousAt (ball_mem_nhds 0 hr)).eventually_ne hG0n)
  obtain ⟨d₁,hd₁,hdGdn⟩:=Metric.eventually_nhds_iff.1
    ((hGdc.continuousAt (ball_mem_nhds 0 hr)).eventually_ne hd0n)
  let ε:=min r (min d₀ d₁)/2
  have hε : 0<ε:=half_pos (lt_min hr (lt_min hd₀ hd₁))
  have hεr : ε≤r:=by dsimp [ε];linarith [min_le_left r (min d₀ d₁)]
  have hsub : ball (0:ℂ) ε⊆ball 0 r:=ball_subset_ball hεr
  have hGn : ∀ z∈ball (0:ℂ) ε,G z≠0:=fun z hz=>hdGn
    (ball_subset_ball (by dsimp [ε];linarith [min_le_right r (min d₀ d₁),min_le_left d₀ d₁]) hz)
  have hGdn : ∀ z∈ball (0:ℂ) ε,deriv G z≠0:=fun z hz=>hdGdn
    (ball_subset_ball (by dsimp [ε];linarith [min_le_right r (min d₀ d₁),min_le_right d₀ d₁]) hz)
  have hWarg : ArgOf W (G 0) := by
    rw [hG0]
    exact ⟨Complex.exp_ne_zero _,by rw [show ‖cis W‖=1 from Complex.norm_exp_ofReal_mul_I _,Complex.ofReal_one,one_mul]⟩
  have hIarg : ArgOf (π/2) I := by rw [←Complex.arg_I];exact N4_2.argOf_arg Complex.I_ne_zero
  have hTarg : ArgOf (W+π/2) (deriv G 0) := by
    rw [hder]
    convert N4_5X.argOf_mul (N4_5X.argOf_mul (N4_5X.argOf_pos hd) hIarg) hWarg using 1 <;> ring
  have hGed : EqOn (deriv G) (deriv g) (ball 0 ε∩H) := by
    intro w hw
    have hloc : G=ᶠ[𝓝 w] g := by
      filter_upwards [(isOpen_ball.inter isOpen_H).mem_nhds ⟨hsub hw.1,hw.2⟩] with u hu
      exact hGe hu
    exact hloc.deriv_eq
  have hgdc : ContinuousOn (deriv g) H := (hg.analyticOnNhd isOpen_H).deriv.continuousOn
  have hgdn : ∀ w∈H,deriv g w≠0:=fun w hw=>QuantumZipper.CA.deriv_ne_zero_of_injOn isOpen_H hg hgi hw
  obtain ⟨δ,δ₀,hδ,hδarg,hδ₀,hδ0,hδ₀arg,hδe⟩:=exists_argument_with_collar hε hg.continuousOn hgn
    (hG.continuousOn.mono hsub) hGn (hGe.mono (inter_subset_inter_left _ hsub)) hWarg
  obtain ⟨θ,θ₀,hθ,hθarg,hθ₀,hθ0,hθ₀arg,hθe⟩:=exists_argument_with_collar hε hgdc hgdn
    (hGdc.mono hsub) hGdn hGed hTarg
  have hder' : ∀ t∈Ioo (-ε) ε,∃ d : ℝ,0<d∧deriv G t=(d:ℂ)*I*G t := by
    intro t ht
    exact disk_angular_derivative hG hGr hGm hGi
      (show t∈Ioo (-r) r from ⟨by linarith [ht.1],ht.2.trans_le hεr⟩)
  exact ⟨ε,hε,hεr,δ,θ,δ₀,θ₀,hδ,hδarg,⟨hθ,hθarg⟩,hδ₀,hθ₀,hδ0,hθ0,
    hδ₀arg,hθ₀arg,hδe,hθe,collar_argument_difference hε hδ₀ hθ₀ hδ₀arg hθ₀arg hδ0 hθ0 hder'⟩

end IGBlueprint.Lib.N25_6
