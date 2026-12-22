import IGBlueprint.Lib.N25_6RealCollarLift
import IGBlueprint.Lib.N25_6FiniteReceiving

set_option autoImplicit false
noncomputable section
open Set Filter Topology Metric Complex
namespace IGBlueprint.Lib.N25_6
open IGBlueprint IGBlueprint.Lib QuantumZipper N5_3LiftDivide N5_3LiftBase

/-- A full normalized angle at a reflected receiving point is the
same real value on both neighboring real banks. The derivative is
positive real there, and the continuous lift retains its full turn. -/
theorem receiving_bank_angle {f F : ℂ→ℂ} {α : ℂ→ℝ} {x r a : ℝ} (hr : 0<r)
    (hα : Lift H f α) (hF : DifferentiableOn ℂ F (ball (x:ℂ) r))
    (hFe : EqOn F f (ball (x:ℂ) r∩H))
    (hFd : ∀ w∈ball (x:ℂ) r,w.im=0→0<(deriv F w).re∧(deriv F w).im=0)
    (hlim : Tendsto α (𝓝[H] (x:ℂ)) (𝓝 a)) :
    ∃ ε>0,ε≤r∧∀ t∈Ioo (x-ε) (x+ε),Tendsto α (𝓝[H] (t:ℂ)) (𝓝 a) := by
  have hc : ContinuousOn (deriv F) (ball (x:ℂ) r) :=
    (hF.analyticOnNhd isOpen_ball).deriv.continuousOn
  obtain ⟨d,hd,hpos⟩:=Metric.eventually_nhds_iff.1
    ((continuous_re.tendsto _).comp (hc.continuousAt (ball_mem_nhds _ hr)).tendsto |>.eventually
      (Ioi_mem_nhds (hFd _ (mem_ball_self hr) (by simp)).1))
  let ε:=min r d/2
  have hε : 0<ε:=half_pos (lt_min hr hd)
  have hεr : ε≤r:=by dsimp [ε];linarith [min_le_left r d]
  have hεd : ε≤d:=by dsimp [ε];linarith [min_le_right r d]
  let D:=ball (x:ℂ) ε∩H
  let b:=fun w=>Complex.arg (deriv F w)
  have hb : ContinuousOn b (ball (x:ℂ) ε) := continuousOn_arg.comp
    (hc.mono (ball_subset_ball hεr)) fun w hw=>mem_slitPlane_iff.2 (Or.inl (hpos (ball_subset_ball hεd hw)))
  have hD : IsPreconnected D:=((convex_ball (x:ℂ) ε).inter (convex_halfSpace_im_gt (0:ℝ))).isPreconnected
  have hde : EqOn (deriv F) (deriv f) D := fun w hw=>
    (eventuallyEq_of_mem ((isOpen_ball.inter isOpen_H).mem_nhds
      ⟨ball_subset_ball hεr hw.1,hw.2⟩) hFe).deriv_eq
  have hturn (w:ℂ) (hw:w∈D) : ArgOf (α w-b w) 1 := by
    have hn:= (hα.2 w hw.2).1
    have he:=argOf_quotient (hα.2 w hw.2) (N4_2.argOf_arg (show deriv F w≠0 by rwa [hde hw]))
    have hb' : b w=(deriv f w).arg := by show (deriv F w).arg=_; rw [hde hw]
    rw [hb']
    rw [hde hw,div_self hn] at he
    exact he
  have hxcl : (x:ℂ)∈closure D := by
    exact isOpen_ball.inter_closure ⟨mem_ball_self hε,by rw [show closure H=QuantumZipper.Hbar from QuantumZipper.CA.Car.closure_H_eq_Hbar];simp [Hbar]⟩
  obtain ⟨w,hw⟩:=closure_nonempty_iff.1 ⟨_,hxcl⟩
  let A:=α w-b w
  have he:=arg_lifts_eqOn hD ((hα.1.mono inter_subset_right).sub (hb.mono inter_subset_left))
    (continuousOn_const (c:=A)) hturn (fun _ _=>hturn w hw) hw rfl
  have hreal (t:ℝ) (ht:(t:ℂ)∈ball (x:ℂ) ε) : b t=0 := by
    obtain ⟨hp,hi⟩:=hFd _ (ball_subset_ball hεr ht) (by simp)
    have he : deriv F t=((deriv F t).re:ℂ):=Complex.ext rfl (by simp [hi])
    change Complex.arg (deriv F t)=0
    rw [he,Complex.arg_ofReal_of_nonneg hp.le]
  have hbL (t:ℝ) (ht:(t:ℂ)∈ball (x:ℂ) ε) : Tendsto b (𝓝[H] (t:ℂ)) (𝓝 0) :=
    hreal t ht ▸ ((hb.continuousAt (isOpen_ball.mem_nhds ht)).tendsto.mono_left nhdsWithin_le_nhds)
  have hconst (t:ℝ) (ht:(t:ℂ)∈ball (x:ℂ) ε) :
      Tendsto (fun w=>α w-b w) (𝓝[H] (t:ℂ)) (𝓝 A) := by
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [self_mem_nhdsWithin,nhdsWithin_le_nhds (isOpen_ball.mem_nhds ht)] with z hz hzB
    exact (he ⟨hzB,hz⟩).symm
  haveI : NeBot (𝓝[H] (x:ℂ)) := mem_closure_iff_nhdsWithin_neBot.1 (closure_mono inter_subset_right hxcl)
  have hA : A=a:= by simpa using tendsto_nhds_unique (hconst x (mem_ball_self hε)) (hlim.sub (hbL x (mem_ball_self hε)))
  refine ⟨ε,hε,hεr,?_⟩
  intro t ht
  have htB : (t:ℂ)∈ball (x:ℂ) ε := by
    rw [mem_ball,dist_eq_norm,←Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs,abs_lt]
    constructor <;> linarith [ht.1,ht.2]
  have h:=(hconst t htB).add (hbL t htB)
  rw [hA,add_zero] at h
  exact h.congr (fun z=>by ring)

end IGBlueprint.Lib.N25_6
