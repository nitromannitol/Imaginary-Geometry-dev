import IGBlueprint.Lib.N27_5CommonInverseRead
import IGBlueprint.Lib.N27_2Turn
import IGBlueprint.Lib.N5_3LiftBase
import IGBlueprint.Lib.ArcTurn
import IGBlueprint.Lib.N4_5

/-! Transport the literal real derivative lift between the common
gate and one earlier protected bank. A positive reflected
transition fixes one integer on the entire collar, hence the
difference of the two grounded lift reads has the same real limit
on both flanks of its starting point. -/

set_option autoImplicit false
noncomputable section
open Set Filter Topology Metric Complex
open scoped Classical

namespace IGBlueprint.Lib.N27_5GateTurnTransport

/-- The integer difference of the grounded lifts is fixed on one
common connected interior collar. At every real point of the collar,
the positive transition has principal argument tending to zero. -/
theorem protected_turn_transport {F f T : ℂ→ℂ} {a b : ℂ→ℝ} {r : ℝ}
    (hr : 0<r) (hF : DifferentiableOn ℂ F H)
    (ha : Lift H F a) (hb : Lift (halfDisk r) f b)
    (hT : DifferentiableOn ℂ T (ball (0:ℂ) r))
    (hEq : EqOn (F∘T) f (halfDisk r))
    (hMap : MapsTo T (halfDisk r) H)
    (hReal : ∀ z∈ball (0:ℂ) r,z.im=0→(T z).im=0)
    (hPos : 0<(deriv T 0).re) :
    ∃ δ>0,δ<r ∧ ∃ j : ℤ,
      (∀ z∈halfDisk δ,b z-a (T z)=(deriv T z).arg+(j:ℝ)*fullTurn) ∧
      ∀ x : ℝ,(x:ℂ)∈ball (0:ℂ) δ→
        Tendsto (fun z=>b z-a (T z)) (𝓝[H] (x:ℂ)) (𝓝 ((j:ℝ)*fullTurn)) := by
  have hdc := (hT.analyticOnNhd isOpen_ball).deriv.continuousOn
  have hEvent := (continuous_re.continuousAt.comp
    (hdc.continuousAt (ball_mem_nhds _ hr))).tendsto.eventually (Ioi_mem_nhds hPos)
  obtain ⟨ρ,hρ,hρpos⟩ := Metric.eventually_nhds_iff.1 hEvent
  let δ := min r ρ/2
  have hδ : 0<δ := by dsimp [δ];positivity
  have hδr : δ<r := by dsimp [δ];linarith [min_le_left r ρ]
  have hδρ : δ<ρ := by dsimp [δ];linarith [min_le_right r ρ]
  let V := halfDisk δ
  have hsub : V⊆halfDisk r := fun z hz=>⟨hz.1,ball_subset_ball hδr.le hz.2⟩
  have hVo : IsOpen V := QuantumZipper.isOpen_H.inter isOpen_ball
  have hVc : IsPreconnected V :=
    ((convex_halfSpace_gt Complex.imLm.isLinear 0).inter (convex_ball _ _)).isPreconnected
  have hbr (z : ℂ) (hz : z∈ball (0:ℂ) δ) : 0<(deriv T z).re :=
    hρpos (ball_subset_ball hδρ.le hz)
  let c (z : ℂ) := (deriv T z).arg
  have hc : ContinuousOn c V :=
    continuousOn_arg.comp (hdc.mono (inter_subset_right.trans (ball_subset_ball hδr.le)))
      (fun z hz=>Or.inl (hbr z hz.2))
  have hca : ContinuousOn (fun z=>a (T z)+c z) V :=
    (ha.1.comp (hT.continuousOn.mono (inter_subset_right.trans (ball_subset_ball hδr.le)))
      (hMap.mono_left hsub)).add hc
  have hDeriv (z : ℂ) (hz : z∈V) :
      deriv f z=deriv F (T z)*deriv T z := by
    rw [←((hEq.mono hsub).deriv hVo hz)]
    exact (((hF.differentiableAt (QuantumZipper.isOpen_H.mem_nhds (hMap (hsub hz)))).hasDerivAt)
      .comp z ((hT.differentiableAt (isOpen_ball.mem_nhds (ball_subset_ball hδr.le hz.2))).hasDerivAt)).deriv
  have hArg (z : ℂ) (hz : z∈V) : ArgOf (a (T z)+c z) (deriv f z) := by
    rw [hDeriv z hz]
    exact N27_2.arg_mul (ha.2 _ (hMap (hsub hz)))
      (N4_2.argOf_arg (fun he=>(hbr z hz.2).ne' (by simp [he])))
  let z₀ : ℂ := ((δ/2:ℝ):ℂ)*I
  have hz₀ : z₀∈V := by
    refine ⟨?_,?_⟩
    · change 0<z₀.im
      simp [z₀,show 0<δ/2 by positivity]
    · rw [mem_ball_zero_iff,z₀,norm_mul,norm_I,mul_one,norm_real,Real.norm_eq_abs,abs_of_pos (by positivity)]
      linarith
  obtain ⟨j,hj⟩ := ArcTurn.argOf_sub (hb.2 _ (hsub hz₀)) (hArg z₀ hz₀)
  have hPeriod (v : ℝ) : cis (v+(j:ℝ)*fullTurn)=cis v := by
    unfold cis fullTurn
    rw [show ((v+(j:ℝ)*(2*Real.pi):ℝ):ℂ)*I =
        (v:ℂ)*I+(j:ℂ)*(2*Real.pi*I) by push_cast;ring,
      Complex.exp_add,Complex.exp_int_mul_two_pi_mul_I,mul_one]
  have hShift (z : ℂ) (hz : z∈V) :
      ArgOf (a (T z)+c z+(j:ℝ)*fullTurn) (deriv f z) := by
    unfold ArgOf
    rw [hPeriod]
    exact hArg z hz
  have hBranch := N5_3LiftBase.arg_lifts_eqOn hVc (hb.1.mono hsub)
    (hca.add continuousOn_const) (fun z hz=>hb.2 _ (hsub hz)) hShift hz₀ (by linarith)
  have hConst (z : ℂ) (hz : z∈V) : b z-a (T z)=c z+(j:ℝ)*fullTurn := by
    have h := hBranch hz
    linarith
  refine ⟨δ,hδ,hδr,j,hConst,?_⟩
  intro x hx
  have hxr := ball_subset_ball hδr.le hx
  have hIm : (deriv T x).im=0 := by
    apply N4_5.im_deriv_eq_zero ((hT.differentiableAt (isOpen_ball.mem_nhds hxr)).hasDerivAt)
    filter_upwards [continuous_ofReal.tendsto x |>.eventually (isOpen_ball.mem_nhds hxr)] with t ht
    exact hReal _ ht (by simp)
  have hc0 : c x=0 := by
    have he : deriv T x=((deriv T x).re:ℂ) := by apply Complex.ext <;> simp [hIm]
    dsimp [c]
    rw [he]
    exact Complex.arg_ofReal_of_nonneg (hbr _ hx).le
  have hlim : Tendsto c (𝓝[H] (x:ℂ)) (𝓝 0) := by
    rw [←hc0]
    exact ((continuousAt_arg (Or.inl (hbr _ hx))).comp
      (hdc.continuousAt (isOpen_ball.mem_nhds hxr))).tendsto.mono_left nhdsWithin_le_nhds
  have hlim' := hlim.add (tendsto_const_nhds (x:=(j:ℝ)*fullTurn))
  rw [zero_add] at hlim'
  refine hlim'.congr' ?_
  filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (isOpen_ball.mem_nhds hx)] with z hzH hzB
  exact (hConst z ⟨hzH,hzB⟩).symm

end IGBlueprint.Lib.N27_5GateTurnTransport

#print axioms IGBlueprint.Lib.N27_5GateTurnTransport.protected_turn_transport
