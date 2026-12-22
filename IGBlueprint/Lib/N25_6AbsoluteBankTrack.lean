import IGBlueprint.Lib.ArcTurn
import QuantumZipper.Proofs.Complex.CaraBdry
import IGBlueprint.Lib.N25_6CircleBankInjective
import IGBlueprint.Lib.N25_6CollarLift
import IGBlueprint.Lib.N29_1TurnConstant

set_option autoImplicit false
noncomputable section
open Set Filter Topology Metric Complex
namespace IGBlueprint.Lib.N25_6
open IGBlueprint IGBlueprint.Lib N5_3LiftBase N5_3LiftDivide

/-- A continuous argument of a nonzero function on the upper half
plane extends through every analytic nonzero collar, with its actual
real branch pinned at any common interior point. -/
theorem extend_argument_collar {g G : ℂ→ℂ} {a : ℂ→ℝ} {x r : ℝ} (hr : 0<r)
    (ha : ContinuousOn a H) (harg : ∀ z∈H,ArgOf (a z) (g z))
    (hG : ContinuousOn G (ball (x:ℂ) r)) (hGn : ∀ z∈ball (x:ℂ) r,G z≠0)
    (hGe : EqOn G g (ball (x:ℂ) r∩H)) :
    ∃ b : ℂ→ℝ,ContinuousOn b (ball (x:ℂ) r)∧
      (∀ z∈ball (x:ℂ) r,ArgOf (b z) (G z))∧
      EqOn a b (ball (x:ℂ) r∩H) ∧
      ∀ t:ℝ,(t:ℂ)∈ball (x:ℂ) r→Tendsto a (𝓝[H] (t:ℂ)) (𝓝 (b t)) := by
  let z:=(x:ℂ)+((r/2:ℝ):ℂ)*I
  have hz : z∈ball (x:ℂ) r∩H := by
    refine ⟨?_,?_⟩
    · rw [mem_ball,dist_eq_norm]
      dsimp [z]
      rw [add_sub_cancel_left,norm_mul,norm_I,mul_one,norm_real,Real.norm_eq_abs,abs_of_pos (half_pos hr)]
      linarith
    · change 0<z.im
      simpa [z] using half_pos hr
  have hzarg : ArgOf (a z) (G z):=by rw [hGe hz];exact harg z hz.2
  obtain ⟨b,hb,hb0,hbarg⟩:=exists_arg_lift_convex (convex_ball (x:ℂ) r) hG hGn hz.1 hzarg
  have he:=arg_lifts_eqOn ((convex_ball (x:ℂ) r).inter InteractingSLE.convex_H).isPreconnected
    (ha.mono inter_subset_right) (hb.mono inter_subset_left) (fun w hw=>harg w hw.2)
    (fun w hw=>by rw [←hGe hw];exact hbarg w hw.1) hz hb0.symm
  refine ⟨b,hb,hbarg,he,?_⟩
  intro t ht
  refine ((hb.continuousAt (isOpen_ball.mem_nhds ht)).tendsto.mono_left nhdsWithin_le_nhds).congr' ?_
  filter_upwards [self_mem_nhdsWithin,nhdsWithin_le_nhds (isOpen_ball.mem_nhds ht)] with w hw hwB
  exact (he ⟨hwB,hw⟩).symm

/-- A non-repeating positive circular bank carries the argument from
its driver through strictly less than one complete turn. -/
theorem positive_bank_turn {a : ℝ→ℝ} {W R : ℝ} (hR : 0<R)
    (ha : ContinuousOn a (Icc 0 R)) (ha₀ : a 0=W)
    (hi : InjOn (cis∘a) (Icc 0 R))
    (hpositive : ∀ᶠ t:ℝ in 𝓝[>] (0:ℝ),W<a t) :
    ∀ t∈Ioc 0 R,a t-W∈Ioo 0 fullTurn := by
  have h0 : (0:ℝ)∈Icc 0 R:=⟨le_rfl,hR.le⟩
  intro t ht
  have ht' : t∈Icc 0 R:=⟨ht.1.le,ht.2⟩
  have hne (u:ℝ) (hu:u∈Ioc 0 R) : cis (a u)≠cis W := by
    intro h
    have h' : (cis∘a) u=(cis∘a) 0:=by simpa [Function.comp_apply,ha₀] using h
    exact hu.1.ne' (hi ⟨hu.1.le,hu.2⟩ h0 h')
  constructor
  · by_contra! h
    have hle : a t≤W:=by linarith
    have hlt : a t<W:=lt_of_le_of_ne hle (fun he=>hne t ht (congrArg cis he))
    obtain ⟨u,hu,huPos⟩:=(Filter.Eventually.and (show ∀ᶠ u in 𝓝[>] (0:ℝ),u∈Ioo 0 t from Ioo_mem_nhdsGT ht.1) hpositive).exists
    have hu' : u∈Icc 0 R:=⟨hu.1.le,hu.2.le.trans ht.2⟩
    obtain ⟨v,hv,hvEq⟩:=intermediate_value_Icc' hu.2.le (ha.mono (Icc_subset_Icc_left hu'.1 |>.trans (Icc_subset_Icc_right ht.2))) ⟨hlt.le,huPos.le⟩
    exact hne v ⟨hu.1.trans_le hv.1,hv.2.trans ht.2⟩ (congrArg cis hvEq)
  · by_contra! h
    have hfull : W+fullTurn≤a t:=by linarith
    obtain ⟨u,hu,huEq⟩:=intermediate_value_Icc ht.1.le
      (ha.mono (Icc_subset_Icc_right ht.2)) ⟨by rw [ha₀];unfold fullTurn;linarith [Real.pi_pos],hfull⟩
    have hu₀ : 0<u:=by
      refine lt_of_le_of_ne hu.1 (fun he=>?_)
      rw [←he,ha₀] at huEq
      unfold fullTurn at huEq;linarith [Real.pi_pos]
    apply hne u ⟨hu₀,hu.2.trans ht.2⟩
    rw [huEq,N21_2.cis_add]
    simp [fullTurn,cis]

end IGBlueprint.Lib.N25_6

namespace IGBlueprint.Lib.N25_6
open IGBlueprint IGBlueprint.Lib QuantumZipper

/-- At an arbitrary point of a reflected real bank the angular
velocity is positive, by translation of the local disk access. -/
theorem reflected_bank_derivative {G : ℂ→ℂ} {x r : ℝ} (hr : 0<r)
    (hG : DifferentiableOn ℂ G (ball (x:ℂ) r))
    (hGr : ∀ w∈ball (x:ℂ) r,w.im=0→‖G w‖=1)
    (hGm : MapsTo G (ball (x:ℂ) r∩H) (ball 0 1))
    (hGi : InjOn G (ball (x:ℂ) r∩H)) :
    ∃ d:ℝ,0<d∧deriv G x=(d:ℂ)*I*G x := by
  let K:=fun w=>G ((x:ℂ)+w)
  have hmaps : MapsTo (fun w:ℂ=>(x:ℂ)+w) (ball 0 r) (ball (x:ℂ) r) := by
    intro w hw
    rwa [mem_ball,dist_eq_norm,add_sub_cancel_left,←mem_ball_zero_iff]
  have hmapsH : MapsTo (fun w:ℂ=>(x:ℂ)+w) (ball 0 r∩H) (ball (x:ℂ) r∩H) :=
    fun w hw=>⟨hmaps hw.1,by show 0<((x:ℂ)+w).im; rw [add_im,ofReal_im,zero_add]; exact hw.2⟩
  obtain ⟨d,hd,hder⟩:=disk_angular_derivative_at_zero hr
    (hG.comp ((differentiableOn_const _).add differentiableOn_id) hmaps)
    (fun w hw hi=>hGr _ (hmaps hw) (by simp [add_im,hi])) (hGm.comp hmapsH)
    (fun w hw z hz he=>add_left_cancel (hGi (hmapsH hw) (hmapsH hz) he))
  have he : deriv K 0=deriv G x := by
    have h1 : HasDerivAt G (deriv G x) ((x:ℂ)+id (0:ℂ)) := by
      rw [id,add_zero]; exact (hG.differentiableAt (ball_mem_nhds _ hr)).hasDerivAt
    have h:=h1.comp (0:ℂ) ((hasDerivAt_id (0:ℂ)).const_add (x:ℂ))
    exact (show deriv K 0=deriv G x*1 from h.deriv).trans (mul_one _)
  have he' : deriv (fun w=>G ((x:ℂ)+w)) 0=deriv G x := he
  change deriv K 0=(d:ℂ)*I*K 0 at hder
  rw [he] at hder
  exact ⟨d,hd,by simpa [K] using hder⟩

/-- On a short neighborhood of any real bank point, both absolute
lifts have continuous boundary extensions, preserving their actual
value selected by the approach from the upper half-plane. -/
theorem local_bank_angle_read {g G : ℂ→ℂ} {x r : ℝ} (hr : 0<r)
    (hgi : InjOn g H) (hgm : MapsTo g H (ball 0 1))
    (hG : DifferentiableOn ℂ G (ball (x:ℂ) r))
    (hGe : EqOn G g (ball (x:ℂ) r∩H))
    (hGr : ∀ w∈ball (x:ℂ) r,w.im=0→‖G w‖=1)
    {δ θ : ℂ→ℝ} (hδ : ContinuousOn δ H) (hδa : ∀ w∈H,ArgOf (δ w) (g w))
    (hθ : Lift H g θ) :
    ∃ ε>0,ε≤r∧∃ a b : ℂ→ℝ,ContinuousOn a (ball (x:ℂ) ε)∧ContinuousOn b (ball (x:ℂ) ε)∧
      (∀ w∈ball (x:ℂ) ε,ArgOf (a w) (G w)∧ArgOf (b w) (deriv G w))∧
      (∀ t:ℝ,(t:ℂ)∈ball (x:ℂ) ε→Tendsto δ (𝓝[H] (t:ℂ)) (𝓝 (a t))∧
        Tendsto θ (𝓝[H] (t:ℂ)) (𝓝 (b t))) := by
  have hGm : MapsTo G (ball (x:ℂ) r∩H) (ball 0 1):=fun w hw=>by rw [hGe hw];exact hgm hw.2
  have hGi : InjOn G (ball (x:ℂ) r∩H):=fun w hw z hz he=>hgi hw.2 hz.2 ((hGe hw).symm.trans (he.trans (hGe hz)))
  obtain ⟨d,hd,hder⟩:=reflected_bank_derivative hr hG hGr hGm hGi
  have hG0 : G x≠0:=norm_ne_zero_iff.1 (by rw [hGr _ (mem_ball_self hr) (by simp)];norm_num)
  have hGd0 : deriv G x≠0:=by rw [hder]; exact mul_ne_zero (mul_ne_zero (Complex.ofReal_ne_zero.2 hd.ne') I_ne_zero) hG0
  have hGdc := (hG.analyticOnNhd isOpen_ball).deriv.continuousOn
  obtain ⟨r₀,hr₀,h₀⟩:=Metric.eventually_nhds_iff.1 ((hG.continuousOn.continuousAt (ball_mem_nhds _ hr)).eventually_ne hG0)
  obtain ⟨r₁,hr₁,h₁⟩:=Metric.eventually_nhds_iff.1 ((hGdc.continuousAt (ball_mem_nhds _ hr)).eventually_ne hGd0)
  let ε:=min r (min r₀ r₁)/2
  have hε : 0<ε:=by positivity
  have hεr : ε≤r:=by dsimp [ε];linarith [min_le_left r (min r₀ r₁)]
  have hε₀ : ε≤r₀:=by dsimp [ε];linarith [min_le_right r (min r₀ r₁),min_le_left r₀ r₁]
  have hε₁ : ε≤r₁:=by dsimp [ε];linarith [min_le_right r (min r₀ r₁),min_le_right r₀ r₁]
  have hSub:=ball_subset_ball (x:=(x:ℂ)) hεr
  have hDe : EqOn (deriv G) (deriv g) (ball (x:ℂ) ε∩H):=fun w hw=>
    (eventuallyEq_of_mem ((isOpen_ball.inter isOpen_H).mem_nhds ⟨hSub hw.1,hw.2⟩) hGe).deriv_eq
  obtain ⟨a,ha,haa,_,haL⟩:=extend_argument_collar hε hδ hδa (hG.continuousOn.mono hSub)
    (fun w hw=>h₀ (ball_subset_ball hε₀ hw)) (hGe.mono (inter_subset_inter_left _ hSub))
  obtain ⟨b,hb,hba,_,hbL⟩:=extend_argument_collar hε hθ.1 hθ.2 (hGdc.mono hSub)
    (fun w hw=>h₁ (ball_subset_ball hε₁ hw)) hDe
  exact ⟨ε,hε,hεr,a,b,ha,hb,fun w hw=>⟨haa w hw,hba w hw⟩,fun t ht=>⟨haL t ht,hbL t ht⟩⟩

end IGBlueprint.Lib.N25_6

namespace IGBlueprint.Lib.N25_6
open IGBlueprint IGBlueprint.Lib QuantumZipper

/-- On the whole uninterrupted right bank, the actual lifted disk
angle is its unique positive representative and the derivative
angle equals that representative plus π/2. Local reflections may
vary from point to point; the canonical limits patch continuously. -/
theorem absolute_right_bank_read {g : ℂ→ℂ} (hgi : InjOn g H)
    (hgm : MapsTo g H (ball 0 1)) {R W : ℝ} (hR : 0<R)
    {δ θ : ℂ→ℝ} (hδ : ContinuousOn δ H) (hδa : ∀ z∈H,ArgOf (δ z) (g z))
    (hθ : Lift H g θ)
    (hδ₀ : Tendsto δ (𝓝[H] (0:ℂ)) (𝓝 W))
    (hθ₀ : Tendsto θ (𝓝[H] (0:ℂ)) (𝓝 (W+Real.pi/2)))
    (hReflect : ∀ x∈Icc 0 R,∃ r>0,∃ G : ℂ→ℂ,
      DifferentiableOn ℂ G (ball (x:ℂ) r)∧EqOn G g (ball (x:ℂ) r∩H)∧
      (∀ w∈ball (x:ℂ) r,w.im=0→‖G w‖=1))
    (hpositive : ∀ᶠ t:ℝ in 𝓝[>] (0:ℝ),W<limUnder (𝓝[H] (t:ℂ)) δ) :
    ∃ a : ℝ,a-W∈Ioo 0 fullTurn∧
      Tendsto δ (𝓝[H] (R:ℂ)) (𝓝 a)∧
      Tendsto θ (𝓝[H] (R:ℂ)) (𝓝 (a+Real.pi/2)) := by
  let a (t:ℝ):=limUnder (𝓝[H] (t:ℂ)) δ
  let b (t:ℝ):=limUnder (𝓝[H] (t:ℂ)) θ
  have hbot (x:ℝ) : NeBot (𝓝[H] (x:ℂ)) := mem_closure_iff_nhdsWithin_neBot.1
    (by show (x:ℂ)∈closure {z:ℂ | 0<z.im}; rw [Complex.closure_setOfPred_lt_im];simp)
  have hloc (x:ℝ) (hx:x∈Icc 0 R) : ∃ r>0,∃ A B : ℂ→ℝ,
      ContinuousOn A (ball (x:ℂ) r)∧ContinuousOn B (ball (x:ℂ) r)∧
      ∀ t:ℝ,(t:ℂ)∈ball (x:ℂ) r→a t=A t∧b t=B t∧
        Tendsto δ (𝓝[H] (t:ℂ)) (𝓝 (a t))∧Tendsto θ (𝓝[H] (t:ℂ)) (𝓝 (b t)) := by
    obtain ⟨r,hr,G,hG,hGe,hGr⟩:=hReflect x hx
    obtain ⟨ε,hε,_,A,B,hA,hB,_,hL⟩:=local_bank_angle_read hr hgi hgm hG hGe hGr hδ hδa hθ
    refine ⟨ε,hε,A,B,hA,hB,?_⟩
    intro t ht
    haveI := hbot t
    have h:=hL t ht
    have ha : a t=A t:=h.1.limUnder_eq
    have hb : b t=B t:=h.2.limUnder_eq
    exact ⟨ha,hb,ha.symm ▸ h.1,hb.symm ▸ h.2⟩
  have ha : ContinuousOn a (Icc 0 R) := by
    intro x hx
    obtain ⟨r,hr,A,B,hA,hB,hL⟩:=hloc x hx
    have h := (hA.continuousAt (ball_mem_nhds _ hr)).comp continuous_ofReal.continuousAt
    have he : (fun t:ℝ=>A t)=ᶠ[𝓝 x] a := by
      filter_upwards [(continuous_ofReal.tendsto x).eventually (ball_mem_nhds _ hr)] with t ht
      exact (hL t ht).1.symm
    exact (h.congr_of_eventuallyEq he.symm).continuousWithinAt
  have hb : ContinuousOn b (Icc 0 R) := by
    intro x hx
    obtain ⟨r,hr,A,B,hA,hB,hL⟩:=hloc x hx
    have h := (hB.continuousAt (ball_mem_nhds _ hr)).comp continuous_ofReal.continuousAt
    have he : (fun t:ℝ=>B t)=ᶠ[𝓝 x] b := by
      filter_upwards [(continuous_ofReal.tendsto x).eventually (ball_mem_nhds _ hr)] with t ht
      exact (hL t ht).2.1.symm
    exact (h.congr_of_eventuallyEq he.symm).continuousWithinAt
  have h₀ : a 0=W ∧ b 0=W+Real.pi/2 := by
    haveI := hbot 0
    exact ⟨hδ₀.limUnder_eq,hθ₀.limUnder_eq⟩
  have hLocal (x:ℝ) (hx:x∈Icc 0 R) : ∃ r>0,∃ G : ℂ→ℂ,
      DifferentiableOn ℂ G (ball (x:ℂ) r)∧EqOn G g (ball (x:ℂ) r∩H)∧
      (∀ w∈ball (x:ℂ) r,w.im=0→‖G w‖=1)∧
      ArgOf (a x) (G x)∧ArgOf (b x) (deriv G x)∧
      (∃ d:ℝ,0<d∧deriv G x=(d:ℂ)*I*G x) := by
    obtain ⟨r,hr,G,hG,hGe,hGr⟩:=hReflect x hx
    obtain ⟨ε,hε,_,A,B,_,_,harg,hL⟩:=local_bank_angle_read hr hgi hgm hG hGe hGr hδ hδa hθ
    haveI:=hbot x
    have hlim:=hL x (mem_ball_self hε)
    have heA:a x=A x:=hlim.1.limUnder_eq
    have heB:b x=B x:=hlim.2.limUnder_eq
    have hGm : MapsTo G (ball (x:ℂ) r∩H) (ball 0 1):=fun z hz=>by rw [hGe hz];exact hgm hz.2
    have hGi : InjOn G (ball (x:ℂ) r∩H):=fun z hz w hw he=>hgi hz.2 hw.2 ((hGe hz).symm.trans (he.trans (hGe hw)))
    exact ⟨r,hr,G,hG,hGe,hGr,heA.symm ▸ (harg _ (mem_ball_self hε)).1,
      heB.symm ▸ (harg _ (mem_ball_self hε)).2,reflected_bank_derivative hr hG hGr hGm hGi⟩
  have hi : InjOn (cis∘a) (Icc 0 R) := by
    intro x hx y hy he
    obtain ⟨r,hr,G,hG,hGe,hGr,hGa,_,_⟩:=hLocal x hx
    obtain ⟨d,hd,J,hJ,hJe,hJr,hJa,_,_⟩:=hLocal y hy
    have h1 : G x=cis (a x):=by rw [hGa.2,hGr _ (mem_ball_self hr) (by simp),ofReal_one,one_mul]
    have h2 : J y=cis (a y):=by rw [hJa.2,hJr _ (mem_ball_self hd) (by simp),ofReal_one,one_mul]
    exact circle_bank_injective hgi hgm hr hd hG hJ hGe hJe hGr hJr (h1.trans (he.trans h2.symm))
  have hdiff (x:ℝ) (hx:x∈Icc 0 R) : ∃ n:ℤ,b x-a x-Real.pi/2=n*fullTurn := by
    obtain ⟨r,hr,G,hG,hGe,hGr,hGa,hGb,d,hd,hder⟩:=hLocal x hx
    have hI : ArgOf (Real.pi/2) I:=by rw [←Complex.arg_I];exact N4_2.argOf_arg Complex.I_ne_zero
    have harg : ArgOf (a x+Real.pi/2) (deriv G x) := by
      rw [hder]
      convert N4_5X.argOf_mul (N4_5X.argOf_mul (N4_5X.argOf_pos hd) hI) hGa using 1 <;> ring
    obtain ⟨n,hn⟩:=ArcTurn.argOf_sub hGb harg
    exact ⟨n,by linarith⟩
  have hR' : R∈Icc 0 R:=⟨hR.le,le_rfl⟩
  have hdiffEq := N29_1.connected_turn_constant isPreconnected_Icc ((hb.sub ha).sub continuousOn_const : ContinuousOn (fun t=>b t-a t-Real.pi/2) (Icc 0 R))
    hdiff hR' ⟨le_rfl,hR.le⟩
  have hBR : b R=a R+Real.pi/2:=by simp only [Pi.sub_apply] at hdiffEq; rw [h₀.1,h₀.2] at hdiffEq;linarith
  obtain ⟨r,hr,A,B,hA,hB,hL⟩:=hloc R hR'
  have hlim:=hL R (mem_ball_self hr)
  exact ⟨a R,positive_bank_turn hR ha h₀.1 hi hpositive R ⟨hR,le_rfl⟩,hlim.2.2.1,hBR ▸ hlim.2.2.2⟩

end IGBlueprint.Lib.N25_6
