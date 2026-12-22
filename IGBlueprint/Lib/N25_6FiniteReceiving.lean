import IGBlueprint.Lib.N25_6ReceivingCollar
import IGBlueprint.Lib.ArcTurn

set_option autoImplicit false
noncomputable section
open Set Filter Topology Complex Metric
open scoped Real
namespace IGBlueprint.Lib.N25_6
open IGBlueprint IGBlueprint.Lib N5_3LiftDivide

/-- The pole is moved to the finite real point 1 by the real Möbius
map, preserving the upper side. -/
def finiteReceive (w : ℂ) : ℂ := w/(1+w)

def poleReceive (v : ℂ) : ℂ := v/(1-v)

def poleReceiveLift (v : ℂ) : ℝ := -2*Complex.arg (1-v)

theorem poleReceive_mem_H {v : ℂ} (hv : v∈H) : poleReceive v∈H := by
  have hn : 1-v≠0 := fun h=>by have he:=congrArg Complex.im h;simp at he;linarith [show 0<v.im from hv]
  change 0<(v/(1-v)).im
  rw [Complex.div_im,←sub_div]
  refine div_pos ?_ (Complex.normSq_pos.2 hn)
  have hp : 0<v.im := hv
  simp only [sub_re,one_re,sub_im,one_im]
  nlinarith

theorem poleReceive_deriv {v : ℂ} (hv : v∈H) : HasDerivAt poleReceive (1/(1-v)^2) v := by
  have hn : 1-v≠0 := fun h=>by have he:=congrArg Complex.im h;simp at he;linarith [show 0<v.im from hv]
  convert (hasDerivAt_id v).div ((hasDerivAt_const v (1:ℂ)).sub (hasDerivAt_id v)) hn using 1
  all_goals first | rfl | (funext z;rfl) | (simp [id];try ring)

theorem poleReceive_lift : Lift H poleReceive poleReceiveLift := by
  refine ⟨(continuousOn_const.mul (Complex.continuousOn_arg.comp
    (continuous_const.sub continuous_id).continuousOn fun v hv=>mem_slitPlane_iff.2 (Or.inr (by
      simp;exact (ne_of_gt (show 0<v.im from hv)))))),?_⟩
  intro v hv
  have hn : 1-v≠0 := fun h=>by have he:=congrArg Complex.im h;simp at he;linarith [show 0<v.im from hv]
  have h := N4_2.argOf_arg hn
  have h1 := N4_5X.argOf_mul h h
  have he := argOf_quotient (N4_5X.argOf_pos (show 0<(1:ℝ) from zero_lt_one)) h1
  simp only [Complex.ofReal_one,←pow_two] at he
  rw [←(poleReceive_deriv hv).deriv] at he
  convert he using 1
  unfold poleReceiveLift
  ring

/-- No branch is lost when passing from the inverted receiving chart
to the finite coordinate. Both upper-half-plane arguments use their
principal values, while the original lower argument uses (-π,0). -/
theorem finite_inversion_arg {v : ℂ} (hv : v∈H) :
    Complex.arg ((v-1)/v)-Complex.arg (1-v)=π-Complex.arg v := by
  have hv0 : v≠0 := fun he=>by
      have hp : 0<v.im := hv
      rw [he] at hp
      simp at hp
  have hv1 : 1-v≠0 := fun h=>by have he:=congrArg Complex.im h;simp at he;linarith [show 0<v.im from hv]
  have hzH : 0<(((v-1)/v):ℂ).im := by
    rw [Complex.div_im,←sub_div]
    refine div_pos ?_ (Complex.normSq_pos.2 hv0)
    have hp : 0<v.im := hv
    simp only [sub_re,one_re,sub_im,one_im]
    nlinarith
  have hz0 : (v-1)/v≠0 := fun he=>by simpa [he] using hzH
  have h := N4_5X.argOf_mul (argOf_quotient (N4_2.argOf_arg hz0) (N4_2.argOf_arg hv1)) (N4_2.argOf_arg hv0)
  have he : ((v-1)/v)/(1-v)*v=(-1:ℂ) := by field_simp [hv0,hv1] <;> ring
  rw [he] at h
  have hn : ArgOf π (-1:ℂ) := by simpa [Complex.arg_neg_one] using N4_2.argOf_arg (by norm_num : (-1:ℂ)≠0)
  obtain ⟨j,hj⟩ := ArcTurn.argOf_sub h hn
  have h₁ := Complex.arg_lt_pi_iff.2 (Or.inr (ne_of_gt hzH))
  have h₂ := Complex.neg_pi_lt_arg (1-v)
  have h₃ := Complex.arg_lt_pi_iff.2 (Or.inr (ne_of_gt (show 0<v.im from hv)))
  have h₄ : 0≤Complex.arg ((v-1)/v) := le_of_not_gt fun h=>(not_lt_of_ge hzH.le) (Complex.arg_neg_iff.1 h)
  have h₅ : Complex.arg (1-v)<0 := Complex.arg_neg_iff.2 (by simp;exact hv)
  have h₆ : 0≤Complex.arg v := le_of_not_gt fun h=>(not_lt_of_ge (show 0≤v.im from hv.le)) (Complex.arg_neg_iff.1 h)
  have hJlo : (-1:ℝ)<j := by unfold fullTurn at hj; nlinarith [Real.pi_pos]
  have hJhi : (j:ℝ)<1 := by unfold fullTurn at hj; nlinarith [Real.pi_pos]
  have hj0 : j=0 := by
    have h₇ : (-1:ℤ)<j := by exact_mod_cast hJlo
    have h₈ : j<1 := by exact_mod_cast hJhi
    omega
  rw [hj0,Int.cast_zero,zero_mul] at hj
  linarith

/-- The full corrected derivative lift at the finite receiver is
exactly the positive horizontal pole limit a=A+2π. -/
theorem finite_receiving_limit {α : ℂ→ℝ} {R A : ℝ} (hR : 0<R)
    (hA : Tendsto (fun z=>α (-z⁻¹)-2*Complex.arg z)
      (𝓝[QuantumZipper.H∩ball 0 R] (0:ℂ)) (𝓝 A)) :
    Tendsto (fun v=>α (poleReceive v)+poleReceiveLift v)
      (𝓝[H] (1:ℂ)) (𝓝 (A+fullTurn)) := by
  let z := fun v : ℂ=>(v-1)/v
  have hzc : ContinuousAt z 1 := (continuousAt_id.sub continuousAt_const).div continuousAt_id (by norm_num)
  have hz1 : z 1=0 := by simp [z]
  have hzlim : Tendsto z (𝓝[H] (1:ℂ)) (𝓝 0) := hz1 ▸ hzc.tendsto.mono_left nhdsWithin_le_nhds
  have hzH : MapsTo z H H := by
    intro v hv
    have hn : v≠0 := fun h=>by
      have hp : 0<v.im := hv
      rw [h] at hp
      simp at hp
    change 0<(((v-1)/v):ℂ).im
    rw [Complex.div_im,←sub_div]
    refine div_pos ?_ (Complex.normSq_pos.2 hn)
    have hp : 0<v.im := hv
    simp only [sub_re,one_re,sub_im,one_im]
    nlinarith
  have hzw : Tendsto z (𝓝[H] (1:ℂ)) (𝓝[QuantumZipper.H∩ball 0 R] (0:ℂ)) :=
    tendsto_nhdsWithin_iff.2 ⟨hzlim,by
      filter_upwards [self_mem_nhdsWithin,hzlim.eventually (isOpen_ball.mem_nhds (mem_ball_self hR))] with v hv hb
      exact ⟨hzH hv,hb⟩⟩
  have harg : Tendsto (fun v : ℂ=>Complex.arg v) (𝓝[H] (1:ℂ)) (𝓝 0) := by
    rw [←Complex.arg_one]
    exact (Complex.continuousAt_arg (mem_slitPlane_iff.2 (Or.inl (by simp)))).tendsto.mono_left nhdsWithin_le_nhds
  have ht := (hA.comp hzw).add ((tendsto_const_nhds (x:=fullTurn)).sub (harg.const_mul 2))
  simp only [mul_zero,sub_zero] at ht
  apply ht.congr'
  filter_upwards [self_mem_nhdsWithin] with v hv
  have hn : v≠0 := fun h=>by
      have hp : 0<v.im := hv
      rw [h] at hp
      simp at hp
  have hn1 : v-1≠0 := fun h=>by have he:=congrArg Complex.im h;simp at he;linarith [show 0<v.im from hv]
  have he : -((v-1)/v)⁻¹=poleReceive v := by unfold poleReceive;rw [inv_div,←div_neg,neg_sub]
  simp only [Function.comp_apply,z,poleReceiveLift,he]
  linarith [finite_inversion_arg hv,show fullTurn=2*π from rfl]

end IGBlueprint.Lib.N25_6
