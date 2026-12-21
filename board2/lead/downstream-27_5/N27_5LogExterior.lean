import IGBlueprint.Lib.N27_5ConicSheetLift
import IGBlueprint.Lib.N27_5GateLift
import IGBlueprint.Lib.N27_5SecantCalibration

/-! The genuine log-plane inverse exterior map is univalent on the
whole right half-plane. Its normalized derivative logarithm is the
actual difference of the frozen exterior logarithms. -/

set_option autoImplicit false
noncomputable section
open Set Filter Topology Metric Complex
open scoped Real

namespace IGBlueprint.Lib.N27_5LogExterior
open N21_3 N29_1 N27_5ConicSheetLift

abbrev RightHalf : Set ℂ := {w | 0<w.re}

theorem isOpen_rightHalf : IsOpen RightHalf := isOpen_lt continuous_const Complex.continuous_re

theorem convex_rightHalf : Convex ℝ RightHalf := convex_halfSpace_re_gt 0

def Psi (e : PlaneRay) (s : ℝ) (w : ℂ) : ℂ :=
  (s:ℂ)+w+logAt D (diskB s (e.inv s)) 0 0 (Complex.exp (-w))

theorem exp_neg_mem {w : ℂ} (hw : w∈RightHalf) : Complex.exp (-w)∈(puncDisc:Set ℂ) := by
  refine ⟨?_,Complex.exp_ne_zero _⟩
  change Complex.exp (-w)∈ball (0:ℂ) 1
  rw [mem_ball,dist_zero_right,Complex.norm_exp,Complex.neg_re,Real.exp_lt_one_iff]
  exact neg_neg_of_pos hw

theorem differentiableOn_Psi {e : PlaneRay} {s : ℝ}
    (hf : reciprocalDisk (e.trace s) s (e.inv s)) : DifferentiableOn ℂ (Psi e s) RightHalf := by
  unfold Psi
  exact (differentiableOn_const.add differentiableOn_id).add
    ((logAt_diskB hf (zero_mem_trace e s)).1.comp (Complex.differentiable_exp.comp differentiable_neg).differentiableOn
      (fun w hw=>(exp_neg_mem hw).1))

/-- Exponentiating the genuine log-plane exterior gives the physical
inverse at the reciprocal disk point. -/
theorem exp_Psi {e : PlaneRay} {s : ℝ} (hf : reciprocalDisk (e.trace s) s (e.inv s))
    {w : ℂ} (hw : w∈RightHalf) :
    Complex.exp (Psi e s w)=chart (e.inv s) (Complex.exp (-w)) := by
  have hwD := exp_neg_mem hw
  have hL := (logAt_diskB hf (zero_mem_trace e s)).2.2 _ hwD.1
  have hF : localCoord (e.inv s) (Complex.exp (-w))=chart (e.inv s) (Complex.exp (-w)) := by
    unfold localCoord
    rw [Function.comp_apply,Function.comp_apply,chart_spec hf hwD,value_pt]
  unfold Psi
  rw [Complex.exp_add,Complex.exp_add,hL,diskB_of_ne hwD.2,hF]
  have hs : Complex.exp (s:ℂ)*(Real.exp (-s):ℂ)=1 := by
    rw [Complex.ofReal_exp,←Complex.exp_add]
    simp
  have hw' : Complex.exp w*Complex.exp (-w)=1 := by rw [←Complex.exp_add,add_neg_cancel,Complex.exp_zero]
  calc
    _ = (Complex.exp (s:ℂ)*(Real.exp (-s):ℂ))*(Complex.exp w*Complex.exp (-w))*
      chart (e.inv s) (Complex.exp (-w)) := by ring
    _ = _ := by rw [hs,hw',one_mul,one_mul]

theorem exp_Psi_mem {e : PlaneRay} {s : ℝ} (hf : reciprocalDisk (e.trace s) s (e.inv s))
    {w : ℂ} (hw : w∈RightHalf) : Complex.exp (Psi e s w)∈e.exterior s := by
  rw [exp_Psi hf hw,←exterior_eq hf]
  exact mem_image_of_mem _ (exp_neg_mem hw)

theorem jCoord_exp_Psi {e : PlaneRay} {s : ℝ} (hf : reciprocalDisk (e.trace s) s (e.inv s))
    {w : ℂ} (hw : w∈RightHalf) : e.jCoord s (Complex.exp (Psi e s w))=Complex.exp (-w) := by
  rw [exp_Psi hf hw,jCoord_chart hf (exp_neg_mem hw)]

theorem injOn_Psi {e : PlaneRay} {s : ℝ}
    (hf : reciprocalDisk (e.trace s) s (e.inv s)) : InjOn (Psi e s) RightHalf := by
  intro u hu v hv he
  have h := congrArg (fun x=>e.jCoord s (Complex.exp x)) he
  rw [jCoord_exp_Psi hf hu,jCoord_exp_Psi hf hv] at h
  unfold Psi at he
  rw [h] at he
  exact add_left_cancel (add_right_cancel he)

/-- The exact complex derivative of the log-plane map is the
exponential of `Q-L`, using the same normalized exterior logarithms. -/
theorem deriv_Psi_exp {e : PlaneRay} {s : ℝ} (hf : reciprocalDisk (e.trace s) s (e.inv s))
    {w : ℂ} (hw : w∈RightHalf) :
    let z := Complex.exp (Psi e s w)
    let Q := e.extLog s (fun x=>x*e.jCoord s x/Real.exp s) z
    let L := e.extLog s (fun x=>-x^2*deriv (e.jCoord s) x/Real.exp s) z
    deriv (Psi e s) w=Complex.exp (Q-L) := by
  let z := Complex.exp (Psi e s w)
  let Q := e.extLog s (fun x=>x*e.jCoord s x/Real.exp s) z
  let L := e.extLog s (fun x=>-x^2*deriv (e.jCoord s) x/Real.exp s) z
  have hz := exp_Psi_mem hf hw
  have hψ := (differentiableOn_Psi hf w hw).differentiableAt (isOpen_rightHalf.mem_nhds hw)
  have hchain := (hasDerivAt_jCoord hf hz).comp w hψ.hasDerivAt.cexp
  have hE : (fun a=>e.jCoord s (Complex.exp (Psi e s a)))=ᶠ[𝓝 w] fun a=>Complex.exp (-a) :=
    (isOpen_rightHalf.mem_nhds hw).mono (fun a ha=>jCoord_exp_Psi hf ha)
  have hD := (hchain.congr_of_eventuallyEq hE.symm).unique ((hasDerivAt_id w).neg.cexp)
  change (deriv (chart (e.inv s)) (e.jCoord s z))⁻¹*(z*deriv (Psi e s) w)=Complex.exp (-w)*(-1) at hD
  rw [←(hasDerivAt_jCoord hf hz).deriv,←jCoord_exp_Psi hf hw] at hD
  have hq : Complex.exp Q=z*e.jCoord s z/Real.exp s := (extLog_Q_spec hf).2.2 _ hz
  have hL : Complex.exp L= -z^2*deriv (e.jCoord s) z/Real.exp s := (extLog_L_spec hf).2.2 _ hz
  have hz0 : z≠0 := Complex.exp_ne_zero _
  have hj : deriv (e.jCoord s) z≠0 := fun he=>Complex.exp_ne_zero L (by rw [hL,he,mul_zero,zero_div])
  change deriv (Psi e s) w=Complex.exp (Q-L)
  rw [Complex.exp_sub,hq,hL]
  apply (mul_left_cancel₀ (mul_ne_zero (pow_ne_zero 2 hz0) hj))
  calc
    z^2*deriv (e.jCoord s) z*deriv (Psi e s) w = z*(deriv (e.jCoord s) z*(z*deriv (Psi e s) w)) := by ring
    _ = z*(e.jCoord s z*(-1)) := by rw [hD]
    _ = _ := by field_simp [hz0,hj,Complex.ofReal_ne_zero.2 (Real.exp_pos s).ne'] <;> ring

/-- The derivative lift furnished by the absolute exterior logarithms. -/
def phase (e : PlaneRay) (s : ℝ) (w : ℂ) : ℝ :=
  let z := Complex.exp (Psi e s w)
  (e.extLog s (fun x=>x*e.jCoord s x/Real.exp s) z-
    e.extLog s (fun x=>-x^2*deriv (e.jCoord s) x/Real.exp s) z).im

theorem phase_lift {e : PlaneRay} {s : ℝ}
    (hf : reciprocalDisk (e.trace s) s (e.inv s)) : Lift RightHalf (Psi e s) (phase e s) := by
  have hc : ContinuousOn (fun w=>Complex.exp (Psi e s w)) RightHalf :=
    Complex.continuous_exp.comp_continuousOn (differentiableOn_Psi hf).continuousOn
  have hm : MapsTo (fun w=>Complex.exp (Psi e s w)) RightHalf (e.exterior s) := fun w hw=>exp_Psi_mem hf hw
  refine ⟨Complex.continuous_im.comp_continuousOn
    (((extLog_Q_spec hf).1.continuousOn.comp hc hm).sub ((extLog_L_spec hf).1.continuousOn.comp hc hm)),?_⟩
  intro w hw
  rw [deriv_Psi_exp hf hw]
  exact N4_5X.argOf_exp _

/-- One global symmetric divided-difference lift has exactly the
absolute derivative lift on its diagonal, on the full log half-plane. -/
theorem exists_normalized_pairLift_full {e : PlaneRay} {s : ℝ}
    (hf : reciprocalDisk (e.trace s) s (e.inv s)) :
    ∃ L : ℂ→ℂ→ℝ,PairLift RightHalf (Psi e s) L ∧
      (∀ w∈RightHalf,Tendsto (L w) (𝓝[≠] w) (𝓝 (phase e s w))) ∧
      ContinuousOn (Function.uncurry L) (RightHalf×ˢ RightHalf) ∧
      ∀ w∈RightHalf,L w w=phase e s w := by
  have h1 : (1:ℂ)∈RightHalf := by change 0<(1:ℂ).re;norm_num
  obtain ⟨a,L,ha,hL,hDiag,hLc,hLdiag⟩ := N27_5GateLift.exists_pair_diagonal_lift_full isOpen_rightHalf convex_rightHalf
    ⟨1,h1⟩ (differentiableOn_Psi hf) (injOn_Psi hf)
  have hp := phase_lift hf
  let δ := phase e s 1-a 1
  have hδ : Circle.exp δ=1 := by
    dsimp [δ]
    rw [Circle.exp_sub,N4_2.exp_eq_unit (hp.2 _ h1),N4_2.exp_eq_unit (ha.2 _ h1),div_self']
  have he := N27_5SecantCalibration.arg_lift_increment convex_rightHalf.isPreconnected
    hp.1 ha.1 hp.2 ha.2 h1
  have hbase (w : ℂ) (hw : w∈RightHalf) : a w+δ=phase e s w := by
    have h := he w hw
    dsimp [δ]
    linarith
  refine ⟨fun z w=>L z w+δ,⟨hL.1.add continuousOn_const,?_⟩,?_,hLc.add continuousOn_const,?_⟩
  · intro z hz w hw hn
    obtain ⟨hArg,hSym⟩ := hL.2 z hz w hw hn
    refine ⟨?_,by rw [hSym]⟩
    apply N5_3LiftBase.argOf_of_exp_eq_unit hArg.1
    rw [Circle.exp_add,hδ,mul_one,N4_2.exp_eq_unit hArg]
  · intro w hw
    rw [←hbase w hw]
    exact (hDiag w hw).add_const δ
  · intro w hw
    rw [hLdiag w hw]
    exact hbase w hw

/-- The diagonal-limit form of the same normalized lift. -/
theorem exists_normalized_pairLift {e : PlaneRay} {s : ℝ}
    (hf : reciprocalDisk (e.trace s) s (e.inv s)) :
    ∃ L : ℂ→ℂ→ℝ,PairLift RightHalf (Psi e s) L ∧
      ∀ w∈RightHalf,Tendsto (L w) (𝓝[≠] w) (𝓝 (phase e s w)) := by
  obtain ⟨L,hL,hDiag,_,_⟩ := exists_normalized_pairLift_full hf
  exact ⟨L,hL,hDiag⟩

/-- Horizontal translation to the right tends to the punctured disk
center, retaining the nonzero coordinate at every finite parameter. -/
theorem exp_neg_horizontal (w : ℂ) :
    Tendsto (fun t : ℝ=>Complex.exp (-(w+(t:ℂ)))) atTop (𝓝[≠] (0:ℂ)) := by
  have hreal : Tendsto (fun t : ℝ=>-(w.re+t)) atTop atBot :=
    tendsto_neg_atTop_atBot.comp (tendsto_atTop_add_const_left atTop w.re tendsto_id)
  refine tendsto_nhdsWithin_iff.2 ⟨?_,Filter.Eventually.of_forall (fun t=>Complex.exp_ne_zero _)⟩
  apply tendsto_zero_iff_norm_tendsto_zero.2
  refine (Real.tendsto_exp_atBot.comp hreal).congr fun t=>?_
  rw [Complex.norm_exp,Complex.neg_re,Complex.add_re,Complex.ofReal_re]

/-- The log-plane exterior approaches its prescribed affine map on
every horizontal ray. This fixes the normalization at right infinity. -/
theorem Psi_horizontal_error {e : PlaneRay} {s : ℝ}
    (hf : reciprocalDisk (e.trace s) s (e.inv s)) (w : ℂ) :
    Tendsto (fun t : ℝ=>Psi e s (w+(t:ℂ))-((s:ℂ)+w+(t:ℂ))) atTop (𝓝 0) := by
  obtain ⟨hLd,hL0,_⟩ := logAt_diskB hf (zero_mem_trace e s)
  have hLc := (hLd.differentiableAt (isOpen_D'.mem_nhds zero_mem_D)).continuousAt.tendsto
  rw [hL0] at hLc
  refine (hLc.comp ((exp_neg_horizontal w).mono_right nhdsWithin_le_nhds)).congr fun t=>?_
  unfold Psi
  ring

/-- At right infinity the absolute derivative argument itself tends to
zero, so no extra full turn is left in the log-plane normalization. -/
theorem phase_horizontal {e : PlaneRay} {s : ℝ}
    (hf : reciprocalDisk (e.trace s) s (e.inv s)) (w : ℂ) :
    Tendsto (fun t : ℝ=>phase e s (w+(t:ℂ))) atTop (𝓝 0) := by
  have hfar : ∀ᶠ t : ℝ in atTop,w+(t:ℂ)∈RightHalf := by
    filter_upwards [eventually_gt_atTop (-w.re)] with t ht
    change 0<(w+(t:ℂ)).re
    rw [Complex.add_re,Complex.ofReal_re]
    linarith
  have hx : Tendsto (fun t : ℝ=>Complex.exp (Psi e s (w+(t:ℂ)))) atTop (cocompact ℂ) := by
    refine ((tendsto_chart hf).comp (exp_neg_horizontal w)).congr' ?_
    filter_upwards [hfar] with t ht
    exact (exp_Psi hf ht).symm
  have hQ := (extLog_Q_spec hf).2.1.comp hx
  have hL := (extLog_L_spec hf).2.1.comp hx
  have hh := Complex.continuous_im.continuousAt.tendsto.comp (hQ.sub hL)
  simpa only [sub_self,Complex.zero_im,Function.comp_def,phase] using hh

end IGBlueprint.Lib.N27_5LogExterior

#print axioms IGBlueprint.Lib.N27_5LogExterior.exp_Psi
#print axioms IGBlueprint.Lib.N27_5LogExterior.jCoord_exp_Psi
#print axioms IGBlueprint.Lib.N27_5LogExterior.injOn_Psi
#print axioms IGBlueprint.Lib.N27_5LogExterior.deriv_Psi_exp

#print axioms IGBlueprint.Lib.N27_5LogExterior.phase_lift
#print axioms IGBlueprint.Lib.N27_5LogExterior.exists_normalized_pairLift_full
#print axioms IGBlueprint.Lib.N27_5LogExterior.exists_normalized_pairLift

#print axioms IGBlueprint.Lib.N27_5LogExterior.Psi_horizontal_error
#print axioms IGBlueprint.Lib.N27_5LogExterior.phase_horizontal
