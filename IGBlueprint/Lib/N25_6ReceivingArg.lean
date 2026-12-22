import IGBlueprint.PlaneGrowth
import IGBlueprint.Lib.N4_5Z
import IGBlueprint.Lib.N4_5V
import IGBlueprint.Lib.N5_3LiftDivide

set_option autoImplicit false
noncomputable section
open Set Filter Topology Complex Metric
open scoped Real
namespace IGBlueprint.Lib.N25_6
open IGBlueprint IGBlueprint.Lib
local notation "QH" => QuantumZipper.H

/-- Derivative of a receiving collar in the inverted coordinate.
The absolute derivative branch continues to a finite real angle in
that coordinate. This fixes the entire full-turn difference at the
two ends of the original horizontal line. -/
theorem receiving_arg_inverted {R : ℝ} (hR : 0<R)
    {α : ℂ→ℝ} {F G : ℂ→ℂ} (hα : Lift QH F α)
    (hG : DifferentiableOn ℂ G (ball 0 R))
    (hG0 : 0<(deriv G 0).re) (hGreal : (deriv G 0).im=0)
    (hchain : ∀ z∈QH∩ball 0 R,deriv G z=deriv F (-z⁻¹)/(z^2)) :
    ∃ A : ℝ, ArgOf A (deriv G 0) ∧
      Tendsto (fun z=>α (-z⁻¹)-2*Complex.arg z)
        (𝓝[QH∩ball 0 R] (0:ℂ)) (𝓝 A) := by
  let U := QH∩ball (0:ℂ) R
  have hU : Convex ℝ U :=
    (convex_halfSpace_gt Complex.imLm.isLinear 0).inter (convex_ball _ _)
  have hUo : IsOpen U := QuantumZipper.isOpen_H.inter isOpen_ball
  have h0 : (0:ℂ)∈closure U := by
    simpa using N4_5Z.mem_closure_A (x:=0) (by simpa using hR)
  have hz (z : ℂ) (hu : z∈U) : z≠0 := fun he=>by
    have hh : 0<z.im := hu.1
    simpa [he] using hh
  have hinv : MapsTo (fun z : ℂ=>-z⁻¹) U QH := by
    intro z hu
    change 0<(-z⁻¹).im
    rw [Complex.neg_im,Complex.inv_im,neg_div,neg_neg]
    exact div_pos hu.1 (Complex.normSq_pos.2 (hz z hu))
  have hcInv : ContinuousOn (fun z : ℂ=>-z⁻¹) U :=
    (continuousOn_id.inv₀ hz).neg
  have harg : ContinuousOn Complex.arg U := Complex.continuousOn_arg.mono
    (fun z hu=>Complex.mem_slitPlane_iff.2 (Or.inr (ne_of_gt (show 0<z.im from hu.1))))
  have hc : ContinuousOn (fun z=>α (-z⁻¹)-2*Complex.arg z) U :=
    (hα.1.comp hcInv hinv).sub (continuousOn_const.mul harg)
  have hder : ContinuousOn (deriv G) (ball 0 R) :=
    ((hG.analyticOnNhd isOpen_ball).deriv.differentiableOn.continuousOn)
  have hne : deriv G 0≠0 := fun he=>by simpa [he] using hG0
  have hArg (z : ℂ) (hu : z∈U) :
      ArgOf (α (-z⁻¹)-2*Complex.arg z) (deriv G z) := by
    have ha := N4_2.argOf_arg (hz z hu)
    have hb := N4_5X.argOf_mul ha ha
    have he := N5_3LiftDivide.argOf_quotient (hα.2 _ (hinv hu)) hb
    rw [←pow_two,←hchain z hu] at he
    convert he using 1 <;> ring
  have hfp : ContinuousWithinAt (deriv G) (closure U) 0 :=
    (hder.continuousAt (isOpen_ball.mem_nhds (mem_ball_self hR))).continuousWithinAt
  exact N5_3LiftDivide.exists_boundary_arg_limit hU (hder.mono inter_subset_right) hc hArg h0 hfp hne

/-- This last scalar conversion uses the exact upper-half-plane
argument limits, so the order of the terminal banks is forced. -/
theorem receiving_arg_horizontal {α : ℂ→ℝ} {R A : ℝ} (hR : 0<R)
    (hA : Tendsto (fun z=>α (-z⁻¹)-2*Complex.arg z)
      (𝓝[QH∩ball 0 R] (0:ℂ)) (𝓝 A))
    (ht : Tendsto (fun t : ℝ=>-(t+Complex.I)⁻¹) atTop (𝓝[QH∩ball 0 R] (0:ℂ)))
    (hb : Tendsto (fun t : ℝ=>-(t+Complex.I)⁻¹) atBot (𝓝[QH∩ball 0 R] (0:ℂ)))
    (hat : Tendsto (fun t : ℝ=>Complex.arg (-(t+Complex.I)⁻¹)) atTop (𝓝 π))
    (hab : Tendsto (fun t : ℝ=>Complex.arg (-(t+Complex.I)⁻¹)) atBot (𝓝 0)) :
    ∃ a : ℝ,Tendsto (fun t : ℝ=>α (t+Complex.I)) atTop (𝓝 a) ∧
      Tendsto (fun t : ℝ=>α (t+Complex.I)) atBot (𝓝 (a-fullTurn)) := by
  have ht' := (hA.comp ht).add (hat.const_mul 2)
  have hb' := (hA.comp hb).add (hab.const_mul 2)
  refine ⟨A+2*π,?_,?_⟩
  · convert ht' using 1
    funext t
    simp only [Function.comp_apply,inv_neg,inv_inv,neg_neg]
    ring
  · rw [show A+2*π-fullTurn=A+2*0 by unfold fullTurn;ring]
    convert hb' using 1
    funext t
    simp only [Function.comp_apply,inv_neg,inv_inv,neg_neg]
    ring

/-- The two inversions of the horizontal approaches are explicitly
upper-half-plane approaches to zero, with opposite principal angles. -/
theorem inverted_horizontal (R : ℝ) (hR : 0<R) :
    Tendsto (fun t : ℝ=>-(t+Complex.I)⁻¹) atTop (𝓝[QH∩ball 0 R] (0:ℂ)) ∧
    Tendsto (fun t : ℝ=>-(t+Complex.I)⁻¹) atBot (𝓝[QH∩ball 0 R] (0:ℂ)) ∧
    Tendsto (fun t : ℝ=>Complex.arg (-(t+Complex.I)⁻¹)) atTop (𝓝 π) ∧
    Tendsto (fun t : ℝ=>Complex.arg (-(t+Complex.I)⁻¹)) atBot (𝓝 0) := by
  let z (t : ℝ) : ℂ := (t:ℂ)+Complex.I
  have hz (t : ℝ) : z t≠0 := by
    intro h
    have he := congrArg Complex.im h
    simp [z] at he
  have him (t : ℝ) : -(z t)⁻¹∈QH := by
    change 0<(-(z t)⁻¹).im
    rw [Complex.neg_im,Complex.inv_im,neg_div,neg_neg]
    exact div_pos (by simp [z]) (Complex.normSq_pos.2 (hz t))
  have hnormT : Tendsto (fun t : ℝ=>‖z t‖) atTop atTop :=
    tendsto_atTop_mono (fun t=>(le_of_eq (by simp [z] : t=(z t).re)).trans (Complex.re_le_norm (z t))) tendsto_id
  have hnormB : Tendsto (fun t : ℝ=>‖z t‖) atBot atTop :=
    tendsto_atTop_mono (fun t=>(le_of_eq (by simp [z] : -t=(-z t).re)).trans
      ((Complex.re_le_norm (-z t)).trans_eq (norm_neg _))) tendsto_neg_atBot_atTop
  have invlim (l : Filter ℝ) (h : Tendsto (fun t=>‖z t‖) l atTop) :
      Tendsto (fun t=>-(z t)⁻¹) l (𝓝[QH∩ball 0 R] (0:ℂ)) := by
    have h0 : Tendsto (fun t=>-(z t)⁻¹) l (𝓝 0) := by
      apply tendsto_zero_iff_norm_tendsto_zero.2
      exact (tendsto_inv_atTop_zero.comp h).congr fun t=>by simp [norm_inv]
    exact tendsto_nhdsWithin_iff.2 ⟨h0,
      (h0.eventually (isOpen_ball.mem_nhds (mem_ball_self hR))).mono fun t ht=>⟨him t,ht⟩⟩
  have harg (t : ℝ) : Complex.arg (-(z t)⁻¹)=Complex.arg (((-t:ℝ):ℂ)+Complex.I) := by
    have hc : -(z t)⁻¹=((Complex.normSq (z t))⁻¹:ℝ)* (((-t:ℝ):ℂ)+Complex.I) := by
      apply Complex.ext <;>
        simp [z,Complex.inv_re,Complex.inv_im,Complex.mul_re,Complex.mul_im,div_eq_mul_inv] <;> field_simp <;> ring
    rw [hc,Complex.arg_real_mul _ (inv_pos.2 (Complex.normSq_pos.2 (hz t)))]
  have hreT : Tendsto (fun t : ℝ=>(((-t:ℝ):ℂ)+Complex.I).re) atTop atBot := by
    simpa using tendsto_neg_atTop_atBot
  have hreB : Tendsto (fun t : ℝ=>(((-t:ℝ):ℂ)+Complex.I).re) atBot atTop := by
    simpa using tendsto_neg_atBot_atTop
  refine ⟨invlim _ hnormT,invlim _ hnormB,?_,?_⟩
  · exact (N4_5V.tendsto_arg_of_re_atBot hreT (C:=1)
      (Eventually.of_forall fun t=>by simp)).congr fun t=>(harg t).symm
  · exact (N4_5V.tendsto_arg_of_re_atTop hreB (C:=1)
      (Eventually.of_forall fun t=>by simp)).congr fun t=>(harg t).symm

end IGBlueprint.Lib.N25_6
