import IGBlueprint.Lib.N3_2IntermediateSeedDrift
import IGBlueprint.Lib.N3_2ZhanGapOn
import InteractingSLE.Spec.Zhan.TargetChangeProcessPath

set_option autoImplicit false
noncomputable section
open Set Filter Topology MeasureTheory
namespace IGBlueprint.Lib.N3_2

/-- A dissipative singular difference in the first coordinate and a
Lipschitz bound on the two regular differences force uniqueness even
when the derivative is defined only at strictly positive times. -/
theorem seed_difference_energy {T L : ℝ} (hT : 0≤T) (hL : 0≤L)
    {e f R Q c : ℝ→ℝ} (he : ContinuousOn e (Icc 0 T))
    (hf : ContinuousOn f (Icc 0 T)) (he0 : e 0=0) (hf0 : f 0=0)
    (hc : ∀ t∈Ioo 0 T,0≤c t)
    (hed : ∀ t∈Ioo 0 T,HasDerivAt e (-c t*e t+R t) t)
    (hfd : ∀ t∈Ioo 0 T,HasDerivAt f (Q t) t)
    (hR : ∀ t∈Ioo 0 T,|R t|≤L*(|e t|+|f t|))
    (hQ : ∀ t∈Ioo 0 T,|Q t|≤L*(|e t|+|f t|)) :
    ∀ t∈Icc 0 T,e t=0 ∧ f t=0 := by
  let E t := e t^2+f t^2
  let F t := Real.exp (-(4*L)*t)*E t
  have hEc : ContinuousOn E (Icc 0 T) := (he.pow 2).add (hf.pow 2)
  have hFc : ContinuousOn F (Icc 0 T) :=
    (Real.continuous_exp.comp (continuous_const.mul continuous_id)).continuousOn.mul hEc
  have hEd (t : ℝ) (ht : t∈Ioo 0 T) :
      HasDerivAt E (2*e t*(-c t*e t+R t)+2*f t*Q t) t := by
    apply ((hed t ht).pow 2 |>.add ((hfd t ht).pow 2)).congr_deriv
    ring
  have hbound (t : ℝ) (ht : t∈Ioo 0 T) :
      2*e t*(-c t*e t+R t)+2*f t*Q t≤4*L*E t := by
    have h₁ : e t*R t≤|e t|*|R t| := by rw [←abs_mul];exact le_abs_self _
    have h₂ : f t*Q t≤|f t|*|Q t| := by rw [←abs_mul];exact le_abs_self _
    have h₃ := mul_le_mul_of_nonneg_left (hR t ht) (abs_nonneg (e t))
    have h₄ := mul_le_mul_of_nonneg_left (hQ t ht) (abs_nonneg (f t))
    have hc' := mul_nonneg (hc t ht) (sq_nonneg (e t))
    have hsq : (|e t|+|f t|)^2≤2*E t := by
      dsimp [E]
      nlinarith [sq_abs (e t),sq_abs (f t),sq_nonneg (|e t|-|f t|)]
    have hsq' := mul_le_mul_of_nonneg_left hsq hL
    nlinarith only [h₁,h₂,h₃,h₄,hc',hsq']
  have hFd (t : ℝ) (ht : t∈Ioo 0 T) : HasDerivAt F
      (Real.exp (-(4*L)*t)*(2*e t*(-c t*e t+R t)+2*f t*Q t-4*L*E t)) t := by
    have hExp := (((hasDerivAt_id t).const_mul (-(4*L))).exp)
    apply (hExp.mul (hEd t ht)).congr_deriv
    ring
  have hmono : AntitoneOn F (Icc 0 T) := antitoneOn_of_deriv_nonpos (convex_Icc _ _) hFc
    (fun t ht=>by rw [interior_Icc] at ht;exact (hFd t ht).differentiableAt.differentiableWithinAt)
    (fun t ht=>by
      rw [interior_Icc] at ht
      rw [(hFd t ht).deriv]
      exact mul_nonpos_of_nonneg_of_nonpos (Real.exp_nonneg _) (sub_nonpos.2 (hbound t ht)))
  intro t ht
  have hF0 : F 0=0 := by simp [F,E,he0,hf0]
  have hh := hmono ⟨le_rfl,hT⟩ ht ht.1
  rw [hF0] at hh
  have hEn : E t≤0 := nonpos_of_mul_nonpos_left hh (Real.exp_pos _)
  dsimp [E] at hEn
  exact ⟨by nlinarith [sq_nonneg (f t)],by nlinarith [sq_nonneg (e t)]⟩

end IGBlueprint.Lib.N3_2
