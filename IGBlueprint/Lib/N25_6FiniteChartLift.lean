import IGBlueprint.Lib.N25_6TerminalMatched
import IGBlueprint.Lib.N25_6FiniteReceiving

set_option autoImplicit false
noncomputable section
open Set Filter Topology Complex
namespace IGBlueprint.Lib.N25_6
open IGBlueprint IGBlueprint.Lib QuantumZipper N5_3LiftDivide

/-- The finite terminal-coordinate Möbius map preserves the upper
half-plane, and its derivative lift is zero at the launch approach. -/
theorem poleReceive_spec :
    MapsTo poleReceive H H∧InjOn poleReceive H∧DifferentiableOn ℂ poleReceive H∧
      Lift H poleReceive poleReceiveLift := by
  have hn (v:ℂ) (hv:v∈H) : 1-v≠0 := by
    intro he;have h:=congrArg Complex.im he;simp at h;exact (show 0<v.im from hv).ne' h
  have hmap : MapsTo poleReceive H H := fun _ hv=>poleReceive_mem_H hv
  have hi : InjOn poleReceive H := by
    intro u hu v hv he
    unfold poleReceive at he
    have h := (div_eq_div_iff (hn u hu) (hn v hv)).1 he
    linear_combination h
  have hd : DifferentiableOn ℂ poleReceive H :=
    differentiableOn_id.div ((differentiableOn_const _).sub differentiableOn_id) hn
  have harg : ContinuousOn poleReceiveLift H := by
    intro v hv
    have hslit : 1-v∈Complex.slitPlane := Complex.mem_slitPlane_iff.2
      (Or.inr (by simp [Complex.sub_im];exact (show 0<v.im from hv).ne'))
    exact (((Complex.continuousAt_arg hslit).comp
      (continuousAt_const.sub continuousAt_id)).const_mul (-2)).continuousWithinAt
  refine ⟨hmap,hi,hd,harg,?_⟩
  intro v hv
  have hder : deriv poleReceive v=1/(1-v)^2 := by
    have h₁:HasDerivAt (fun v:ℂ=>1-v) (-1) v := by
      simpa using (hasDerivAt_id v).const_sub (1:ℂ)
    have hd' := (hasDerivAt_id v).div h₁ (hn v hv)
    have e : poleReceive=(id / fun w:ℂ=>1-w) := rfl
    rw [e,hd'.deriv]; simp only [id]; ring
  rw [hder]
  have h1 : ArgOf 0 (1:ℂ) := N4_5X.argOf_pos one_pos
  have h2 := N4_2.argOf_arg (hn v hv)
  convert argOf_quotient h1 (N4_5X.argOf_mul h2 h2) using 1
  · simp [poleReceiveLift];ring
  · rw [pow_two]

/-- The ordinary chain rule transports the absolutely calibrated
physical derivative lift to the finite receiving chart. -/
theorem finite_physical_lift {F : ℂ→ℂ} {α : ℂ→ℝ}
    (hF : DifferentiableOn ℂ F H) (hα : Lift H F α) {z : ℂ} :
    Lift H (fun v=>F (poleReceive v)-z)
      (fun v=>α (poleReceive v)+poleReceiveLift v) := by
  obtain ⟨hmap,_,hd,hb⟩:=poleReceive_spec
  refine ⟨(hα.1.comp hd.continuousOn hmap).add hb.1,?_⟩
  intro v hv
  have h₁:=(hF.differentiableAt (isOpen_H.mem_nhds (hmap hv))).hasDerivAt
  have h₂:=(hd.differentiableAt (isOpen_H.mem_nhds hv)).hasDerivAt
  have h : deriv (fun v=>F (poleReceive v)-z) v=deriv F (poleReceive v)*deriv poleReceive v :=
    ((h₁.comp v h₂).sub_const z).deriv
  show ArgOf _ (deriv (fun v=>F (poleReceive v)-z) v)
  rw [h]
  exact N4_5X.argOf_mul (hα.2 _ (hmap hv)) (hb.2 v hv)

end IGBlueprint.Lib.N25_6
