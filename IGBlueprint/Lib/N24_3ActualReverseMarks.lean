import IGBlueprint.Lib.N24_3ReverseCollarArgument
import IGBlueprint.Lib.N24_3MarkTransport

set_option autoImplicit false
noncomputable section
open Set Filter Topology Metric
namespace IGBlueprint.Lib.N24_3
open IGBlueprint IGBlueprint.Lib N21_3

/-- The reverse physical read cancels the forward real lift of any
given circle access, with the absolute turn fixed by the inverse
chart's prescribed continuous argument. -/
theorem actual_inverse_circle_lifts {e y : PlaneRay} {s t : ℝ}
    (he : reciprocalDisk (e.trace s) s (e.inv s))
    (hy : reciprocalDisk (y.trace t) t (y.inv t))
    {c : InteriorChart} (hc : c.good) (hrev : (reverseInteriorChart c).good)
    (W : ℂ≃ₜℂ) {O : Set ℂ} (hO : IsOpen O) (hOU : O⊆points c.U)
    (hWF : EqOn W c.f O) {A B : ℂ→ℂ}
    (hA : ContinuousOn A (closure D)) (hAB : BijOn A D D)
    (hBB : BijOn B D D) (hinv : LeftInvOn B A D)
    (hchart : ∀ z∈D,y.inv t (pt (A z))=W.onePointCongr (e.inv s (pt z)))
    (hchart' : ∀ z∈D,e.inv s (pt (B z))=W.symm.onePointCongr (y.inv t (pt z)))
    (hunit : ∀ q,‖q‖=1→‖A q‖=1)
    {r r' : ℝ} (hr : 0< r) (hr1 : r<1) (hr' : 0< r') (hr'1 : r'<1)
    (hAd : DifferentiableOn ℂ (reflectedTransition A) {z : ℂ|r<‖z‖ ∧ ‖z‖< r⁻¹})
    (hAi : InjOn (reflectedTransition A) {z : ℂ|r<‖z‖ ∧ ‖z‖< r⁻¹})
    (hAn : ∀ z∈{z : ℂ|r<‖z‖ ∧ ‖z‖< r⁻¹},reflectedTransition A z≠0)
    (hAclear : ∀ z∈D∩{z : ℂ|r<‖z‖ ∧ ‖z‖< r⁻¹},e.inv s (pt z)∈pt '' O)
    (hBd : DifferentiableOn ℂ (reflectedTransition B) {z : ℂ|r'<‖z‖ ∧ ‖z‖< r'⁻¹})
    (hBi : InjOn (reflectedTransition B) {z : ℂ|r'<‖z‖ ∧ ‖z‖< r'⁻¹})
    (hBn : ∀ z∈{z : ℂ|r'<‖z‖ ∧ ‖z‖< r'⁻¹},reflectedTransition B z≠0)
    (hBclear : ∀ z∈D∩{z : ℂ|r'<‖z‖ ∧ ‖z‖< r'⁻¹},y.inv t (pt z)∈pt '' (W '' O)) :
    let b := relativeArgument e y s t W (totalChartArgument c) A
    let d := relativeArgument y e t s W.symm (totalChartArgument (reverseInteriorChart c)) B
    ∀ q,‖q‖=1→ closedArgument d (A q)= -closedArgument b q := by
  intro b d q hq
  let U := {z : ℂ|r<‖z‖ ∧ ‖z‖< r⁻¹}
  let V := {z : ℂ|r'<‖z‖ ∧ ‖z‖< r'⁻¹}
  have hU : IsOpen U := (isOpen_lt continuous_const continuous_norm).inter
    (isOpen_lt continuous_norm continuous_const)
  have hV : IsOpen V := (isOpen_lt continuous_const continuous_norm).inter
    (isOpen_lt continuous_norm continuous_const)
  have hOW : W '' O⊆points c.V := by
    rintro z ⟨x,hx,rfl⟩
    rw [hWF hx]
    exact (chart_bijections hc).1.2.mapsTo (hOU hx)
  have hWB : EqOn W.symm c.g (W '' O) := by
    rintro z ⟨x,hx,rfl⟩
    rw [W.symm_apply_apply,hWF hx,hc.2.2.2.2.2.1.1 (hOU hx)]
  have hqU : q∈U := by change r<‖q‖ ∧ ‖q‖< r⁻¹;rw [hq];exact ⟨hr1,(one_lt_inv₀ hr).2 hr1⟩
  have hAqV : A q∈V := by change r'<‖A q‖ ∧ ‖A q‖< r'⁻¹;rw [hunit q hq];exact ⟨hr'1,(one_lt_inv₀ hr').2 hr'1⟩
  have hb := physical_closed_argument_continuous he hy hc W hO hOU hWF hAB.mapsTo hchart
    hr hr1 hAd hAi hAn hAclear
  have hd := physical_closed_argument_continuous hy he hrev W.symm (W.isOpenMap O hO)
    hOW hWB hBB.mapsTo hchart' hr' hr'1 hBd hBi hBn hBclear
  apply reverse_closed_argument_of_collar hq (hunit q hq) hU hV hqU hAqV hA hAB.mapsTo hb hd
  intro z hz hAz
  have hzP : z∈(puncDisc:Set ℂ) := ⟨hz.1,norm_pos_iff.1 (hr.trans hz.2.1)⟩
  have hAzP : A z∈(puncDisc:Set ℂ) := ⟨hAB.mapsTo hz.1,norm_pos_iff.1 (hr'.trans hAz.1)⟩
  have hzO : chart (e.inv s) z∈O := by
    obtain ⟨x,hx,heq⟩ := hAclear z hz
    rw [chart_spec he hzP] at heq
    exact (OnePoint.coe_injective heq) ▸ hx
  have hph : chart (y.inv t) (A z)=c.f (chart (e.inv s) z) := by
    apply OnePoint.coe_injective
    change pt (chart (y.inv t) (A z))=pt (c.f (chart (e.inv s) z))
    rw [←chart_spec hy hAzP,hchart z hz.1,chart_spec he hzP]
    exact congrArg pt (hWF hzO)
  have hsource : chart (e.inv s) z∈points c.U := hOU hzO
  have htarget : c.f (chart (e.inv s) z)∈points c.V :=
    (chart_bijections hc).1.2.mapsTo hsource
  unfold relativeArgument
  rw [hinv hz.1,hph,←hWF hzO,W.symm_apply_apply,hWF hzO,totalChartArgument_eq c htarget]
  rw [totalChartArgument_eq (reverseInteriorChart c) hsource,←hph]
  exact reverse_relative_argument hsource hc hph

/-- Pointwise exact inverse of both full real marks, including
integer turns and the full separator gap. -/
theorem actual_reverse_mark_pair {A : ℂ→ℂ} {b d : ℂ→ℝ}
    (hc : ∀ x,cis (x+closedArgument b (cis x))=A (cis x))
    (hinv : ∀ q,‖q‖=1→ closedArgument d (A q)= -closedArgument b q)
    (U X : ℝ) :
    let ell := fun x=>x+closedArgument b (cis x)
    let ell' := fun x=>x+closedArgument d (cis x)
    imageMark ell' (imageMark ell U X).1 (imageMark ell U X).2=(U,X) := by
  intro ell ell'
  apply imageMark_inverse
  intro x
  dsimp [ell,ell']
  rw [hc x,hinv _ (norm_cis x)]
  ring

end IGBlueprint.Lib.N24_3
