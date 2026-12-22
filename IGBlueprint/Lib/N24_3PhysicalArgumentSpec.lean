import IGBlueprint.Lib.N24_3RelativeArgumentContinuity
import IGBlueprint.Lib.N24_3ClosedCircleLift
import IGBlueprint.Lib.N24_3CanonicalClosedTransition

set_option autoImplicit false
noncomputable section
open Set Filter Topology Metric
namespace IGBlueprint.Lib.N24_3
open IGBlueprint IGBlueprint.Lib SphereTopology N21_3

/-- Exact physical field argument on a common reflected annulus.
It uses the actual transition and source/target chart logarithms;
no separate regularity of the individual boundary logs is needed. -/
theorem relative_argument_collar_spec {e e' : PlaneRay} {s t : ℝ}
    (he : reciprocalDisk (e.trace s) s (e.inv s))
    (he' : reciprocalDisk (e'.trace t) t (e'.inv t))
    (W : ℂ≃ₜℂ) {F : ℂ→ℂ} {O : Set ℂ} (hO : IsOpen O)
    (hFO : DifferentiableOn ℂ F O) (hWF : EqOn W F O)
    {a : ℂ→ℝ} (ha : ContinuousOn a (W '' O))
    (harg : ∀ x∈O,ArgOf (a (F x)) (deriv F x)⁻¹)
    {A : ℂ→ℂ} (hA : MapsTo A D D)
    (hchart : ∀ z∈D,e'.inv t (pt (A z))=W.onePointCongr (e.inv s (pt z)))
    {r : ℝ} (hr : 0< r) (hr1 : r<1)
    (hAd : DifferentiableOn ℂ (reflectedTransition A) {z : ℂ|r<‖z‖ ∧ ‖z‖< r⁻¹})
    (hAi : InjOn (reflectedTransition A) {z : ℂ|r<‖z‖ ∧ ‖z‖< r⁻¹})
    (hclear : ∀ z∈D∩{z : ℂ|r<‖z‖ ∧ ‖z‖< r⁻¹},e.inv s (pt z)∈pt '' O) :
    let V := {z : ℂ|r<‖z‖ ∧ ‖z‖< r⁻¹}
    let b := relativeArgument e e' s t W a A
    ContinuousOn b (D∩V) ∧ ∀ z∈D∩V,
      ArgOf (b z) (((reflectedTransition A) z/z)^2/deriv (reflectedTransition A) z) := by
  intro V b
  have hV : IsOpen V := (isOpen_lt continuous_const continuous_norm).inter
    (isOpen_lt continuous_norm continuous_const)
  have hDV : IsOpen (D∩V) := isOpen_ball.inter hV
  have hPV : D∩V⊆(puncDisc:Set ℂ) := fun z hz=>⟨hz.1,norm_pos_iff.1 (hr.trans hz.2.1)⟩
  have hsame : EqOn (reflectedTransition A) A D := by
    intro z hz
    simp [reflectedTransition,closedTransition,hz,not_lt_of_ge (mem_ball_zero_iff.1 hz).le]
  have hA0 (z : ℂ) (hz : z∈(puncDisc:Set ℂ)) : A z≠0 := by
    intro h
    have heq := hchart z hz.1
    rw [h,he'.2.1] at heq
    have hp : e.inv s (pt z)=pole := W.onePointCongr.injective (heq.symm.trans (by rfl))
    exact hz.2 (OnePoint.coe_injective (he.1.1.2.2.1.injOn (mem_image_of_mem pt hz.1)
      (mem_image_of_mem pt (mem_ball_self one_pos)) (hp.trans he.2.1.symm)))
  have hAP (z : ℂ) (hz : z∈D∩V) : A z∈(puncDisc:Set ℂ) := ⟨hA hz.1,hA0 z (hPV hz)⟩
  have hAO (z : ℂ) (hz : z∈D∩V) : chart (e.inv s) z∈O := by
    obtain ⟨x,hx,heq⟩ := hclear z hz
    have h := chart_spec he (hPV hz)
    rw [←heq] at h
    exact (OnePoint.coe_injective h) ▸ hx
  have hphysical (z : ℂ) (hz : z∈D∩V) :
      chart (e'.inv t) (A z)=F (chart (e.inv s) z) := by
    apply OnePoint.coe_injective
    change pt (chart (e'.inv t) (A z))=pt (F (chart (e.inv s) z))
    rw [←chart_spec he' (hAP z hz),hchart z hz.1,chart_spec he (hPV hz)]
    change pt (W (chart (e.inv s) z))=pt (F (chart (e.inv s) z))
    rw [hWF (hAO z hz)]
  have hAcc : ContinuousOn A (D∩V) :=
    (hAd.continuousOn.mono inter_subset_right).congr (fun z hz=>(hsame hz.1).symm)
  have hAc : ContinuousOn (chart (e.inv s)) (D∩V) :=
    (isConformalBijection_chart he).1.continuousOn.mono hPV
  have ha' : ContinuousOn (fun z=>a (W (chart (e.inv s) z))) (D∩V) :=
    ha.comp (W.continuous.comp_continuousOn hAc) (fun z hz=>mem_image_of_mem W (hAO z hz))
  have hQ := (differentiableOn_extDisc he (extLog_Q_spec he).1 (extLog_Q_spec he).2.1).continuousOn
  have hQ' := (differentiableOn_extDisc he' (extLog_Q_spec he').1 (extLog_Q_spec he').2.1).continuousOn
  have hL := (differentiableOn_extDisc he (extLog_L_spec he).1 (extLog_L_spec he).2.1).continuousOn
  have hL' := (differentiableOn_extDisc he' (extLog_L_spec he').1 (extLog_L_spec he').2.1).continuousOn
  have hAD : MapsTo A (D∩V) D := fun z hz=>hA hz.1
  refine ⟨(((Complex.continuous_im.comp_continuousOn
    ((hQ'.comp hAcc hAD).sub (hQ.mono inter_subset_left))).const_mul 2).sub
      (Complex.continuous_im.comp_continuousOn ((hL'.comp hAcc hAD).sub (hL.mono inter_subset_left)))).add ha',?_⟩
  intro z hz
  have hAder : DifferentiableAt ℂ (reflectedTransition A) z := hAd.differentiableAt (hV.mem_nhds hz.2)
  have hAden : deriv (reflectedTransition A) z≠0 :=
    QuantumZipper.CA.deriv_ne_zero_of_injOn hV hAd hAi hz.2
  have hEq : ∀ᶠ v in 𝓝 z,v∈(puncDisc:Set ℂ) ∧ reflectedTransition A v∈(puncDisc:Set ℂ) ∧
      chart (e'.inv t) (reflectedTransition A v)=F (chart (e.inv s) v) := by
    filter_upwards [hDV.mem_nhds hz] with v hv
    rw [hsame hv.1]
    exact ⟨hPV hv,hAP v hv,hphysical v hv⟩
  have h := actual_relative_phase he he' (hPV hz) (by rw [hsame hz.1];exact hAP z hz)
    (hFO.differentiableAt (hO.mem_nhds (hAO z hz))) (harg _ (hAO z hz)) hAder hAden hEq
  simpa only [b,relativeArgument,hsame hz.1,←hWF (hAO z hz)] using h

end IGBlueprint.Lib.N24_3
