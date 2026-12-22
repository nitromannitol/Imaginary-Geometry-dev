import IGBlueprint.Lib.N24_3PhysicalArgumentSpec
import IGBlueprint.Lib.N24_3ActualClosedChart
import IGBlueprint.Lib.N24_3MarkedPathRead

set_option autoImplicit false
noncomputable section
open Set Filter Topology Metric MeasureTheory
open TopologicalSpace (NonemptyCompacts)
namespace IGBlueprint.Lib.N24_3
open IGBlueprint IGBlueprint.Lib N21_3 N23_1 N20_0
attribute [local instance] N21_3.ncSigma N21_3.ncBorel

/-- A single Borel boundary read agrees with the actual absolute
argument of every physical pair of normalized hull charts having
a common local analytic interface. -/
theorem exists_actual_boundary_read (W : ℂ≃ₜℂ) {a : ℂ→ℝ} (ha : Measurable a) :
    ∃ B : (NonemptyCompacts ℂ×NonemptyCompacts ℂ)× ℂ→ℝ,Measurable B ∧
      ∀ (e y : PlaneRay) (s t : ℝ) (K L : NonemptyCompacts ℂ)
      (hK : K∈ExteriorHull) (hL : L∈ExteriorHull)
      (hKs : (K:Set ℂ)=e.trace s) (hLt : (L:Set ℂ)=y.trace t)
      (he : reciprocalDisk (e.trace s) s (e.inv s))
      (hy : reciprocalDisk (y.trace t) t (y.inv t))
      (A : ℂ→ℂ) (hA : MapsTo A D D)
      (hchart : ∀ z∈D,y.inv t (pt (A z))=W.onePointCongr (e.inv s (pt z)))
      (r : ℝ) (hr : 0< r) (hr1 : r<1)
      (hAd : DifferentiableOn ℂ (reflectedTransition A) {z : ℂ|r<‖z‖ ∧ ‖z‖< r⁻¹})
      (hAi : InjOn (reflectedTransition A) {z : ℂ|r<‖z‖ ∧ ‖z‖< r⁻¹})
      (hAn : ∀ z∈{z : ℂ|r<‖z‖ ∧ ‖z‖< r⁻¹},reflectedTransition A z≠0)
      (O : Set ℂ) (hO : IsOpen O) (F : ℂ→ℂ) (hFO : DifferentiableOn ℂ F O)
      (hWF : EqOn W F O) (haO : ContinuousOn a (W '' O))
      (harg : ∀ x∈O,ArgOf (a (F x)) (deriv F x)⁻¹)
      (hclear : ∀ z∈D∩{z : ℂ|r<‖z‖ ∧ ‖z‖< r⁻¹},e.inv s (pt z)∈pt '' O),
      ∀ q,‖q‖=1→ B ((K,L),q)=closedArgument (relativeArgument e y s t W a A) q := by
  obtain ⟨R,hR,hRe⟩ := exists_relative_argument_read W ha
  obtain ⟨B,hB,hBe⟩ := exists_boundary_argument_read hR
  refine ⟨B,hB,?_⟩
  intro e y s t K L hK hL hKs hLt he hy A hA hchart r hr hr1 hAd hAi hAn O hO F hFO hWF haO harg hclear q hq
  let V := {z : ℂ|r<‖z‖ ∧ ‖z‖< r⁻¹}
  have hV : IsOpen V := (isOpen_lt continuous_const continuous_norm).inter
    (isOpen_lt continuous_norm continuous_const)
  have hqV : q∈V := by change r<‖q‖ ∧ ‖q‖< r⁻¹;rw [hq];exact ⟨hr1,(one_lt_inv₀ hr).2 hr1⟩
  have hqcl := N20_2.mem_closure_D hq
  let b := relativeArgument e y s t W a A
  obtain ⟨hb,hbarg⟩ := relative_argument_collar_spec he hy W hO hFO hWF haO harg
    hA hchart hr hr1 hAd hAi hclear
  have hdn (z : ℂ) (hz : z∈V) : deriv (reflectedTransition A) z≠0 :=
    QuantumZipper.CA.deriv_ne_zero_of_injOn hV hAd hAi hz
  have hzn (z : ℂ) (hz : z∈V) : z≠0 := norm_pos_iff.1 (hr.trans hz.1)
  let P (z : ℂ) := ((reflectedTransition A) z/z)^2/deriv (reflectedTransition A) z
  have hP : DifferentiableOn ℂ P V :=
    ((hAd.div differentiableOn_id hzn).pow 2).div (hAd.deriv hV) hdn
  have hPn (z : ℂ) (hz : z∈V) : P z≠0 :=
    div_ne_zero (pow_ne_zero _ (div_ne_zero (hAn z hz) (hzn z hz))) (hdn z hz)
  have hbc := (closedArgument_spec hV hP hPn hb hbarg).1
  have ht := N20_2.tendsto_rseq q
  have hseq : ∀ᶠ n in atTop,N20_2.rseq q n∈D∩V :=
    (ht.eventually (hV.mem_nhds hqV)).mono fun n hn=>⟨N20_2.rseq_mem hq n,hn⟩
  have hlim := (hbc q ⟨hqcl,hqV⟩).tendsto.comp
    (tendsto_nhdsWithin_iff.2 ⟨ht,hseq.mono fun n hn=>⟨subset_closure hn.1,hn.2⟩⟩)
  apply hBe K L q (closedArgument b q)
  apply hlim.congr'
  filter_upwards [hseq] with n hn
  let w := N20_2.rseq q n
  have hw : w∈(puncDisc:Set ℂ) := ⟨hn.1,hzn w hn.2⟩
  have hAw0 : A w≠0 := by
    intro h
    have heq := hchart w hw.1
    rw [h,hy.2.1] at heq
    have hp : e.inv s (pt w)=pole := W.onePointCongr.injective (heq.symm.trans (by rfl))
    exact hw.2 (OnePoint.coe_injective (he.1.1.2.2.1.injOn
      (mem_image_of_mem pt hw.1) (mem_image_of_mem pt (mem_ball_self one_pos)) (hp.trans he.2.1.symm)))
  have hAw : A w∈(puncDisc:Set ℂ) := ⟨hA hw.1,hAw0⟩
  have hphys : chart (y.inv t) (A w)=W (chart (e.inv s) w) := by
    apply OnePoint.coe_injective
    change pt (chart (y.inv t) (A w))=pt (W (chart (e.inv s) w))
    rw [←chart_spec hy hAw,hchart w hw.1,chart_spec he hw]
    rfl
  have hr := hRe e y s t K L hK hL hKs hLt he hy w hw (A w) hAw hphys
  have hwD : N20_2.rseq q n∈D := hw.1
  simpa only [Function.comp_apply,closedArgument,if_pos hwD,b,relativeArgument] using hr.symm

end IGBlueprint.Lib.N24_3
