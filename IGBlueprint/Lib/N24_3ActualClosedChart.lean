import IGBlueprint.Lib.N24_3CanonicalClosedTransition
import IGBlueprint.Lib.N24_3ClosedDiskConjugacy

set_option autoImplicit false
noncomputable section
open Set Filter Topology Metric
namespace IGBlueprint.Lib.N24_3
open IGBlueprint IGBlueprint.Lib N21_3 N74_1Collar SphereTopology

/-- For each actual physical prefix, choose its normalized chart
transition and take the canonical closed extension. It has a
holomorphic injective reflected annulus with physical clearance.
The normalization fixes the map on the disk, hence on its closure. -/
theorem actual_closed_chart {K L : Set ℂ} {s t : ℝ} {f g : SphereMap}
    (hKc : IsCompact K) (hK : (0:ℂ)∈K) (hL : (0:ℂ)∈L)
    (hf : reciprocalDisk K s f) (hg : reciprocalDisk L t g)
    (W : ℂ≃ₜℂ) (hW : W '' K=L)
    {O : Set ℂ} (hO : IsOpen O) (hKO : K⊆O)
    {F : ℂ→ℂ} (hFO : DifferentiableOn ℂ F O) (hWF : EqOn W F O) :
    ∃ A : ℂ→ℂ,ContinuousOn A (closure D) ∧ BijOn A D D ∧
      (∀ z∈D,g (pt (A z))=W.onePointCongr (f (pt z))) ∧
      (∀ q,‖q‖=1→‖A q‖=1) ∧
      ∃ r>0,r<1 ∧
        (let V := {z : ℂ|r<‖z‖ ∧ ‖z‖< r⁻¹}
         DifferentiableOn ℂ (reflectedTransition A) V ∧
         InjOn (reflectedTransition A) V ∧
         (∀ z∈V,reflectedTransition A z≠0) ∧
         (∀ z∈D∩V,f (pt z)∈pt '' O)) := by
  obtain ⟨T,hTc,hTD,hEq,δ,hδ,hΨ⟩ := actual_chart_circle_extension hKc hK hL hf hg W hW hO hKO hFO hWF
  obtain ⟨Ψ,hΨd,hΨi,hΨe,hΨsg⟩ := hΨ (-Real.pi) Real.pi
  obtain ⟨R,hR,hR1,hann⟩ := exists_annulus_in_full_collar hδ
  obtain ⟨ε,hε,-,hclear⟩ := reciprocal_collar_clearance hKc hf hO hKO
  obtain ⟨S,hS,hS1,hSann⟩ := exists_annulus_in_full_collar hε
  let r := max R S
  have hr : 0< r := hR.trans_le (le_max_left _ _)
  have hr1 : r<1 := max_lt hR1 hS1
  let V := {z : ℂ|r<‖z‖ ∧ ‖z‖< r⁻¹}
  have hV : IsOpen V := (isOpen_lt continuous_const continuous_norm).inter
    (isOpen_lt continuous_norm continuous_const)
  have hVR : V⊆{z : ℂ|R<‖z‖ ∧ ‖z‖<R⁻¹} := fun z hz=>
    ⟨(le_max_left _ _).trans_lt hz.1,hz.2.trans_le ((inv_le_inv₀ hr hR).2 (le_max_left _ _))⟩
  have hVS : V⊆{z : ℂ|S<‖z‖ ∧ ‖z‖<S⁻¹} := fun z hz=>
    ⟨(le_max_right _ _).trans_lt hz.1,hz.2.trans_le ((inv_le_inv₀ hr hS).2 (le_max_right _ _))⟩
  have hsub := hVR.trans hann
  have hd : DifferentiableOn ℂ Ψ V := hΨd.mono hsub
  have hi : InjOn Ψ V := hΨi.mono hsub
  have he : EqOn Ψ T (D∩V) := hΨe.mono (inter_subset_inter_right _ hsub)
  have hsg (z : ℂ) (hz : z∈V) := hΨsg z (hsub hz)
  let A := closedTransition T
  have hAD : EqOn A T D := fun z hz=>by simp [A,closedTransition,hz]
  have hne (z : ℂ) (hz : z∈D) (hz0 : z≠0) : T z≠0 := by
    intro ht
    have hh := hEq z hz
    rw [ht,hg.2.1] at hh
    have hp : f (pt z)=pole := W.onePointCongr.injective (hh.symm.trans (by rfl))
    exact hz0 (OnePoint.coe_injective (hf.1.1.2.2.1.injOn (mem_image_of_mem pt hz)
      (mem_image_of_mem pt (mem_ball_self one_pos)) (hp.trans hf.2.1.symm)))
  have hcont : ContinuousOn A (closure D) := by
    intro z hz
    by_cases hzD : z∈D
    · apply ((hTc z hzD).continuousAt (isOpen_ball.mem_nhds hzD)).continuousWithinAt.congr_of_eventuallyEq
      · filter_upwards [nhdsWithin_le_nhds (isOpen_ball.mem_nhds hzD)] with v hv
        exact hAD hv
      · exact hAD hzD
    · have hz1 : ‖z‖=1 := by
        have hle : ‖z‖≤1 := by rw [show (D:Set ℂ)=Metric.ball 0 1 from rfl,closure_ball _ one_ne_zero] at hz;exact mem_closedBall_zero_iff.1 hz
        exact le_antisymm hle (le_of_not_gt fun h=>hzD (mem_ball_zero_iff.2 h))
      have hzV : z∈V := by change r<‖z‖ ∧ ‖z‖< r⁻¹;rw [hz1];exact ⟨hr1,(one_lt_inv₀ hr).2 hr1⟩
      apply (hd.differentiableAt (hV.mem_nhds hzV)).continuousAt.continuousWithinAt.congr_of_eventuallyEq
      · filter_upwards [self_mem_nhdsWithin,nhdsWithin_le_nhds (hV.mem_nhds hzV)] with v hv hv'
        exact closedTransition_eq_reflection hr hr1 hd he hv hv'.1
      · exact closedTransition_eq_reflection hr hr1 hd he hz hzV.1
  have hbijT : BijOn T D D := by
    refine ⟨hTD,?_,?_⟩
    · intro x hx y hy hxy
      apply OnePoint.coe_injective
      apply hf.1.1.2.2.1.injOn (mem_image_of_mem pt hx) (mem_image_of_mem pt hy)
      apply W.onePointCongr.injective
      rw [←hEq x hx,←hEq y hy,hxy]
    · intro z hz
      have hcomp : W.onePointCongr '' unboundedComp K=unboundedComp L := by
        rw [←hW];exact unboundedComp_chart_image (W:=W) (f:=W) (fun _ _=>rfl)
      have hzL := hg.1.1.2.2.1.mapsTo (mem_image_of_mem pt hz)
      rw [←hcomp] at hzL
      obtain ⟨w,hw,hwEq⟩ := hzL
      obtain ⟨x,⟨v,hv,rfl⟩,rfl⟩ := hf.1.1.2.2.1.surjOn hw
      exact ⟨v,hv,OnePoint.coe_injective (hg.1.1.2.2.1.injOn
        (mem_image_of_mem pt (hTD hv)) (mem_image_of_mem pt hz) ((hEq v hv).trans hwEq))⟩
  have hunit (q : ℂ) (hq : ‖q‖=1) : ‖A q‖=1 := by
    have hqV : q∈V := by change r<‖q‖ ∧ ‖q‖< r⁻¹;rw [hq];exact ⟨hr1,(one_lt_inv₀ hr).2 hr1⟩
    change ‖closedTransition T q‖=1
    rw [closedTransition_eq_reflection hr hr1 hd he (N20_2.mem_closure_D hq) hqV.1]
    exact (hsg q hqV).2.1 hq
  have heA : EqOn Ψ A (D∩V) := fun z hz=>(he hz).trans (hAD hz.1).symm
  have href := reflectedTransition_eq_annulus hr hr1 hd heA hsg (fun z hz h0=>by rw [hAD hz];exact hne z hz h0)
  refine ⟨A,hcont,hbijT.congr hAD.symm,fun z hz=>by rw [hAD hz];exact hEq z hz,hunit,r,hr,hr1,
    hd.congr href,?_,?_,?_⟩
  · intro x hx y hy h
    exact hi hx hy (by rw [←href hx,←href hy];exact h)
  · intro z hz
    rw [href hz]
    rcases lt_trichotomy ‖z‖ 1 with hl|heq|hg
    · rw [he ⟨mem_ball_zero_iff.2 hl,hz⟩]
      exact hne z (mem_ball_zero_iff.2 hl) (norm_pos_iff.1 (hr.trans hz.1))
    · exact norm_pos_iff.1 (by rw [(hsg z hz).2.1 heq];norm_num)
    · exact norm_pos_iff.1 (zero_lt_one.trans ((hsg z hz).2.2 hg))
  · intro z hz
    exact (hclear (-Real.pi) Real.pi z ⟨hz.1,N74_1Collar.V_mono (by linarith) (hSann (hVS hz.2))⟩).1

end IGBlueprint.Lib.N24_3
