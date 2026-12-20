import IGBlueprint.Lib.N21_2EarlyScale
import IGBlueprint.Lib.N21_3Coef

set_option autoImplicit false
noncomputable section
open Set Filter Topology Metric
open scoped Real NNReal ENNReal
namespace IGBlueprint.Lib.N21_2
open IGBlueprint IGBlueprint.Lib N21_3

theorem denQ_L_near_one {e : PlaneRay} {s : ℝ}
    (hf : reciprocalDisk (e.trace s) s (e.inv s)) {w : ℂ} (hw : ‖w‖≤1/2) :
    ‖denQ e s w-1‖≤N4_5U.kC*‖w‖ ∧ ‖denL e s w-1‖≤N4_5U.kC*‖w‖ := by
  let f (z : ℂ) := (Real.exp s:ℂ)*recipChart (e.inv s) z
  have hd : DifferentiableOn ℂ f D := (differentiableOn_recipChart hf (zero_mem_trace _ _)).const_mul _
  have hi : InjOn f D := fun x hx y hy h=>
    injOn_recipChart hf (zero_mem_trace _ _) hx hy (mul_left_cancel₀ (Complex.ofReal_ne_zero.2 (Real.exp_pos _).ne') h)
  have hf0 : f 0=0 := by simp [f,recipChart_zero hf]
  have hf1 : deriv f 0=1 := by
    have hder := ((differentiableOn_recipChart hf (zero_mem_trace _ _)).differentiableAt (ball_mem_nhds 0 one_pos)).hasDerivAt.const_mul (Real.exp s:ℂ)
    rw [hder.deriv]
    exact (denL_props hf).2.2
  have hwd : w∈D := mem_ball_zero_iff.2 (by linarith)
  have hder := ((differentiableOn_recipChart hf (zero_mem_trace _ _)).differentiableAt (isOpen_ball.mem_nhds hwd)).hasDerivAt.const_mul (Real.exp s:ℂ)
  constructor
  · by_cases hw0 : w=0
    · subst w
      simp [(denQ_props hf).2.2]
    · have hb := N4_5U.norm_sub_linear_le hd hi (show ‖w‖≤(1:ℝ)/2 from hw) one_pos
      rw [hf0,hf1,sub_zero,one_mul,norm_one,mul_one,div_one] at hb
      have hh : f w-w=w*(denQ e s w-1) := by
        rw [denQ,dslope_of_ne _ hw0,slope_def_field,recipChart_zero hf,sub_zero,sub_zero]
        dsimp [f]
        field_simp [hw0]
      rw [hh,norm_mul] at hb
      exact (le_of_mul_le_mul_left (show ‖w‖*‖denQ e s w-1‖≤‖w‖*(N4_5U.kC*‖w‖) by nlinarith) (norm_pos_iff.2 hw0))
  · have hb := N4_5U.norm_deriv_sub_le hd hi (show ‖w‖≤(1:ℝ)/2 from hw) one_pos
    rw [hf1,norm_one,mul_one,div_one] at hb
    rw [hder.deriv] at hb
    exact hb

private theorem normalized_log_small {L F : ℂ→ℂ} (hL : ContinuousOn L D) (hF : ContinuousOn F D)
    (hL0 : L 0=0) (hF0 : F 0=1) (he : ∀ w∈D,Complex.exp (L w)=(F w)⁻¹)
    {δ : ℝ} (hδ : 0<δ) (hδ1 : δ≤1)
    (hbound : ∀ w∈ball (0:ℂ) δ,‖F w-1‖<1/2) :
    ∀ w∈ball (0:ℂ) δ,L w= -Complex.log (F w) := by
  have hsub : ball (0:ℂ) δ⊆D := ball_subset_ball hδ1
  have hpos (w : ℂ) (hw : w∈ball (0:ℂ) δ) : 0<(F w).re := by
    have hb := hbound w hw
    have hre := Complex.abs_re_le_norm (F w-1)
    simp only [Complex.sub_re,Complex.one_re] at hre
    linarith [(abs_le.mp hre).1]
  have hc : ContinuousOn (fun w=>-Complex.log (F w)) (ball (0:ℂ) δ) :=
    ((hF.mono hsub).clog (fun w hw=>Complex.mem_slitPlane_iff.2 (Or.inl (hpos w hw)))).neg
  haveI : PreconnectedSpace (ball (0:ℂ) δ) :=
    Subtype.preconnectedSpace (s:=ball (0:ℂ) δ) (convex_ball _ _).isPreconnected
  have heq : ∀ w∈ball (0:ℂ) δ,Complex.exp (L w)=Complex.exp (-Complex.log (F w)) := by
    intro w hw
    rw [he w (hsub hw),Complex.exp_neg,Complex.exp_log (fun hn=>by have h:=hpos w hw;rw [hn,Complex.zero_re] at h;exact (lt_irrefl _ h))]
  have h0 : L 0= -Complex.log (F 0) := by rw [hL0,hF0,Complex.log_one,neg_zero]
  have h := Complex.isCoveringMap_exp.eq_of_comp_eq
    (continuousOn_iff_continuous_restrict.1 (hL.mono hsub)) (continuousOn_iff_continuous_restrict.1 hc)
    (funext fun w=>Subtype.ext (heq w w.2)) ⟨0,mem_ball_self hδ⟩ h0
  exact fun w hw=>congrFun h ⟨w,hw⟩

/-- Both normalized exterior logarithmic corrections are uniformly
small sufficiently close to the centre of every disk chart. -/
theorem extLogs_uniform_small (ε : ℝ) (hε : 0<ε) :
    ∃ δ>0,δ<1 ∧ ∀ {e : PlaneRay} {s : ℝ},reciprocalDisk (e.trace s) s (e.inv s) →
      ∀ w∈ball (0:ℂ) δ,‖extQ e s w‖<ε ∧ ‖extL e s w‖<ε := by
  have hc := continuousAt_clog (Complex.mem_slitPlane_iff.2 (Or.inl (by simp : (0:ℝ)<(1:ℂ).re)))
  obtain ⟨η,hη,hη'⟩ := Metric.continuousAt_iff.1 hc ε hε
  let δ := min (1/4) (min η (1/2)/(2*N4_5U.kC))
  have hδ : 0<δ := lt_min (by norm_num) (div_pos (lt_min hη (by norm_num)) (by have := N4_5U.kC_pos;positivity))
  have hδ1 : δ<1 := (min_le_left _ _).trans_lt (by norm_num)
  refine ⟨δ,hδ,hδ1,?_⟩
  intro e s hf w hw
  have hb (v : ℂ) (hv : v∈ball (0:ℂ) δ) :
      ‖denQ e s v-1‖<min η (1/2) ∧ ‖denL e s v-1‖<min η (1/2) := by
    have hv' := mem_ball_zero_iff.1 hv
    have hnorm := denQ_L_near_one hf (show ‖v‖≤1/2 by linarith [min_le_left (1/4:ℝ) (min η (1/2)/(2*N4_5U.kC))])
    have hlim : N4_5U.kC*‖v‖<min η (1/2) := by
      have hh := hv'.trans_le (min_le_right (1/4:ℝ) (min η (1/2)/(2*N4_5U.kC)))
      have h' := (lt_div_iff₀ (by have := N4_5U.kC_pos;positivity : 0<2*N4_5U.kC)).1 hh
      nlinarith [lt_min hη (by norm_num : (0:ℝ)<1/2)]
    exact ⟨hnorm.1.trans_lt hlim,hnorm.2.trans_lt hlim⟩
  have hQ : ∀ v∈D,Complex.exp (extQ e s v)=(denQ e s v)⁻¹ := by
    intro v hv
    by_cases h0 : v=0
    · subst v;rw [extQ,extDisc_zero,Complex.exp_zero,(denQ_props hf).2.2,inv_one]
    · exact eq_inv_of_mul_eq_one_left (exp_extQ_mul_denQ hf ⟨hv,h0⟩)
  have hL : ∀ v∈D,Complex.exp (extL e s v)=(denL e s v)⁻¹ := by
    intro v hv
    by_cases h0 : v=0
    · subst v;rw [extL,extDisc_zero,Complex.exp_zero,(denL_props hf).2.2,inv_one]
    · exact eq_inv_of_mul_eq_one_left (exp_extL_mul_denL hf ⟨hv,h0⟩)
  have hQeq := normalized_log_small (differentiableOn_extDisc hf (extLog_Q_spec hf).1 (extLog_Q_spec hf).2.1).continuousOn
    (denQ_props hf).1.continuousOn (extDisc_zero _) (denQ_props hf).2.2 hQ hδ hδ1.le (fun v hv=>(hb v hv).1.trans_le (min_le_right _ _)) w hw
  have hLeq := normalized_log_small (differentiableOn_extDisc hf (extLog_L_spec hf).1 (extLog_L_spec hf).2.1).continuousOn
    (denL_props hf).1.continuousOn (extDisc_zero _) (denL_props hf).2.2 hL hδ hδ1.le (fun v hv=>(hb v hv).2.trans_le (min_le_right _ _)) w hw
  change extQ e s w= -Complex.log (denQ e s w) at hQeq
  change extL e s w= -Complex.log (denL e s w) at hLeq
  rw [hQeq,hLeq,norm_neg,norm_neg]
  have h1 := hη' (show dist (denQ e s w) 1<η from by rw [dist_eq_norm];exact (hb w hw).1.trans_le (min_le_left _ _))
  have h2 := hη' (show dist (denL e s w) 1<η from by rw [dist_eq_norm];exact (hb w hw).2.trans_le (min_le_left _ _))
  simpa only [Complex.log_one,dist_zero_right] using And.intro h1 h2

end IGBlueprint.Lib.N21_2
