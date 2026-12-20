import IGBlueprint.Lib.N21_2ChartRead
import IGBlueprint.Lib.N21_3Coef
import IGBlueprint.Lib.N21_3Meas
import Mathlib.MeasureTheory.Function.SpecialFunctions.RCLike

set_option autoImplicit false
noncomputable section
open Set Filter Topology Metric MeasureTheory
open scoped Real NNReal ENNReal Classical
namespace IGBlueprint.Lib.N21_2
open IGBlueprint IGBlueprint.Lib N21_3

variable {Ω : Type} [MeasurableSpace Ω]

/-- A normalized continuous logarithm on the disk is measurably
recoverable from the exponential along its radial segment. -/
theorem measurable_normalized_log {L f : Ω→ℂ→ℂ}
    (hL : ∀ ω,ContinuousOn (L ω) D) (h0 : ∀ ω,L ω 0=0)
    (he : ∀ ω z,z∈D → Complex.exp (L ω z)=f ω z)
    (hf : ∀ z∈D,Measurable (fun ω=>f ω z)) {w : ℂ} (hw : w∈D) :
    Measurable (fun ω=>L ω w) := by
  let q (t : ℝ) : ℂ := max 0 (min t 1) • w
  have hq (t : ℝ) : q t∈D := by
    change max 0 (min t 1) • w ∈ ball (0:ℂ) 1
    rw [mem_ball_zero_iff,norm_smul,Real.norm_eq_abs,abs_of_nonneg (le_max_left _ _)]
    exact (mul_le_of_le_one_left (norm_nonneg _) (max_le (by norm_num) (min_le_right _ _))).trans_lt (mem_ball_zero_iff.1 hw)
  have hqc : Continuous q := (continuous_const.max (continuous_id.min continuous_const)).smul continuous_const
  let P (ω : Ω) (t : ℝ) : ℂ := f ω (q t)/(‖f ω (q t)‖:ℂ)
  have hPm : Measurable P := Measurable.of_eval fun t=>
    (hf (q t) (hq t)).div (Complex.continuous_ofReal.measurable.comp (hf (q t) (hq t)).norm)
  let PP (ω : Ω) (t : ℝ) : ℂ × ℂ := (P ω t,0)
  have hPP : Measurable PP := Measurable.of_eval fun t=>((measurable_pi_apply t).comp hPm).prodMk measurable_const
  have hPl (ω : Ω) : P ω = fun t=>cis (L ω (q t)).im := by
    funext t
    change f ω (q t)/(‖f ω (q t)‖:ℂ)=_
    rw [← he ω (q t) (hq t),Complex.norm_exp]
    unfold cis
    have hE : Complex.exp (L ω (q t))=Complex.exp ((L ω (q t)).re:ℂ)*Complex.exp ((L ω (q t)).im*Complex.I) := by
      rw [← Complex.exp_add,Complex.re_add_im]
    rw [hE,← Complex.ofReal_exp]
    field_simp [Complex.ofReal_ne_zero.2 (Real.exp_pos _).ne']
  have hV (ω : Ω) : Continuous (fun t=>(L ω (q t)).im) :=
    Complex.continuous_im.comp ((hL ω).comp_continuous hqc hq)
  have hIm : (fun ω=>(L ω w).im) = fun ω=>liftInc (P ω) 0 1 := by
    funext ω
    rw [hPl ω,liftInc_eq (hV ω) 0 (by norm_num : 0≤(1:ℝ))]
    simp [q,h0]
  have him : Measurable fun ω=>(L ω w).im := by
    rw [hIm]
    change Measurable ((fun y : ℝ → ℂ × ℂ=>liftInc (fun t=>(y t).1) 0 1) ∘ PP)
    exact (measurable_liftInc 0 1).comp hPP
  have hre : Measurable fun ω=>(L ω w).re := by
    have hEq : (fun ω=>(L ω w).re)=fun ω=>Real.log ‖f ω w‖ := by
      funext ω
      rw [← he ω w hw,Complex.norm_exp,Real.log_exp]
    rw [hEq]
    exact Real.measurable_log.comp (hf w hw).norm
  exact measurable_of_re_im hre him

theorem measurable_denQ_of_generated {e : Ω→PlaneRay} (he : Measurable e)
    (hg : ∀ ω,(e ω).generated) (s : ℝ) {w : ℂ} (hw : w∈D) :
    Measurable (fun ω=>denQ (e ω) s w) := by
  by_cases hz : w=0
  · subst w
    have hEq : (fun ω=>denQ (e ω) s 0)=fun _=>1 := funext fun ω=>(denQ_props ((hg ω s).2.2.2 s le_rfl).2.1.1).2.2
    rw [hEq]
    exact measurable_const
  · have hEq : (fun ω=>denQ (e ω) s w)=fun ω=>(Real.exp s:ℂ)*recipChart ((e ω).inv s) w/w := by
      funext ω
      rw [denQ,dslope_of_ne _ hz,slope_def_field,recipChart_zero ((hg ω s).2.2.2 s le_rfl).2.1.1,sub_zero,sub_zero]
      ring
    rw [hEq]
    exact ((measurable_recipChart_of_generated he hg s hw).const_mul _).div_const _

theorem measurable_denL_of_generated {e : Ω→PlaneRay} (he : Measurable e)
    (hg : ∀ ω,(e ω).generated) (s : ℝ) {w : ℂ} (hw : w∈D) :
    Measurable (fun ω=>denL (e ω) s w) := by
  let F (ω : Ω) (z : ℂ) := if z∈D then recipChart ((e ω).inv s) z else 0
  have hF (z : ℂ) : Measurable (fun ω=>F ω z) := by
    by_cases hz : z∈D
    · simp only [F,hz,if_true]
      exact measurable_recipChart_of_generated he hg s hz
    · simp only [F,hz,if_false]
      exact measurable_const
  obtain ⟨d,hd,hde⟩ := N4_6FieldRandom.exists_measurable_deriv_at hF w
  have heq : (fun ω=>denL (e ω) s w)=fun ω=>(Real.exp s:ℂ)*d ω := by
    funext ω
    have hder := ((differentiableOn_recipChart ((hg ω s).2.2.2 s le_rfl).2.1.1 (zero_mem_trace _ _)).differentiableAt (isOpen_ball.mem_nhds hw)).hasDerivAt
    have hEq : F ω =ᶠ[𝓝 w] recipChart ((e ω).inv s) := eventuallyEq_of_mem (isOpen_ball.mem_nhds hw) fun z hz=>by
      change (if z∈D then recipChart ((e ω).inv s) z else 0)=_
      rw [if_pos (show z∈D from hz)]
    have hder' := hder.congr_of_eventuallyEq hEq
    rw [denL,hde ω hder'.differentiableAt,hder'.deriv]
  rw [heq]
  exact hd.const_mul _

theorem measurable_extQ_of_generated {e : Ω→PlaneRay} (he : Measurable e)
    (hg : ∀ ω,(e ω).generated) (s : ℝ) {w : ℂ} (hw : w∈D) :
    Measurable (fun ω=>extQ (e ω) s w) := by
  refine measurable_normalized_log (L:=fun ω=>extQ (e ω) s) (f:=fun ω z=>(denQ (e ω) s z)⁻¹) (fun ω=>?_ )
    (fun ω=>extDisc_zero _) (fun ω z hz=>?_ ) (fun z hz=>(measurable_denQ_of_generated he hg s hz).inv) hw
  · have hf := ((hg ω s).2.2.2 s le_rfl).2.1.1
    exact (differentiableOn_extDisc hf (extLog_Q_spec hf).1 (extLog_Q_spec hf).2.1).continuousOn
  · have hf := ((hg ω s).2.2.2 s le_rfl).2.1.1
    by_cases h0 : z=0
    · subst z
      rw [extQ,extDisc_zero,Complex.exp_zero,(denQ_props hf).2.2,inv_one]
    · exact eq_inv_of_mul_eq_one_left (exp_extQ_mul_denQ hf ⟨hz,h0⟩)

theorem measurable_extL_of_generated {e : Ω→PlaneRay} (he : Measurable e)
    (hg : ∀ ω,(e ω).generated) (s : ℝ) {w : ℂ} (hw : w∈D) :
    Measurable (fun ω=>extL (e ω) s w) := by
  refine measurable_normalized_log (L:=fun ω=>extL (e ω) s) (f:=fun ω z=>(denL (e ω) s z)⁻¹) (fun ω=>?_ )
    (fun ω=>extDisc_zero _) (fun ω z hz=>?_ ) (fun z hz=>(measurable_denL_of_generated he hg s hz).inv) hw
  · have hf := ((hg ω s).2.2.2 s le_rfl).2.1.1
    exact (differentiableOn_extDisc hf (extLog_L_spec hf).1 (extLog_L_spec hf).2.1).continuousOn
  · have hf := ((hg ω s).2.2.2 s le_rfl).2.1.1
    by_cases h0 : z=0
    · subst z
      rw [extL,extDisc_zero,Complex.exp_zero,(denL_props hf).2.2,inv_one]
    · exact eq_inv_of_mul_eq_one_left (exp_extL_mul_denL hf ⟨hz,h0⟩)

end IGBlueprint.Lib.N21_2
