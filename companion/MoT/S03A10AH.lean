import MoT.S03A10AF
import MoT.S03S2C

/-!
# A10a, part H: scaling

The text: "For this part scaling gives the log of the central mass [...], after the indicated deterministic subtraction." For the zero boundary
field `T` of the unit disk, `T ∘ ψ` with `ψ(x) = (x-w)/R` is the zero boundary field of `B_R(w)`, and
`γ⁻¹ log μ_{T∘ψ}(B_{R/2}(w)) = Q log R + γ⁻¹ log μ_T(B_{1/2}(0))`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped NNReal ENNReal Real

namespace MoT.S03A10A

open MoT.Anc MoT.S03S2 MoT.Sk03

def aff (w : ℂ) (R : ℝ) (x : ℂ) : ℂ := (R : ℂ)⁻¹ * (x - w)

theorem norm_aff (w : ℂ) {R : ℝ} (hR : 0 < R) (x : ℂ) : ‖aff w R x‖ = R⁻¹ * ‖x - w‖ := by
  unfold aff; rw [norm_mul, norm_inv, Complex.norm_real, Real.norm_of_nonneg hR.le]

theorem aff_ball (w : ℂ) {R : ℝ} (hR : 0 < R) (a : ℝ) : aff w R '' Metric.ball w (R * a) = Metric.ball 0 a := by
  have hR' : (R : ℂ) ≠ 0 := by exact_mod_cast hR.ne'
  ext y
  constructor
  · rintro ⟨x, hx, rfl⟩
    rw [mem_ball_zero_iff, norm_aff w hR, inv_mul_lt_iff₀ hR]
    exact mem_ball_iff_norm.1 hx
  · intro hy
    refine ⟨R * y + w, ?_, by unfold aff; field_simp; ring⟩
    rw [mem_ball_iff_norm, add_sub_cancel_right, norm_mul, Complex.norm_real, Real.norm_of_nonneg hR.le]
    exact mul_lt_mul_of_pos_left (mem_ball_zero_iff.1 hy) hR

theorem conf_aff (w : ℂ) {R : ℝ} (hR : 0 < R) : Conf (aff w R) (ballW w R) (ballW 0 1) := by
  have hR' : (R : ℂ)⁻¹ ≠ 0 := inv_ne_zero (by exact_mod_cast hR.ne')
  refine ⟨((differentiable_id.sub_const w).const_mul _).differentiableOn, fun x _ y _ h => ?_, fun x hx => ?_⟩
  · exact sub_left_injective (mul_left_cancel₀ hR' h)
  · have := mem_image_of_mem (aff w R) (show x ∈ Metric.ball w (R * 1) by rw [mul_one]; exact hx)
    rw [aff_ball w hR] at this; exact this

theorem corr_aff (γ : ℝ) (w : ℂ) {R : ℝ} (hR : 0 < R) (x : ℂ) : corr γ (aff w R) x = -(Q γ * Real.log R) := by
  have h : HasDerivAt (aff w R) ((R : ℂ)⁻¹ * 1) x := ((hasDerivAt_id x).sub_const w).const_mul _
  unfold corr
  rw [h.deriv, mul_one, norm_inv, Complex.norm_real, Real.norm_of_nonneg hR.le, Real.log_inv]; ring

theorem comp_zb_aff {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} (w : ℂ) {R : ℝ} (hR : 0 < R) {T : Ω → Fld (ballW 0 1)}
    (hT : GFF P T fun _ => 0) : GFF P (fun ω => S03F1.comp (ballW w R) (aff w R) (T ω)) fun _ => 0 := by
  refine comp_zb (conf_aff w hR) ?_ hT
  have := aff_ball w hR 1
  rw [mul_one] at this; exact this

theorem lg_scale {γ : ℝ} (hγ : γ ∈ Ioo 0 2) (w : ℂ) {R : ℝ} (hR : 0 < R) {T : Fld (ballW 0 1)} (G : AreaGood γ T)
    (h0 : qArea γ T (Metric.ball 0 (1 / 2)) ≠ 0) :
    lg γ (R / 2) (S03F1.comp (ballW w R) (aff w R) T) w - Q γ * Real.log R = lg γ (1 / 2) T 0 := by
  have hψ := conf_aff w hR
  set c := Q γ * Real.log R with hc
  obtain ⟨G1, h1⟩ := S03A4.area_chart hγ G hψ
  have hcc : ContinuousOn (fun _ : ℂ => c) (points (ballW w R)) := continuousOn_const
  have hcn : ContinuousOn (fun _ : ℂ => -c) (points (ballW w R)) := continuousOn_const
  have e1 : chg γ (ballW w R) (aff w R) T = S03F1.comp (ballW w R) (aff w R) T + regular (ballW w R) fun _ => -c := by
    rw [chg_eq γ hψ]
    congr 1
    exact reg_congr fun x _ => corr_aff γ w hR x
  have e2 : S03F1.comp (ballW w R) (aff w R) T = chg γ (ballW w R) (aff w R) T + regular (ballW w R) fun _ => c := by
    have h3 := reg_add (loc_cont hcn) (loc_cont hcc)
    simp only [neg_add_cancel] at h3
    rw [Lib.N25_2.regular_zero] at h3
    rw [e1, add_assoc, ← h3, add_zero]
  have hB : Metric.ball w (R / 2) ⊆ points (ballW w R) := Metric.ball_subset_ball (by linarith)
  have hi : aff w R '' Metric.ball w (R / 2) = Metric.ball 0 (1 / 2) := by
    rw [← aff_ball w hR (1 / 2), mul_one_div]
  have hf := fin_ball (w := 0) (ε := 1 / 2) G (Metric.closedBall_subset_ball (by norm_num))
  have e3 : qArea γ (S03F1.comp (ballW w R) (aff w R) T) (Metric.ball w (R / 2)) =
      ENNReal.ofReal (Real.exp (γ * c)) * qArea γ T (Metric.ball 0 (1 / 2)) := by
    rw [e2, (S03A2M.area_add hγ G1 hcc).2, withDensity_apply _ Metric.isOpen_ball.measurableSet, setLIntegral_const,
      h1 _ hB Metric.isOpen_ball.measurableSet, hi]
  unfold lg
  rw [e3, ENNReal.toReal_mul, ENNReal.toReal_ofReal (Real.exp_pos _).le, Real.log_mul (Real.exp_pos _).ne' (ENNReal.toReal_pos h0 hf).ne',
    Real.log_exp]
  have : γ ≠ 0 := hγ.1.ne'
  field_simp; ring

end MoT.S03A10A
