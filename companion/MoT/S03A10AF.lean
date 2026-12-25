import MoT.S03A4
import MoT.S03A2M

/-!
# A10a, part F: the logarithm of the area of a small ball under a continuous addition

`lg γ ε h w = γ⁻¹ log μ_h(B_ε(w))`. The text: "The log changes, for a continuous addition, by a value between the minimum and maximum of the
addition on the small ball."
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped NNReal ENNReal Real

namespace MoT.S03A10A

open MoT.Anc MoT.S03S2 MoT.Sk03

def lg (γ ε : ℝ) {U : Window} (h : Fld U) (w : ℂ) : ℝ := γ⁻¹ * Real.log (qArea γ h (Metric.ball w ε)).toReal

theorem log_cmp {a b : ℝ≥0∞} (hb : b ≠ ⊤) {p q : ℝ} (h1 : a ≤ ENNReal.ofReal (Real.exp p) * b) (h2 : ENNReal.ofReal (Real.exp q) * b ≤ a)
    (h0 : a ≠ 0 ∨ b ≠ 0) : a ≠ 0 ∧ b ≠ 0 ∧ q ≤ Real.log a.toReal - Real.log b.toReal ∧ Real.log a.toReal - Real.log b.toReal ≤ p := by
  have e : ∀ t, ENNReal.ofReal (Real.exp t) ≠ 0 := fun t => (ENNReal.ofReal_pos.2 (Real.exp_pos t)).ne'
  have hb0 : b ≠ 0 := fun h => by
    rw [h, mul_zero] at h1
    rcases h0 with h0 | h0
    · exact h0 (le_antisymm h1 zero_le)
    · exact h0 h
  have ha0 : a ≠ 0 := fun h => by
    rw [h] at h2
    exact mul_ne_zero (e q) hb0 (le_antisymm h2 zero_le)
  have ht : ∀ t, ENNReal.ofReal (Real.exp t) * b ≠ ⊤ := fun t => ENNReal.mul_ne_top ENNReal.ofReal_ne_top hb
  have ha : a ≠ ⊤ := ne_top_of_le_ne_top (ht p) h1
  have pa := ENNReal.toReal_pos ha0 ha
  have pb := ENNReal.toReal_pos hb0 hb
  have h1' := ENNReal.toReal_mono (ht p) h1
  have h2' := ENNReal.toReal_mono ha h2
  rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (Real.exp_pos _).le] at h1' h2'
  have l1 := Real.log_le_log pa h1'
  have l2 := Real.log_le_log (mul_pos (Real.exp_pos q) pb) h2'
  rw [Real.log_mul (Real.exp_pos _).ne' pb.ne', Real.log_exp] at l1 l2
  exact ⟨ha0, hb0, by linarith, by linarith⟩

variable {γ : ℝ} {U V : Window}

/-- The area is local. -/
theorem area_restr (hγ : γ ∈ Ioo 0 2) (hV : V ≤ U) {h : Fld U} (H : AreaGood γ h) {B : Set ℂ} (hB : B ⊆ points V) (hm : MeasurableSet B) :
    qArea γ (restrictField V h) B = qArea γ h B := by
  have := (S03A4.area_chart hγ H (conf_incl hV)).2 B hB hm
  rwa [chg_incl γ hV, image_id] at this

theorem fin_ball {w : ℂ} {ε : ℝ} {h : Fld V} (H : AreaGood γ h) (hB : Metric.closedBall w ε ⊆ points V) : qArea γ h (Metric.ball w ε) ≠ ⊤ :=
  ((measure_mono Metric.ball_subset_closedBall).trans_lt (H.lim.2.1 _ (isCompact_closedBall _ _) hB)).ne

theorem lg_add (hγ : γ ∈ Ioo 0 2) (hV : V ≤ U) {h : Fld U} {T : Fld V} {u : ℂ → ℝ} (hu : ContinuousOn u (points V))
    (he : restrictField V h = T + regular V u) (Gh : AreaGood γ h) (GT : AreaGood γ T) {w : ℂ} {ε t : ℝ}
    (hB : Metric.closedBall w ε ⊆ points V) (h0 : qArea γ h (Metric.ball w ε) ≠ 0 ∨ qArea γ T (Metric.ball w ε) ≠ 0)
    (ht : ∀ x ∈ Metric.ball w ε, |u x - u w| ≤ t) :
    qArea γ h (Metric.ball w ε) ≠ 0 ∧ qArea γ T (Metric.ball w ε) ≠ 0 ∧ |lg γ ε h w - lg γ ε T w - u w| ≤ t := by
  have hBV : Metric.ball w ε ⊆ points V := Metric.ball_subset_closedBall.trans hB
  have hm : MeasurableSet (Metric.ball w ε) := Metric.isOpen_ball.measurableSet
  have hg : 0 < γ := hγ.1
  have e : qArea γ h (Metric.ball w ε) = ∫⁻ x in Metric.ball w ε, ENNReal.ofReal (Real.exp (γ * u x)) ∂qArea γ T := by
    rw [← area_restr hγ hV Gh hBV hm, he, (S03A2M.area_add hγ GT hu).2, withDensity_apply _ hm]
  have h1 : qArea γ h (Metric.ball w ε) ≤ ENNReal.ofReal (Real.exp (γ * (u w + t))) * qArea γ T (Metric.ball w ε) := by
    rw [e, ← setLIntegral_const]
    refine setLIntegral_mono' hm fun x hx => ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2 ?_)
    exact mul_le_mul_of_nonneg_left (by linarith [(abs_le.1 (ht x hx)).2]) hg.le
  have h2 : ENNReal.ofReal (Real.exp (γ * (u w - t))) * qArea γ T (Metric.ball w ε) ≤ qArea γ h (Metric.ball w ε) := by
    rw [e, ← setLIntegral_const]
    refine setLIntegral_mono' hm fun x hx => ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2 ?_)
    exact mul_le_mul_of_nonneg_left (by linarith [(abs_le.1 (ht x hx)).1]) hg.le
  obtain ⟨a1, a2, a3, a4⟩ := log_cmp (fin_ball GT hB) h1 h2 h0
  refine ⟨a1, a2, ?_⟩
  have e2 : lg γ ε h w - lg γ ε T w - u w = γ⁻¹ * (Real.log (qArea γ h (Metric.ball w ε)).toReal -
      Real.log (qArea γ T (Metric.ball w ε)).toReal - γ * u w) := by
    unfold lg; field_simp
  rw [e2, abs_mul, abs_of_pos (inv_pos.2 hg), inv_mul_le_iff₀ hg, abs_le]
  constructor <;> linarith

end MoT.S03A10A
