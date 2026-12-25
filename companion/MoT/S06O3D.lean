import MoT.S06O3C
import MoT.S03F4A
import MoT.S06O3B

/-!
# O3, part D: the past of a good field, continuity in the cut
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped NNReal ENNReal Real Classical ContDiff

namespace MoT.S06O3

open Anc6
open S03F5 (bdC bdC_sum right_le)

/-! ## The past of a good field -/

theorem decay_ser (H : Fld quantumStrip) (x₀ : ℝ) (z : ℂ) :
    decay H x₀ (z + x₀) = ser (fun n => mode (n + 1) H x₀) z := by
  unfold decay ser
  have e1 : (z + x₀).re - x₀ = z.re := by simp
  have e2 : (z + x₀).im = z.im := by simp
  rw [e1, e2]

theorem decay_past {H : Fld quantumStrip} (hH : GoodModes H) (x₀ : ℝ) (z : ℂ) :
    decay H x₀ (z + x₀) = pastDecay (past H x₀) z := by
  rw [decay_ser]
  unfold ser pastDecay
  simp only [eq_rule (hH.exist _) x₀]

theorem known_past {H : Fld quantumStrip} (hH : GoodModes H) (d x₀ : ℝ) :
    known d (slide x₀ H) = pastKnown d (past H x₀) := by
  funext z
  unfold known pastKnown
  rw [decay_slide', mode_slide', zero_add, decay_past hH, eq_rule (hH.exist 0) x₀]

theorem slow_past {H : Fld quantumStrip} (hH : GoodModes H) (x₀ : ℝ) : Slow (past H x₀) := by
  obtain ⟨C, hC0, hC⟩ := coef_of_growth hH.growth
  obtain ⟨N, hN⟩ := exists_nat_ge (C * (2 + |x₀|) ^ 3)
  refine ⟨N, fun n => ?_⟩
  rw [← eq_rule (hH.exist (n + 1)) x₀]
  refine (hC n x₀).trans ?_
  push_cast
  gcongr

theorem pastField_past {H : Fld quantumStrip} (hH : GoodModes H) (d x₀ : ℝ) :
    pastField d (past H x₀) = regular rightStrip (known d (slide x₀ H)) := by
  rw [pastField, ite_eq_left (slow_past hH x₀), known_past hH]

/-! ## Continuity in the cut -/

theorem continuous_decay' {H : Fld quantumStrip} (hH : GoodModes H) (φ : Test rightStrip) :
    Continuous fun x₀ : ℝ => ∫ z, decay H x₀ (z + x₀) * φ z := by
  obtain ⟨C, hC0, hC⟩ := coef_of_growth hH.growth
  obtain ⟨δ, hδ, hφ⟩ := test_away φ
  simp only [decay_ser]
  refine continuous_iff_continuousAt.2 fun x₁ => ?_
  set B := C * (2 + (|x₁| + 1)) ^ 3
  have hB : 0 ≤ B := mul_nonneg hC0 (by positivity)
  have hc : ∀ x ∈ Metric.ball x₁ 1, ∀ n : ℕ, |mode (n + 1) H x| ≤ B * ((n + 1 : ℕ) : ℝ) ^ 2 := fun x hx n => by
    rw [Metric.mem_ball, Real.dist_eq] at hx
    have h1 : |x| ≤ |x₁| + 1 := by linarith [abs_sub_abs_le_abs_sub x x₁]
    refine (hC n x).trans ?_
    push_cast
    simp only [B]
    gcongr
  have hφi : Integrable (φ : ℂ → ℝ) := φ.continuous.integrable_of_hasCompactSupport φ.hasCompactSupport
  refine continuousAt_of_dominated (bound := fun z => (∑' n, bdC B δ n) * |φ z|) ?_ ?_ (hφi.abs.const_mul _)
    (Eventually.of_forall fun z => ?_)
  · filter_upwards [Metric.ball_mem_nhds x₁ one_pos] with x hx
    exact (S03F4.integrable_mul_test (ser_loc hB (hc x hx)) φ).aestronglyMeasurable
  · filter_upwards [Metric.ball_mem_nhds x₁ one_pos] with x hx
    refine Eventually.of_forall fun z => ?_
    rw [norm_mul, Real.norm_eq_abs (φ z)]
    by_cases h0 : φ z = 0
    · simp [h0]
    · exact mul_le_mul_of_nonneg_right (ser_le hB (hc x hx) hδ (hφ z h0)) (abs_nonneg _)
  · by_cases h0 : φ z = 0
    · simp only [h0, mul_zero]; exact continuousAt_const
    · refine ContinuousAt.mul ?_ continuousAt_const
      have h : ContinuousOn (fun x => ser (fun n => mode (n + 1) H x) z) (Metric.ball x₁ 1) :=
        continuousOn_tsum (fun n => (((hH.exist (n + 1)).1.mul continuous_const).mul continuous_const).continuousOn)
          (bdC_sum B hδ) fun n x hx => ser_term_le hB (hc x hx) (hφ z h0) n
      exact h.continuousAt (Metric.ball_mem_nhds x₁ one_pos)

theorem continuous_fresh' {H : Fld quantumStrip} (hH : GoodModes H) (d : ℝ) (φ : Test rightStrip) :
    Continuous fun x₀ : ℝ => fresh d (slide x₀ H) φ := by
  have e : ∀ x₀ : ℝ, fresh d (slide x₀ H) φ = slide x₀ H (asTest quantumStrip φ) -
      (mode 0 H x₀ * ∫ z, φ z) - (d * ∫ z : ℂ, z.re * φ z) - ∫ z, decay H x₀ (z + x₀) * φ z := fun x₀ => by
    obtain ⟨C, hC⟩ := slow_past hH x₀
    have hl := slow_loc ⟨C, hC⟩ d
    show restrictField rightStrip (slide x₀ H) φ - regular rightStrip (known d (slide x₀ H)) φ = _
    rw [Lib.N2_3R.restrictField_apply right_le, known_past hH, Lib.N25_2.regular_apply hl]
    have hφi : Integrable (φ : ℂ → ℝ) := φ.continuous.integrable_of_hasCompactSupport φ.hasCompactSupport
    have i1 : Integrable fun z : ℂ => z.re * φ z :=
      (Complex.continuous_re.mul φ.continuous).integrable_of_hasCompactSupport φ.hasCompactSupport.mul_left
    have i2 : Integrable fun z => pastDecay (past H x₀) z * φ z := S03F4.integrable_mul_test
      (ser_loc (c := fun n => rule (n + 1) (past H x₀)) (Nat.cast_nonneg C) hC) φ
    have h1 : ∫ z, pastKnown d (past H x₀) z * φ z =
        rule 0 (past H x₀) * (∫ z, φ z) + d * (∫ z : ℂ, z.re * φ z) + ∫ z, pastDecay (past H x₀) z * φ z := by
      rw [← integral_const_mul, ← integral_const_mul, ← integral_add (hφi.const_mul _) (i1.const_mul _),
        ← integral_add (f := fun z : ℂ => rule 0 (past H x₀) * φ z + d * (z.re * φ z))
          ((hφi.const_mul _).add (i1.const_mul _)) i2]
      exact integral_congr_ae (Eventually.of_forall fun z => by simp only [pastKnown]; ring)
    rw [h1, ← eq_rule (hH.exist 0) x₀]
    simp only [decay_past hH]
    ring
  simp only [e]
  exact (((continuous_slide' H _).sub ((hH.exist 0).1.mul continuous_const)).sub continuous_const).sub
    (continuous_decay' hH φ)

end MoT.S06O3
