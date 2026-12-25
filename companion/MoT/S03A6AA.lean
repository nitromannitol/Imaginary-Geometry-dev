import LQGMetric.Papers.DFGPS.L2_1Cont
import MoT.S03A5F
import MoT.S03A5A

/-!
# 3.A6a, part A: the moment of order `q < 1` of the mass of one box

`box_small`: abstract form, Hölder with the value `Y k` of the field at the scale of the box, of variance `v + O(C)`.
`pair_box`: the covariance of two averages at a distance less than the larger scale, when the rest `f` of the kernel is `c + O(e)`.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open QuantumZipper.CameronMartin
open scoped NNReal ENNReal Real

namespace MoT.S03A6A

open MoT.S03A5 MoT.S03A1B MoT.S03F1

/-- **One box, abstract.** `D ω i` is at most `W` times the Wick exponential of `Y (e i)`; the variance of `Y k` is about `v` and the
covariance of all `Y (e i)` with `Y k` is at least `v - C`. -/
theorem box_small {Ω I T : Type} [MeasurableSpace Ω] [MeasurableSpace T] {P : Measure Ω} [IsProbabilityMeasure P] {Y : I → Ω → ℝ}
    (hY : IsGaussianProcess Y P) (hY0 : ∀ i, P[Y i] = 0) {m : Measure T} [SFinite m] {e : T → I} {D : Ω × T → ℝ≥0∞} (hD : Measurable D)
    {W : ℝ≥0∞} (hW : W ≠ ⊤) (hDW : ∀ᵐ i ∂m, ∀ ω, D (ω, i) ≤ W * wk Y P (e i) ω) {k : I} (hk : Measurable (Y k)) {q : ℝ} (h0 : 0 < q) (h1 : q < 1)
    {v C : ℝ} (hv : covK Y P k k ≤ v + C) (hc : ∀ᵐ i ∂m, v - C ≤ covK Y P (e i) k) :
    ∫⁻ ω, (∫⁻ i, D (ω, i) ∂m) ^ q ∂P ≤ (W * m univ) ^ q * ex (-(v * (q * (1 - q) / 2)) + 3 / 2 * |C|) := by
  have hq : 0 < 1 - q := by linarith
  have hF : Measurable fun ω => ∫⁻ i, D (ω, i) ∂m := hD.lintegral_prod_right'
  refine (holder_small hF.aemeasurable hk.aemeasurable h0 h1 (1 - q)).trans ?_
  have e1 : ∫⁻ ω, (∫⁻ i, D (ω, i) ∂m) * ex (-(1 - q) * Y k ω) ∂P ≤ W * m univ * ex (-(1 - q) * (v - C) + (1 - q) ^ 2 * (v + C) / 2) := by
    have : ∀ ω, (∫⁻ i, D (ω, i) ∂m) * ex (-(1 - q) * Y k ω) = ∫⁻ i, D (ω, i) * ex (-(1 - q) * Y k ω) ∂m := fun ω =>
      (lintegral_mul_const' _ _ (ex_ne_top _)).symm
    simp only [this]
    rw [lintegral_lintegral_swap (hD.mul (measurable_ex.comp ((hk.comp measurable_fst).const_mul _))).aemeasurable]
    calc _ ≤ ∫⁻ _, W * ex (-(1 - q) * (v - C) + (1 - q) ^ 2 * (v + C) / 2) ∂m := by
          refine lintegral_mono_ae ?_
          filter_upwards [hDW, hc] with i hi1 hi2
          calc _ ≤ ∫⁻ ω, W * (wk Y P (e i) ω * ex (-(1 - q) * Y k ω)) ∂P := lintegral_mono fun ω => by
                rw [← mul_assoc]; exact mul_le_mul' (hi1 ω) le_rfl
            _ = W * ∫⁻ ω, wk Y P (e i) ω * ex (-(1 - q) * Y k ω) ∂P := lintegral_const_mul' _ _ hW
            _ ≤ _ := by
                rw [lintegral_wk_tilt hY hY0 (e i) k]
                refine mul_le_mul' le_rfl (ex_mono ?_)
                nlinarith [mul_le_mul_of_nonneg_left hv (sq_nonneg (1 - q)), mul_le_mul_of_nonneg_left hi2 hq.le]
      _ = _ := by rw [lintegral_const]; ring
  have e2 : ∫⁻ ω, ex ((1 - q) * q / (1 - q) * Y k ω) ∂P ≤ ex (q ^ 2 * (v + C) / 2) := by
    rw [mul_div_cancel_left₀ _ hq.ne', lintegral_exp_one hY hY0 k]
    exact ex_mono (by nlinarith [mul_le_mul_of_nonneg_left hv (sq_nonneg q)])
  refine (mul_le_mul' (ENNReal.rpow_le_rpow e1 h0.le) (ENNReal.rpow_le_rpow e2 hq.le)).trans ?_
  rw [ENNReal.mul_rpow_of_nonneg _ _ h0.le, ex_rpow, ex_rpow, mul_assoc, ← ex_add]
  refine mul_le_mul' le_rfl (ex_mono ?_)
  have e3 : (-(1 - q) * (v - C) + (1 - q) ^ 2 * (v + C) / 2) * q + q ^ 2 * (v + C) / 2 * (1 - q) =
      -(v * (q * (1 - q) / 2)) + 3 / 2 * (q * (1 - q)) * C := by ring
  rw [e3]
  have h3 : 0 ≤ q * (1 - q) := by positivity
  have h4 : q * (1 - q) ≤ 1 := by nlinarith
  nlinarith [abs_nonneg C, le_abs_self C, mul_le_mul_of_nonneg_left (le_abs_self C) h3, mul_le_mul_of_nonneg_right h4 (abs_nonneg C)]

variable {φ : ℂ → ℝ} {B : ℝ}

/-- **Two averages in one box.** -/
theorem pair_box (pφ : Prof B φ) {f : ℂ → ℂ → ℝ} (hf : Measurable fun p : ℂ × ℂ => f p.1 p.2) {t u : ℂ}
    {s s' c e : ℝ} (hs : s ≤ s') (htu : ‖t - u‖ ≤ Real.exp (-s))
    (hc : ∀ z w, φ (Real.exp s' • (z - t)) ≠ 0 → φ (Real.exp s • (w - u)) ≠ 0 → |f z w - c| ≤ e) :
    |pair (lk 0 f) (atScale φ t s') (atScale φ u s) - (s + c)| ≤ 2 * B + 80 + e := by
  have hψ := fine pφ.toDns (sub_nonneg.2 hs)
  have hid : ∀ x z : ℂ, Real.exp s • (x + Real.exp (-s) • z - x) = z := fun x z => by
    rw [add_sub_cancel_left, smul_smul, ← Real.exp_add, add_neg_cancel, Real.exp_zero, one_smul]
  have key := pair_prof (σ := 0) hψ pφ.toDns hf (Or.inl rfl) (t := t) (u := u) (s := s) (c := c) (e := e) fun z w hz hw => by
    refine hc _ _ ?_ (by rwa [hid])
    intro h0
    refine hz ?_
    unfold atScale
    have e5 : Real.exp s' = Real.exp (s' - s) * Real.exp s := by rw [← Real.exp_add]; congr 1; ring
    rw [e5, mul_smul, hid, Complex.real_smul] at h0
    rw [sub_zero, h0, mul_zero]
  rw [atScale_atScale] at key
  have h2 := lam_all le_rfl zero_le_one hψ pφ (Real.exp s • (t - u))
  have h3 : max 0 (Real.log ‖Real.exp s • (t - u)‖) = 0 := max_eq_left (Real.log_nonpos (norm_nonneg _) (by
    rw [norm_smul, Real.norm_of_nonneg (Real.exp_pos s).le]
    calc _ ≤ Real.exp s * Real.exp (-s) := mul_le_mul_of_nonneg_left htu (Real.exp_pos s).le
      _ = 1 := by rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]))
  rw [h3] at h2
  have k1 := abs_le.1 key
  have k2 := abs_le.1 h2
  exact abs_le.2 ⟨by linarith [k1.1, k2.2], by linarith [k1.2, k2.1]⟩

end MoT.S03A6A
