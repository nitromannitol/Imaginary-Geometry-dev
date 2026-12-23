import IGBlueprint.Lib.N26_2V

/-!
# Node 27.6: the variance of a bump in a Greenian domain

`var_far`: the normalized bump of radius `δ ≤ 1` about any point `y` of the domain has variance at most
`A + B (log (1/δ) + log (1 + ‖y‖))`. The bump is compared with bumps of radius `1 + ‖y - z₀‖` about `y` and about a fixed point `z₀`,
and with a fixed bump about `z₀`, by the scale and translation estimates of node 26.2.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology Metric
open scoped Real NNReal ENNReal

namespace IGBlueprint.Lib.N27_6Fin

open IGBlueprint IGBlueprint.Lib.N26_2
open InteractingSLE.GFF (bumpFun bumpTest bumpMass bumpMass_pos coe_bumpTest)
open LQGMetric.GM (radProf)
open QuantumZipper (zeroGFFTestCov zeroSpace dirichletEnergyOn)

theorem four_sq (x y z t : ℝ) : t ^ 2 ≤ 4 * (x ^ 2 + (y - t) ^ 2 + (y - z) ^ 2 + (z - x) ^ 2) := by
  have h : ∀ a b c d : ℝ, (a + b + c + d) ^ 2 ≤ 4 * (a ^ 2 + b ^ 2 + c ^ 2 + d ^ 2) := fun a b c d => by
    nlinarith [sq_nonneg (a - b), sq_nonneg (a - c), sq_nonneg (a - d), sq_nonneg (b - c), sq_nonneg (b - d), sq_nonneg (c - d)]
  have h1 := h x (-(y - t)) (y - z) (z - x)
  have e : x + -(y - t) + (y - z) + (z - x) = t := by ring
  rw [e, neg_sq] at h1
  exact h1

theorem last_alg {κ w l₀ lz M LR ld ly : ℝ} (hM : 0 < M) (hκ : 0 ≤ κ) (hd : 0 ≤ ld) (h : LR ≤ lz + ly) :
    4 * κ + 4 * w + 8 * κ * l₀ + 16 * κ * LR + 8 * κ * ld ≤
      ((4 * κ + 4 * w + 8 * κ * l₀ + 16 * κ * lz) / M ^ 2 + 16 * κ / M ^ 2 * (ld + ly)) * M ^ 2 := by
  have : ((4 * κ + 4 * w + 8 * κ * l₀ + 16 * κ * lz) / M ^ 2 + 16 * κ / M ^ 2 * (ld + ly)) * M ^ 2 =
      4 * κ + 4 * w + 8 * κ * l₀ + 16 * κ * lz + 16 * κ * (ld + ly) := by field_simp
  rw [this]
  have a1 := mul_le_mul_of_nonneg_left h (by positivity : 0 ≤ 16 * κ)
  have a2 := mul_nonneg (by positivity : 0 ≤ 8 * κ) hd
  linarith

theorem var_far (U : Window) (hU : Greenian U) : ∃ A B : ℝ, 0 ≤ A ∧ 0 ≤ B ∧ ∀ (y : ℂ) (δ : ℝ) (hδ : 0 < δ) (_ : δ ≤ 1)
    (hB : closedBall y δ ⊆ points U), greenCov (points U) (bumpTest y hδ hB) (bumpTest y hδ hB) / (δ ^ 2 * bumpMass) ^ 2 ≤
      A + B * (-Real.log δ + Real.log (1 + ‖y‖)) := by
  have hadm := hU.2
  have hM0 : 0 < bumpMass := bumpMass_pos
  have he0 : 0 ≤ expNegInvGlue 1 := expNegInvGlue.nonneg _
  obtain ⟨z₀, hz₀⟩ := hU.1
  obtain ⟨ε, hε, hεU⟩ := Metric.isOpen_iff.1 U.isOpen z₀ hz₀
  obtain ⟨δ₀, hδ₀, hδ₀1, hδ₀e⟩ : ∃ d : ℝ, 0 < d ∧ d ≤ 1 ∧ d < ε :=
    ⟨min (ε / 2) 1, lt_min (half_pos hε) one_pos, min_le_right _ _, (min_le_left _ _).trans_lt (half_lt_self hε)⟩
  have hB₀ : closedBall z₀ δ₀ ⊆ points U := (closedBall_subset_ball hδ₀e).trans hεU
  set W := greenCov (points U) (bumpTest z₀ hδ₀ hB₀) (bumpTest z₀ hδ₀ hB₀) with hWd
  have hW0 : 0 ≤ W := LQGMetric.zeroGFFTestCov_self_nonneg hadm _
  set κ := 2 * Real.pi * bumpMass * expNegInvGlue 1 with hκ
  have hκ0 : 0 ≤ κ := mul_nonneg (by positivity) he0
  have hl0 : 0 ≤ -Real.log δ₀ := neg_nonneg.2 (Real.log_nonpos hδ₀.le hδ₀1)
  have hlz : 0 ≤ Real.log (1 + ‖z₀‖) := Real.log_nonneg (by linarith [norm_nonneg z₀])
  refine ⟨(4 * κ + 4 * (W / δ₀ ^ 4) + 8 * κ * (-Real.log δ₀) + 16 * κ * Real.log (1 + ‖z₀‖)) / bumpMass ^ 2, 16 * κ / bumpMass ^ 2,
    by positivity, by positivity, fun y δ hδ hδ1 hB => ?_⟩
  set R := 1 + ‖y - z₀‖ with hR
  have hR1 : 1 ≤ R := by linarith [norm_nonneg (y - z₀)]
  have hR0 : 0 < R := by linarith
  have hld : 0 ≤ -Real.log δ := neg_nonneg.2 (Real.log_nonpos hδ.le hδ1)
  have hly : 0 ≤ Real.log (1 + ‖y‖) := Real.log_nonneg (by linarith [norm_nonneg y])
  have hlR : Real.log R ≤ Real.log (1 + ‖z₀‖) + Real.log (1 + ‖y‖) := by
    rw [← Real.log_mul (by positivity) (by positivity)]
    refine Real.log_le_log hR0 ?_
    nlinarith [norm_sub_le y z₀, mul_nonneg (norm_nonneg z₀) (norm_nonneg y)]
  have hlR0 : 0 ≤ Real.log R := Real.log_nonneg hR1
  set V := 4 * κ + 4 * (W / δ₀ ^ 4) + 8 * κ * (-Real.log δ₀) + 16 * κ * Real.log R + 8 * κ * (-Real.log δ) with hV
  have hV0 : 0 ≤ V := by positivity
  have hm : 0 < (δ ^ 2 * bumpMass) ^ 2 := by positivity
  have key : greenCov (points U) (bumpTest y hδ hB) (bumpTest y hδ hB) ≤ δ ^ 4 * V := by
    refine cov_le_of_forall hadm _ (by positivity) fun f hf hE => ?_
    have hf1 : ContDiff ℝ 1 f := hf.1.of_le (by simp)
    have hfs : HasCompactSupport f := hf.2.1
    have hDE : ∫ z, ‖fderiv ℝ f z‖ ^ 2 = 2 * Real.pi * dirichletEnergyOn U f := by
      rw [QuantumZipper.K3.energy_eq_of_tsupport_subset hf.2.2, ← mul_assoc, mul_inv_cancel₀ (by positivity), one_mul]
    have hby : ∫ x, f x * bumpTest y hδ hB x = δ ^ 2 * ∫ w, f (y + δ • w) * radProf 1 w := integral_mul_bumpFun f y hδ
    have hbi : ∫ x, f x * bumpTest z₀ hδ₀ hB₀ x = δ₀ ^ 2 * ∫ w, f (z₀ + δ₀ • w) * radProf 1 w := integral_mul_bumpFun f z₀ hδ₀
    have ha := sq_le_cov hadm (bumpTest z₀ hδ₀ hB₀) hf hE
    rw [hbi] at ha
    have hb := shift_est hf1 hfs z₀ (y - z₀) hR0
    have hshift : ∀ w : ℂ, z₀ + R • w + (y - z₀) = y + R • w := fun w => by abel
    simp only [hshift] at hb
    have hc := scale_est hf1 hfs y hδ (hδ1.trans hR1)
    have hd := scale_est hf1 hfs z₀ hδ₀ (hδ₀1.trans hR1)
    rw [Real.log_div hR0.ne' hδ.ne'] at hc
    rw [Real.log_div hR0.ne' hδ₀.ne'] at hd
    rw [hby]
    rw [hDE] at hb hc hd
    set E := dirichletEnergyOn U f with hEd
    set a1 := ∫ w, f (y + δ • w) * radProf 1 w
    set a2 := ∫ w, f (y + R • w) * radProf 1 w
    set a3 := ∫ w, f (z₀ + R • w) * radProf 1 w
    set a4 := ∫ w, f (z₀ + δ₀ • w) * radProf 1 w
    have hv : ‖y - z₀‖ ^ 2 * (R ^ 2)⁻¹ ≤ 1 := by
      rw [← div_eq_mul_inv, div_le_one (by positivity)]
      have := norm_nonneg (y - z₀)
      rw [hR]; nlinarith
    have hb2 : (a2 - a3) ^ 2 ≤ κ * E := by
      refine hb.trans ?_
      calc 4 * (bumpMass / 2) * (‖y - z₀‖ ^ 2 * expNegInvGlue 1 * (R ^ 2)⁻¹ * (2 * Real.pi * E) / 2)
          = κ * E * (‖y - z₀‖ ^ 2 * (R ^ 2)⁻¹) := by rw [hκ]; ring
        _ ≤ κ * E * 1 := mul_le_mul_of_nonneg_left hv (mul_nonneg hκ0 hE.le)
        _ = _ := mul_one _
    have hc2 : (a2 - a1) ^ 2 ≤ 2 * κ * (Real.log R - Real.log δ) * E := by
      refine hc.trans_eq ?_
      rw [hκ]; ring
    have hd2 : (a3 - a4) ^ 2 ≤ 2 * κ * (Real.log R - Real.log δ₀) * E := by
      refine hd.trans_eq ?_
      rw [hκ]; ring
    have ha2 : a4 ^ 2 ≤ W / δ₀ ^ 4 * E := by
      rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
      calc a4 ^ 2 * δ₀ ^ 4 = (δ₀ ^ 2 * a4) ^ 2 := by ring
        _ ≤ _ := ha
    have h4 := four_sq a4 a2 a3 a1
    have h5 : a1 ^ 2 ≤ V * E := by
      refine h4.trans ?_
      have : V * E = 4 * (W / δ₀ ^ 4 * E + 2 * κ * (Real.log R - Real.log δ) * E + κ * E +
          2 * κ * (Real.log R - Real.log δ₀) * E) := by rw [hV]; ring
      rw [this]; linarith
    calc (δ ^ 2 * a1) ^ 2 = δ ^ 4 * a1 ^ 2 := by ring
      _ ≤ δ ^ 4 * (V * E) := mul_le_mul_of_nonneg_left h5 (by positivity)
      _ = _ := by ring
  rw [div_le_iff₀ hm]
  refine key.trans ?_
  have e : (δ ^ 2 * bumpMass) ^ 2 = δ ^ 4 * bumpMass ^ 2 := by ring
  rw [e]
  have h6 := last_alg (w := W / δ₀ ^ 4) (l₀ := -Real.log δ₀) hM0 hκ0 hld hlR
  calc δ ^ 4 * V ≤ δ ^ 4 * _ := mul_le_mul_of_nonneg_left h6 (by positivity)
    _ = _ := by ring

end IGBlueprint.Lib.N27_6Fin
