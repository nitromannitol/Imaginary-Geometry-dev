import IGBlueprint.Lib.N46_2FinGroA
import IGBlueprint.Lib.N34_5FinSamLvl
import IGBlueprint.Lib.N9_2Koebe

/-!
# Node 46.2: the bound in the disk

`disk_of_logs`: with the distortion theorem, the logarithmic bound in a domain becomes the bound of `fieldGrowth` in the disk.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped Real

namespace IGBlueprint.Lib.N46_2Fin
open IGBlueprint IGBlueprint.Lib
open QuantumZipper.CA.Koebe

theorem disk_of_logs {f : ℂ → ℝ} {U : Window} (h : Logs f (points U)) {t : ℝ} {F : SphereMap} (hF : normalizedDisk U t F) :
    ∃ C : ℝ, 0 < C ∧ ∀ z ∈ D, |f (localCoord F z)| ≤ C * (1 - Real.log (1 - ‖z‖)) := by
  obtain ⟨α, β, N, hb⟩ := h
  set φ := localCoord F with hφ
  have hD : (D : Set ℂ) = ball 0 1 := by
    rfl
  have hd : DifferentiableOn ℂ φ (ball 0 1) := hD ▸ N34_5Fin.chart_diff hF
  have hi : InjOn φ (ball 0 1) := hD ▸ N34_5Fin.chart_inj hF
  have h0 : φ 0 = 0 := by
    show value (F (pt 0)) = 0
    rw [hF.2.1]; rfl
  have himg : ∀ w ∉ points U, w ∈ (φ '' ball 0 1)ᶜ := fun w hw ⟨z, hz, h⟩ => hw (h ▸ (N34_5Fin.chart_val hF (hD ▸ hz)).1)
  set c := ‖deriv φ 0‖ with hc
  have hc0 : 0 < c := norm_pos_iff.2 (QuantumZipper.CA.deriv_ne_zero_of_injOn isOpen_ball hd hi (mem_ball_self one_pos))
  set E := koebeDistExp with hE
  have hE0 : 0 < E := koebeDistExp_pos
  set κ := koebeCovConst with hκ
  have hκ0 : 0 < κ := koebeCovConst_pos
  have hl2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hl21 : Real.log 2 < 1 := by linarith [Real.log_two_lt_d9]
  set K := |Real.log c| + |Real.log (κ * c)| + 1 with hK
  have hK0 : 0 < K := by positivity
  refine ⟨|α| + |β| * (N + 1 + K / Real.log 2 + (E + 1) / Real.log 2) + 1, by positivity, fun z hz => ?_⟩
  have hz1 : z ∈ ball (0 : ℂ) 1 := hD ▸ hz
  have hz' : ‖z‖ < 1 := mem_ball_zero_iff.1 hz1
  set x := 1 - ‖z‖ with hx
  have hx0 : 0 < x := by linarith
  have hx1 : x ≤ 1 := by linarith [norm_nonneg z]
  set L := -Real.log x with hL
  have hL0 : 0 ≤ L := by rw [hL]; linarith [Real.log_nonpos hx0.le hx1]
  have ex : ∀ a : ℝ, x ^ a = Real.exp (-(a * L)) := fun a => by
    rw [Real.rpow_def_of_pos hx0, hL]; ring_nf
  have g1 : ‖φ z‖ ≤ c * Real.exp (E * L) := by
    have h1 := norm_sub_le_growth_global hd hi hz1
    rw [h0, sub_zero, dist_zero_right, div_one, ex, neg_mul, neg_neg] at h1
    refine h1.trans ?_
    have h2 : 0 ≤ c * Real.exp (E * L) := by positivity
    nlinarith [norm_nonneg z]
  have g2 : ∀ w ∉ points U, κ * c * Real.exp (-((E + 1) * L)) ≤ dist (φ z) w := fun w hw => by
    have h1 := koebeCovConst_mul_le_infDist_of_mem hd hi hz1
    have h2 := distortion_le_norm_deriv hd hi hz1
    rw [dist_zero_right, div_one, ex] at h2
    rw [dist_zero_right] at h1
    refine le_trans ?_ (h1.trans (infDist_le_dist_of_mem (himg w hw)))
    have h3 : x = Real.exp (-L) := by rw [hL, neg_neg, Real.exp_log hx0]
    calc κ * c * Real.exp (-((E + 1) * L)) = κ * x * (c * Real.exp (-(E * L))) := by
          conv_rhs => rw [h3]
          rw [show -((E + 1) * L) = -L + -(E * L) by ring, Real.exp_add]; ring
      _ ≤ κ * x * ‖deriv φ z‖ := mul_le_mul_of_nonneg_left h2 (by positivity)
  set m := ⌈(K + (E + 1) * L) / Real.log 2⌉₊ with hm
  have hm1 : (K + (E + 1) * L) / Real.log 2 ≤ m := Nat.le_ceil _
  have hm2 : (m : ℝ) < (K + (E + 1) * L) / Real.log 2 + 1 := Nat.ceil_lt_add_one (by positivity)
  have hnm : K + (E + 1) * L ≤ ((N + m : ℕ) : ℝ) * Real.log 2 := by
    have h1 := (div_le_iff₀ hl2).1 hm1
    push_cast
    have : (0 : ℝ) ≤ N * Real.log 2 := by positivity
    linarith
  have h2n : ((2 : ℝ)) ^ (N + m) = Real.exp (((N + m : ℕ) : ℝ) * Real.log 2) := by
    rw [Real.exp_nat_mul, Real.exp_log (by norm_num)]
  have hlc := neg_abs_le (Real.log c)
  have hlc' := le_abs_self (Real.log c)
  have hlk := neg_abs_le (Real.log (κ * c))
  have key := hb (N + m) (Nat.le_add_right _ _) (φ z) (by
    rw [h2n]
    refine g1.trans ?_
    rw [← Real.exp_log hc0, ← Real.exp_add]
    refine Real.exp_le_exp.2 (le_trans ?_ hnm)
    have := abs_nonneg (Real.log (κ * c))
    linarith) (fun w hw => by
    refine lt_of_lt_of_le ?_ (g2 w hw)
    rw [one_div, inv_pow, h2n, ← Real.exp_neg, ← Real.exp_log (mul_pos hκ0 hc0), ← Real.exp_add]
    conv_lhs => rw [← Real.exp_log (show (0 : ℝ) < 2 by norm_num), ← Real.exp_add, Real.exp_log (show (0 : ℝ) < 2 by norm_num)]
    refine Real.exp_lt_exp.2 ?_
    have := abs_nonneg (Real.log c)
    linarith)
  refine key.trans ?_
  rw [show 1 - Real.log x = 1 + L by rw [hL]; ring]
  have k1 : β * ((N + m : ℕ) : ℝ) ≤ |β| * (N + 1 + K / Real.log 2 + (E + 1) / Real.log 2 * L) := by
    refine (mul_le_mul_of_nonneg_right (le_abs_self β) (Nat.cast_nonneg _)).trans (mul_le_mul_of_nonneg_left ?_ (abs_nonneg _))
    push_cast
    have : (K + (E + 1) * L) / Real.log 2 = K / Real.log 2 + (E + 1) / Real.log 2 * L := by ring
    linarith
  have k2 : 0 ≤ |β| * (N + 1 + K / Real.log 2) := by positivity
  have k3 : 0 ≤ |β| * ((E + 1) / Real.log 2) := by positivity
  have k4 := le_abs_self α
  have k5 := mul_nonneg (abs_nonneg α) hL0
  have k6 := mul_nonneg k2 hL0
  nlinarith

end IGBlueprint.Lib.N46_2Fin
