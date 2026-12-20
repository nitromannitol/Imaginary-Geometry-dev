import IGBlueprint.Lib.N62_4ChartLawSquare
import Mathlib.Topology.MetricSpace.Contracting

/-!
# Q007 §1: maps close to a dilation

Advisor answer 007 §1, "Room for a prescribed compact piece": "On a sufficiently small such
event `ℜ R_X' > 0` gives univalence by integration along segments, and `R_X(closed D) ⋐ D`.
For any compact `K ⊂ D` choose `d` and rational `0 < a < b < c < 1` with `max_K |z| < d a`.
Then `K ⊂ R_X(D_a)` throughout a positive-probability event by Rouché."

This module is deterministic. Its hypothesis is a uniform bound `‖A_X − log d‖ ≤ ε` on the
closed disk, and it derives the conclusions by elementary estimates. In place of the real part
and Rouché it uses the mean value inequality and a contraction.

* `continuousOn_logCode`: `A_X` is continuous on the closed disk.
* `norm_exp_sub_le`, `primCode_sub_dil`, `dil_lipschitz`: `‖R_X' − d‖ ≤ 2 d ε`, hence
  `‖R_X(z) − d z‖ ≤ 2 d ε ‖z‖` on the closed disk and `R_X − d·id` is `2 d ε`-Lipschitz on the disk.
* `injOn_primCode_of_near`: for `ε < 1/2`, `R_X` is injective on the disk.
* `norm_primCode_le_of_near`: `‖R_X(z)‖ ≤ d (1 + 2ε)` on the closed disk.
* `closedBall_subset_image_of_near`: `closedBall 0 r ⊆ R_X '' closedBall 0 s` when
  `r ≤ d s (1 − 2ε)` and `s < 1` (Banach fixed point).
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory Set Metric Filter Topology
namespace IGBlueprint.Lib.N62_4ChartLaw

theorem continuousOn_logCode {X : ℕ → ℝ} (hX : AbsGood X) :
    ContinuousOn (logCode X) (closedBall 0 1) := by
  refine continuousOn_tsum (u := fun n => ‖coef X n‖)
    (fun n => (continuous_const.mul (continuous_pow n)).continuousOn) (summable_norm_coef hX) ?_
  intro n z hz
  rw [norm_mul, norm_pow]
  exact mul_le_of_le_one_right (norm_nonneg _)
    (pow_le_one₀ (norm_nonneg _) (mem_closedBall_zero_iff.1 hz))

/-- The derivative of `R_X` is close to `d`. -/
theorem norm_exp_sub_le {X : ℕ → ℝ} {d ε : ℝ} (hd : 0 < d) (hε : ε ≤ 1 / 2)
    (h : ∀ z ∈ closedBall (0 : ℂ) 1, ‖logCode X z - Real.log d‖ ≤ ε) {z : ℂ}
    (hz : z ∈ closedBall (0 : ℂ) 1) :
    ‖Complex.exp (logCode X z) - d‖ ≤ d * (2 * ε) := by
  have hw := h z hz
  have hd' : (d : ℂ) ≠ 0 := by exact_mod_cast hd.ne'
  have hexp : Complex.exp (logCode X z) - d =
      d * (Complex.exp (logCode X z - Real.log d) - 1) := by
    rw [Complex.exp_sub, ← Complex.ofReal_exp, Real.exp_log hd]
    field_simp
  rw [hexp, norm_mul, Complex.norm_real, Real.norm_of_nonneg hd.le]
  refine mul_le_mul_of_nonneg_left ?_ hd.le
  exact (Complex.norm_exp_sub_one_le (hw.trans (by linarith))).trans (by linarith)

/-- `‖R_X(z) − d z‖ ≤ 2 d ε ‖z‖` on the closed disk. -/
theorem primCode_sub_dil {X : ℕ → ℝ} (hX : AbsGood X) {d ε : ℝ} (hd : 0 < d) (hε : ε ≤ 1 / 2)
    (h : ∀ z ∈ closedBall (0 : ℂ) 1, ‖logCode X z - Real.log d‖ ≤ ε) {z : ℂ}
    (hz : z ∈ closedBall (0 : ℂ) 1) :
    ‖primCode X z - d * z‖ ≤ d * (2 * ε) * ‖z‖ := by
  have hseg : ∀ t ∈ Set.uIcc (0 : ℝ) 1, (t : ℂ) * z ∈ closedBall (0 : ℂ) 1 := by
    intro t ht
    rw [Set.uIcc_of_le zero_le_one] at ht
    rw [mem_closedBall_zero_iff, norm_mul, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg ht.1]
    rw [mem_closedBall_zero_iff] at hz
    nlinarith [norm_nonneg z, ht.2]
  have hcont : ContinuousOn (fun t : ℝ => Complex.exp (logCode X ((t : ℂ) * z))) (Set.uIcc 0 1) :=
    (continuousOn_logCode hX).cexp.comp (Continuous.continuousOn (by fun_prop)) hseg
  have heq : primCode X z - d * z =
      z * ∫ t in (0 : ℝ)..1, (Complex.exp (logCode X ((t : ℂ) * z)) - d) := by
    rw [intervalIntegral.integral_sub hcont.intervalIntegrable intervalIntegrable_const,
      intervalIntegral.integral_const, primCode]
    simp only [sub_zero, one_smul]
    ring
  rw [heq, norm_mul, mul_comm (d * (2 * ε))]
  refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
  have hb := intervalIntegral.norm_integral_le_of_norm_le_const (a := 0) (b := 1)
    (C := d * (2 * ε)) (f := fun t : ℝ => Complex.exp (logCode X ((t : ℂ) * z)) - d)
    (fun t ht => norm_exp_sub_le hd hε h (hseg t (Set.uIoc_subset_uIcc ht)))
  simpa only [sub_zero, abs_one, mul_one] using hb

/-- `R_X − d·id` is `2 d ε`-Lipschitz on the disk. -/
theorem dil_lipschitz {X : ℕ → ℝ} (hX : AbsGood X) {d ε : ℝ} (hd : 0 < d) (hε : ε ≤ 1 / 2)
    (h : ∀ z ∈ closedBall (0 : ℂ) 1, ‖logCode X z - Real.log d‖ ≤ ε) {z w : ℂ}
    (hz : z ∈ ball (0 : ℂ) 1) (hw : w ∈ ball (0 : ℂ) 1) :
    ‖(primCode X w - d * w) - (primCode X z - d * z)‖ ≤ d * (2 * ε) * ‖w - z‖ := by
  refine (convex_ball (0 : ℂ) 1).norm_image_sub_le_of_norm_hasDerivWithin_le
    (f := fun u => primCode X u - d * u) (f' := fun u => Complex.exp (logCode X u) - d)
    (fun u hu => ?_) (fun u hu => norm_exp_sub_le hd hε h (ball_subset_closedBall hu)) hz hw
  have hd1 := ((hasDerivAt_primCode hX hu).sub ((hasDerivAt_id u).const_mul (d : ℂ))).hasDerivWithinAt
    (s := ball (0 : ℂ) 1)
  rw [mul_one] at hd1
  exact hd1

/-- **Univalence on the disk.** -/
theorem injOn_primCode_of_near {X : ℕ → ℝ} (hX : AbsGood X) {d ε : ℝ} (hd : 0 < d)
    (hε : ε < 1 / 2) (h : ∀ z ∈ closedBall (0 : ℂ) 1, ‖logCode X z - Real.log d‖ ≤ ε) :
    InjOn (primCode X) (ball 0 1) := by
  intro z hz w hw hzw
  have hl := dil_lipschitz hX hd hε.le h hz hw
  have he : primCode X w - (d : ℂ) * w - (primCode X z - d * z) = d * (z - w) := by
    rw [← hzw]
    ring
  rw [he, norm_mul, Complex.norm_real, Real.norm_of_nonneg hd.le, norm_sub_rev] at hl
  have h0 : ‖w - z‖ = 0 := by
    by_contra hne
    have hpos : 0 < ‖w - z‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm hne)
    nlinarith [mul_pos hd hpos]
  exact (sub_eq_zero.1 (norm_eq_zero.1 h0)).symm

/-- **Clearance**: the closed disk is mapped into the disk of radius `d (1 + 2ε)`. -/
theorem norm_primCode_le_of_near {X : ℕ → ℝ} (hX : AbsGood X) {d ε : ℝ} (hd : 0 < d)
    (hε : ε ≤ 1 / 2) (h : ∀ z ∈ closedBall (0 : ℂ) 1, ‖logCode X z - Real.log d‖ ≤ ε) {z : ℂ}
    (hz : z ∈ closedBall (0 : ℂ) 1) : ‖primCode X z‖ ≤ d * (1 + 2 * ε) := by
  have h1 := primCode_sub_dil hX hd hε h hz
  have hz1 := mem_closedBall_zero_iff.1 hz
  have hε0 : 0 ≤ ε := (norm_nonneg _).trans (h 0 (mem_closedBall_self zero_le_one))
  calc ‖primCode X z‖ ≤ ‖(d : ℂ) * z‖ + ‖primCode X z - d * z‖ := norm_le_insert' _ _
    _ ≤ d * 1 + d * (2 * ε) * 1 := by
        rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hd.le]
        refine add_le_add (mul_le_mul_of_nonneg_left hz1 hd.le) (h1.trans ?_)
        exact mul_le_mul_of_nonneg_left hz1 (by positivity)
    _ = d * (1 + 2 * ε) := by ring

/-- **Coverage**: `closedBall 0 r ⊆ R_X '' closedBall 0 s` when `r ≤ d s (1 − 2ε)`, `s < 1`. -/
theorem closedBall_subset_image_of_near {X : ℕ → ℝ} (hX : AbsGood X) {d ε : ℝ} (hd : 0 < d)
    (hε : ε < 1 / 2) (h : ∀ z ∈ closedBall (0 : ℂ) 1, ‖logCode X z - Real.log d‖ ≤ ε)
    {r s : ℝ} (hs0 : 0 ≤ s) (hs1 : s < 1) (hrs : r ≤ d * s * (1 - 2 * ε)) :
    closedBall (0 : ℂ) r ⊆ primCode X '' closedBall 0 s := by
  intro w₀ hw₀
  have hε0 : 0 ≤ ε := (norm_nonneg _).trans (h 0 (mem_closedBall_self zero_le_one))
  have hd' : (d : ℂ) ≠ 0 := by exact_mod_cast hd.ne'
  set F : ℂ → ℂ := fun u => primCode X u - d * u with hF
  set T : ℂ → ℂ := fun u => (w₀ - F u) / d with hT
  have hsub : closedBall (0 : ℂ) s ⊆ ball 0 1 := closedBall_subset_ball hs1
  have hw₀' : ‖w₀‖ ≤ r := mem_closedBall_zero_iff.1 hw₀
  have hmaps : MapsTo T (closedBall 0 s) (closedBall 0 s) := by
    intro u hu
    have hu1 : ‖u‖ ≤ s := mem_closedBall_zero_iff.1 hu
    have hFu : ‖F u‖ ≤ d * (2 * ε) * ‖u‖ :=
      primCode_sub_dil hX hd hε.le h (ball_subset_closedBall (hsub hu))
    rw [mem_closedBall_zero_iff, hT, norm_div, Complex.norm_real, Real.norm_of_nonneg hd.le,
      div_le_iff₀ hd]
    calc ‖w₀ - F u‖ ≤ ‖w₀‖ + ‖F u‖ := norm_sub_le _ _
      _ ≤ r + d * (2 * ε) * s :=
          add_le_add hw₀' (hFu.trans (mul_le_mul_of_nonneg_left hu1 (by positivity)))
      _ ≤ s * d := by nlinarith
  have hlip : ∀ u ∈ closedBall (0 : ℂ) s, ∀ v ∈ closedBall (0 : ℂ) s,
      dist (T u) (T v) ≤ (2 * ε) * dist u v := by
    intro u hu v hv
    rw [dist_eq_norm, dist_eq_norm]
    have he : T u - T v = (F v - F u) / d := by
      rw [hT]
      field_simp
      ring
    rw [he, norm_div, Complex.norm_real, Real.norm_of_nonneg hd.le, div_le_iff₀ hd]
    have hl := dil_lipschitz hX hd hε.le h (hsub hu) (hsub hv)
    rw [norm_sub_rev v u] at hl
    simp only [hF]
    linarith
  set K : NNReal := ⟨2 * ε, by positivity⟩ with hK
  have hKc : ContractingWith K (hmaps.restrict T _ _) := by
    refine ⟨?_, LipschitzWith.of_dist_le_mul fun u v => ?_⟩
    · have hKv : (K : ℝ) = 2 * ε := rfl
      rw [← NNReal.coe_lt_coe, hKv, NNReal.coe_one]
      linarith
    · exact hlip u u.2 v v.2
  obtain ⟨y, hy, hfix, -⟩ := ContractingWith.exists_fixedPoint' isClosed_closedBall.isComplete
    hmaps hKc (mem_closedBall_self hs0) (edist_ne_top _ _)
  refine ⟨y, hy, ?_⟩
  have hTy : (w₀ - F y) / d = y := hfix
  have h2 : w₀ - F y = d * y := by
    rw [(div_eq_iff hd').1 hTy, mul_comm]
  simp only [hF] at h2
  linear_combination -h2

end IGBlueprint.Lib.N62_4ChartLaw
