import IGBlueprint.Lib.RadialFlow

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric
open scoped NNReal Real ComplexConjugate

/-! # Node 21.3: the pointwise Hadamard variation along the radial flow

IG.tex 9160-9161: `∂_t log(g_t/z) = Q(g_t(z) W_t)`. For a solution `y` of the radial Loewner
equation `DiskSol W T z y` with `z ≠ 0`:

* `diskSol_ne_zero`: `y` never vanishes (backward uniqueness against the zero solution);
* `hasDerivWithinAt_log_norm_diskSol`: `t ↦ log ‖y t‖` has derivative
  `Re radQ (y t · cis(-W t))`, the Poisson kernel of the flow, at every `t ∈ [0, T]`;
* `radialMap_eq_of_le`: `radialMap W t z = y t` for `t ≤ T`, so the same holds for
  `t ↦ log |radialMap W t z / z|`. -/

namespace IGBlueprint.Lib.N21_3

open IGBlueprint IGBlueprint.Lib

variable {W : Angle} {T : ℝ≥0}

/-- A solution on `[0, T]` restricts to `[0, t]`. -/
theorem diskSol_restrict {z : ℂ} {y : ℝ → ℂ} (h : DiskSol W T z y) {t : ℝ≥0} (ht : t ≤ T) :
    DiskSol W t z y := by
  have hsub : Icc (0 : ℝ) t ⊆ Icc 0 T := Icc_subset_Icc_right (by exact_mod_cast ht)
  exact ⟨h.1, h.2.1.mono_left hsub, fun u hu => (h.2.2 u (hsub hu)).mono hsub⟩

theorem diskSol_zero (W : Angle) (t : ℝ≥0) : DiskSol W t 0 (fun _ => 0) := by
  refine ⟨rfl, fun _ _ => mem_ball_self one_pos, fun u _ => ?_⟩
  simpa using hasDerivWithinAt_const u (Icc (0 : ℝ) t) (0 : ℂ)

/-- **Solutions from a nonzero point never vanish.** -/
theorem diskSol_ne_zero {z : ℂ} {y : ℝ → ℂ} (h : DiskSol W T z y) (hz : z ≠ 0) {u : ℝ}
    (hu : u ∈ Icc (0 : ℝ) T) : y u ≠ 0 := by
  intro hyu
  set t : ℝ≥0 := ⟨u, hu.1⟩
  have ht : t ≤ T := by show u ≤ T; exact hu.2
  have h1 := diskSol_restrict h ht
  have heq := diskSol_inj h1 (diskSol_zero W t) (show y t = 0 from hyu)
  have := heq ⟨le_rfl, t.coe_nonneg⟩
  rw [h.1] at this
  exact hz this

/-- **The pointwise Hadamard variation.** -/
theorem hasDerivWithinAt_log_norm_diskSol {z : ℂ} {y : ℝ → ℂ} (h : DiskSol W T z y)
    (hz : z ≠ 0) {u : ℝ} (hu : u ∈ Icc (0 : ℝ) T) :
    HasDerivWithinAt (fun t => Real.log ‖y t‖) (radQ (y u * cis (-W u.toNNReal))).re
      (Icc 0 T) u := by
  have hy0 := diskSol_ne_zero h hz hu
  set Q := radQ (y u * cis (-W u.toNNReal)) with hQ
  have hd := h.2.2 u hu
  have hn : ‖y u‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.2 hy0)
  have h2 := (hd.norm_sq.log hn).div_const 2
  have hfun : (fun t => Real.log (‖y t‖ ^ 2) / 2) = fun t => Real.log ‖y t‖ := by
    funext t; rw [Real.log_pow]; push_cast; ring
  rw [hfun] at h2
  refine h2.congr_deriv ?_
  rw [Complex.inner]
  have hc : (y u * Q * conj (y u)).re = ‖y u‖ ^ 2 * Q.re := by
    rw [mul_comm (y u) Q, mul_assoc, Complex.mul_conj, Complex.normSq_eq_norm_sq,
      Complex.re_mul_ofReal]
    ring
  rw [hc]
  field_simp

/-- **`radialMap` is the solution at every earlier time.** -/
theorem radialMap_eq_of_le {z : ℂ} {y : ℝ → ℂ} (h : DiskSol W T z y) {t : ℝ≥0} (ht : t ≤ T) :
    radialMap W t z = y t :=
  radialMap_eq (diskSol_restrict h ht)

/-- The Hadamard variation of `log |g_t(z)/z|` along the flow. -/
theorem hasDerivWithinAt_log_norm_radialMap {z : ℂ} {y : ℝ → ℂ} (h : DiskSol W T z y)
    (hz : z ≠ 0) {u : ℝ} (hu : u ∈ Icc (0 : ℝ) T) :
    HasDerivWithinAt (fun t : ℝ => Real.log ‖radialMap W t.toNNReal z / z‖)
      (radQ (y u * cis (-W u.toNNReal))).re (Icc 0 T) u := by
  have hlog := (hasDerivWithinAt_log_norm_diskSol h hz hu).sub_const (Real.log ‖z‖)
  refine hlog.congr (fun t ht => ?_) ?_
  · have ht' : t.toNNReal ≤ T := by
      rw [Real.toNNReal_le_iff_le_coe]; exact ht.2
    rw [radialMap_eq_of_le h ht', Real.coe_toNNReal _ ht.1, norm_div,
      Real.log_div (norm_ne_zero_iff.2 (diskSol_ne_zero h hz ht)) (norm_ne_zero_iff.2 hz)]
  · have hu' : u.toNNReal ≤ T := by
      rw [Real.toNNReal_le_iff_le_coe]; exact hu.2
    rw [radialMap_eq_of_le h hu', Real.coe_toNNReal _ hu.1, norm_div,
      Real.log_div (norm_ne_zero_iff.2 (diskSol_ne_zero h hz hu)) (norm_ne_zero_iff.2 hz)]

end IGBlueprint.Lib.N21_3
