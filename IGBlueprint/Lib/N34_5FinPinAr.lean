import IGBlueprint.Lib.N34_5FinPinMb

/-!
# Node 34.5, step `PinStep`: the transition map on an arc of the circle

Near a point `cis t` of the circle off the driving point the transition map is the shift of the angle by a continuous strictly
increasing function close to the identity.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric
open scoped NNReal Real

namespace IGBlueprint.Lib.N34_5Fin.Pin

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N25_1Fin (norm_cis cis_add cis_neg cis_zero norm_cis_sub_le)

variable {t a w₀ : ℝ} {g : ℂ → ℂ}

theorem cis_cont : Continuous cis := by unfold cis; fun_prop

/-- Points of the ray to `cis t` are far from `cis a` if the angle is at least a right one. -/
theorem far {r : ℝ} (hr : 0 ≤ r) (h : Real.cos (t - a) ≤ 0) : 1 ≤ ‖(r : ℂ) * cis t - cis a‖ := by
  have h1 : (r : ℂ) * cis t - cis a = cis a * (r * cis (t - a) - 1) := by
    rw [sub_eq_add_neg t a, cis_add, cis_neg]
    have : cis a ≠ 0 := Complex.exp_ne_zero _
    field_simp
  rw [h1, norm_mul, norm_cis, one_mul]
  have h2 := Complex.abs_re_le_norm ((r : ℂ) * cis (t - a) - 1)
  have h3 : ((r : ℂ) * cis (t - a) - 1).re = r * Real.cos (t - a) - 1 := by
    rw [Complex.sub_re, Complex.re_ofReal_mul, N27_3Fin.cis_re, Complex.one_re]
  rw [h3] at h2
  have h4 : r * Real.cos (t - a) ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hr h
  rw [abs_of_nonpos (by linarith)] at h2
  linarith

theorem cis_sub_cis (a b : ℝ) : cis b - cis a = (2 * Real.sin ((b - a) / 2) : ℝ) * (Complex.I * cis ((a + b) / 2)) := by
  have h1 : cis b = cis ((a + b) / 2) * cis ((b - a) / 2) := by rw [← cis_add]; congr 1; ring
  have h2 : cis a = cis ((a + b) / 2) * cis (-((b - a) / 2)) := by rw [← cis_add]; congr 1; ring
  conv_lhs => rw [h1, h2]
  rw [cis_eq ((b - a) / 2), cis_eq (-((b - a) / 2)), Real.cos_neg, Real.sin_neg]
  push_cast; ring

/-- The argument of a unit number close to one. -/
theorem abs_arg_le {z : ℂ} (hz : ‖z‖ = 1) {η : ℝ} (h : ‖z - 1‖ ≤ η) : |z.arg| ≤ 2 * η := by
  have h1 : z = cis z.arg := by
    have := Complex.norm_mul_exp_arg_mul_I z
    rw [hz, Complex.ofReal_one, one_mul] at this
    exact this.symm
  have h2 : ‖z - 1‖ = 2 * Real.sin (|z.arg| / 2) := by
    conv_lhs => rw [h1, ← cis_zero, cis_sub_cis]
    rw [norm_mul, norm_mul, Complex.norm_I, norm_cis, one_mul, mul_one, Complex.norm_real, Real.norm_eq_abs, sub_zero, abs_mul,
      abs_two, Real.abs_sin_eq_sin_abs_of_abs_le_pi (by
        rw [abs_div, abs_two]; have := Complex.abs_arg_le_pi z; linarith [Real.pi_pos]), abs_div, abs_two]
  have h3 := Real.mul_le_sin (x := |z.arg| / 2) (by positivity) (by have := Complex.abs_arg_le_pi z; linarith)
  have h4 : |z.arg| ≤ π / 2 * ‖z - 1‖ := by
    rw [h2]
    have h5 := mul_le_mul_of_nonneg_left h3 Real.pi_pos.le
    have h6 : π * (2 / π * (|z.arg| / 2)) = |z.arg| := by field_simp
    rw [h6] at h5; linarith
  have h5 : π / 2 * ‖z - 1‖ ≤ 2 * ‖z - 1‖ := mul_le_mul_of_nonneg_right (by linarith [Real.pi_le_four]) (norm_nonneg _)
  linarith

/-- The angle of the image of `cis s`. -/
def ang (g : ℂ → ℂ) (s : ℝ) : ℝ := s + (g (cis s) * cis (-s)).arg

theorem near_cont {c : ℂ} {ε η : ℝ} (hg : Near g c ε η) : ContinuousOn g {z | ‖z‖ ≤ 1 ∧ ε < ‖z - c‖} := by
  have h1 : LipschitzOnWith (1 + η).toNNReal g {z | ‖z‖ ≤ 1 ∧ ε < ‖z - c‖} := by
    refine LipschitzOnWith.of_dist_le_mul fun z hz z' hz' => ?_
    rw [dist_eq_norm, dist_eq_norm]
    have h2 := hg.lip z z' hz.1 hz'.1 hz.2 hz'.2
    have h3 : ‖g z - g z'‖ ≤ ‖(g z - g z') - (z - z')‖ + ‖z - z'‖ := by simpa using norm_add_le ((g z - g z') - (z - z')) (z - z')
    refine le_trans ?_ (mul_le_mul_of_nonneg_right (Real.le_coe_toNNReal (1 + η)) (norm_nonneg _))
    linarith
  exact h1.continuousOn

section Arc

variable (hg : Near g (cis w₀) (1/4) (1/100)) (ht : Real.cos (t - w₀) ≤ 0)
include hg ht

omit hg in
theorem arc_far {s : ℝ} (hs : |s - t| ≤ 1/10) : 1/4 < ‖cis s - cis w₀‖ := by
  have h1 := far zero_le_one ht
  rw [Complex.ofReal_one, one_mul] at h1
  have h2 := norm_cis_sub_le s t
  have h3 := norm_sub_le_norm_sub_add_norm_sub (cis t) (cis s) (cis w₀)
  rw [norm_sub_rev (cis t) (cis s)] at h3
  linarith

theorem ang_near {s : ℝ} (hs : |s - t| ≤ 1/10) : |ang g s - s| ≤ 1/50 := by
  unfold ang
  rw [add_sub_cancel_left]
  have h1 := hg.close (cis s) (norm_cis s).le (arc_far ht hs)
  have h2 := hg.circ (cis s) (norm_cis s) (arc_far ht hs)
  refine (abs_arg_le (η := 1/100) (by rw [norm_mul, h2, norm_cis, one_mul]) ?_).trans (by norm_num)
  have h3 : g (cis s) * cis (-s) - 1 = (g (cis s) - cis s) * cis (-s) := by
    have : cis s * cis (-s) = 1 := by rw [← cis_add, add_neg_cancel, cis_zero]
    linear_combination this
  rw [h3, norm_mul, norm_cis, mul_one]; exact h1

theorem ang_cis {s : ℝ} (hs : |s - t| ≤ 1/10) : cis (ang g s) = g (cis s) := by
  have h2 := hg.circ (cis s) (norm_cis s) (arc_far ht hs)
  have h1 := Complex.norm_mul_exp_arg_mul_I (g (cis s) * cis (-s))
  rw [norm_mul, h2, norm_cis, one_mul, Complex.ofReal_one, one_mul] at h1
  unfold ang
  rw [cis_add]
  change cis (g (cis s) * cis (-s)).arg = _ at h1
  rw [h1, mul_left_comm, ← cis_add, add_neg_cancel, cis_zero, mul_one]

theorem ang_cont : ContinuousOn (ang g) (Icc (t - 1/10) (t + 1/10)) := by
  have hm : ∀ s ∈ Icc (t - 1/10) (t + 1/10), |s - t| ≤ 1/10 := fun s hs => abs_le.2 ⟨by linarith [hs.1], by linarith [hs.2]⟩
  unfold ang
  refine continuousOn_id.add fun s hs => ?_
  have h1 : ContinuousWithinAt (fun s => g (cis s) * cis (-s)) (Icc (t - 1/10) (t + 1/10)) s :=
    (((near_cont hg).comp cis_cont.continuousOn fun s hs => ⟨(norm_cis s).le, arc_far ht (hm s hs)⟩).mul
      (cis_cont.comp continuous_neg).continuousOn) s hs
  refine ContinuousAt.comp_continuousWithinAt (Complex.continuousAt_arg ?_) h1
  left
  have h2 := hg.close (cis s) (norm_cis s).le (arc_far ht (hm s hs))
  have h3 : g (cis s) * cis (-s) - 1 = (g (cis s) - cis s) * cis (-s) := by
    have : cis s * cis (-s) = 1 := by rw [← cis_add, add_neg_cancel, cis_zero]
    linear_combination this
  have h4 := (Complex.abs_re_le_norm (g (cis s) * cis (-s) - 1)).trans_eq (by rw [h3, norm_mul, norm_cis, mul_one])
  rw [Complex.sub_re, Complex.one_re] at h4
  linarith [(abs_le.1 (h4.trans h2)).1]

theorem ang_mono : StrictMonoOn (ang g) (Icc (t - 1/10) (t + 1/10)) := by
  have hm : ∀ s ∈ Icc (t - 1/10) (t + 1/10), |s - t| ≤ 1/10 := fun s hs => abs_le.2 ⟨by linarith [hs.1], by linarith [hs.2]⟩
  intro s hs s' hs' hlt
  have n1 := abs_le.1 (ang_near hg ht (hm s hs))
  have n2 := abs_le.1 (ang_near hg ht (hm s' hs'))
  have h1 := hg.lip (cis s') (cis s) (norm_cis _).le (norm_cis _).le (arc_far ht (hm s' hs')) (arc_far ht (hm s hs))
  rw [← ang_cis hg ht (hm s hs), ← ang_cis hg ht (hm s' hs'), cis_sub_cis s s', cis_sub_cis (ang g s) (ang g s')] at h1
  set h := ang g s' - ang g s with hh
  have hS : 0 < Real.sin ((s' - s) / 2) := Real.sin_pos_of_pos_of_lt_pi (by linarith)
    (by linarith [hs.1, hs'.2, Real.pi_gt_three])
  set m := (s + s') / 2
  set m' := (ang g s + ang g s') / 2
  have h2 : ((2 * Real.sin (h / 2) : ℝ) : ℂ) * (Complex.I * cis m') - (2 * Real.sin ((s' - s) / 2) : ℝ) * (Complex.I * cis m) =
      Complex.I * cis m' * (((2 * Real.sin (h / 2) : ℝ) : ℂ) - (2 * Real.sin ((s' - s) / 2) : ℝ) * cis (m - m')) := by
    have : cis m = cis m' * cis (m - m') := by rw [← cis_add]; congr 1; ring
    rw [this]; ring
  rw [h2, norm_mul, norm_mul, norm_mul, norm_mul, Complex.norm_I, norm_cis, norm_cis, one_mul, one_mul, mul_one,
    Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by linarith)] at h1
  have h3 := (Complex.abs_re_le_norm _).trans h1
  have h4 : ((((2 * Real.sin (h / 2) : ℝ) : ℂ) - (2 * Real.sin ((s' - s) / 2) : ℝ) * cis (m - m'))).re =
      2 * Real.sin (h / 2) - 2 * Real.sin ((s' - s) / 2) * Real.cos (m - m') := by
    rw [Complex.sub_re, Complex.re_ofReal_mul, Complex.ofReal_re, N27_3Fin.cis_re]
  rw [h4] at h3
  have h5 : 1/2 ≤ Real.cos (m - m') := by
    have := Real.one_sub_sq_div_two_le_cos (x := m - m')
    have h6 : |m - m'| ≤ 1/50 := abs_le.2 ⟨by simp only [m, m']; linarith, by simp only [m, m']; linarith⟩
    nlinarith [abs_le.1 h6]
  have h6 : 0 < Real.sin (h / 2) := by nlinarith [(abs_le.1 h3).1, mul_le_mul_of_nonneg_left h5 hS.le]
  by_contra hcon
  have h7 : h ≤ 0 := by rw [hh]; linarith [not_lt.1 hcon]
  have h8 : Real.sin (h / 2) ≤ 0 := Real.sin_nonpos_of_nonpos_of_neg_pi_le (by linarith) (by
    linarith [hs.1, hs'.2, Real.pi_gt_three, n1.1, n1.2, n2.1, n2.2])
  linarith

end Arc

end IGBlueprint.Lib.N34_5Fin.Pin
