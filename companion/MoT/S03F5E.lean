import MoT.S06O2B
import MoT.S03F5B

/-!
# 3.F5, part E: the paths are read from the field

The tests `Anc6.modeTest n l ψ` with `ψ` supported in `x > 0` pick out the `n`-th coefficient as `l → ∞`. The
integrals `∫ χ_l(y) cos (m y) cos (n y) dy` are `O(1/m)`, uniformly in `l`; this is why `TameH` suffices.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped NNReal ENNReal Real Classical ContDiff

namespace MoT.S03F5
open Anc6 S03F3 S03F1

/-! ## The cutoff -/

theorem vCut_eq (l : ℕ) : vCut l = S06O2.chi l := rfl

theorem vCut_smooth (l : ℕ) : ContDiff ℝ ∞ (vCut l) := S06O2.chi_smooth l

theorem vCut_out (l : ℕ) {y : ℝ} (hy : y ∉ Ioo 0 π) : vCut l y = 0 := by
  refine S06O2.chi_edge l ?_
  have hp : (0 : ℝ) < (1 / 2) ^ (l + 1) := by positivity
  by_cases h : 0 < y
  · right
    have : π ≤ y := by by_contra h'; exact hy ⟨h, not_le.1 h'⟩
    linarith
  · left; linarith [not_lt.1 h]

theorem vCut_abs (l : ℕ) (y : ℝ) : |vCut l y| ≤ 1 := by
  rw [vCut_eq, abs_of_nonneg (S06O2.chi_nonneg l y)]; exact S06O2.chi_le_one l y

theorem abs3 (l : ℕ) (y p q : ℝ) : |vCut l y * (Real.cos p * Real.cos q)| ≤ 1 := by
  rw [abs_mul, abs_mul]
  have h1 := mul_le_mul (Real.abs_cos_le_one p) (Real.abs_cos_le_one q) (abs_nonneg _) zero_le_one
  have h2 := mul_le_mul (vCut_abs l y) h1 (by positivity) zero_le_one
  linarith

theorem vCut_lim {y : ℝ} (hy : y ∈ Ioo 0 π) : Tendsto (fun l => vCut l y) atTop (𝓝 1) := by
  have h0 : Tendsto (fun l : ℕ => ((1 : ℝ) / 2) ^ l) atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [h0.eventually (gt_mem_nhds hy.1), h0.eventually (gt_mem_nhds (sub_pos.2 hy.2))] with l h1 h2
  exact (S06O2.chi_one l h1.le (by linarith)).symm

/-- The total variation of the cutoff is at most two. -/
theorem vCut_var (l : ℕ) : ∫ y in (0 : ℝ)..π, |deriv (vCut l) y| ≤ 2 := by
  have hp := Real.pi_pos
  set c : ℝ := 2 ^ (l + 1) with hc
  have hc0 : 0 < c := by positivity
  let s1 : ℝ → ℝ := fun y => Real.smoothTransition (c * y - 1)
  let s2 : ℝ → ℝ := fun y => Real.smoothTransition (c * (π - y) - 1)
  have hst : ContDiff ℝ 1 Real.smoothTransition := Real.smoothTransition.contDiff (n := 1)
  have c1 : ContDiff ℝ 1 s1 := hst.comp ((contDiff_const.mul contDiff_id).sub contDiff_const)
  have c2 : ContDiff ℝ 1 s2 :=
    hst.comp ((contDiff_const.mul (contDiff_const.sub contDiff_id)).sub contDiff_const)
  have d1 : ∀ y, HasDerivAt s1 (deriv s1 y) y := fun y => (c1.differentiable (by simp) y).hasDerivAt
  have d2 : ∀ y, HasDerivAt s2 (deriv s2 y) y := fun y => (c2.differentiable (by simp) y).hasDerivAt
  have k1 : Continuous (deriv s1) := c1.continuous_deriv le_rfl
  have k2 : Continuous (deriv s2) := c2.continuous_deriv le_rfl
  have m1 : ∀ y, 0 ≤ deriv s1 y := fun y => by
    have : Monotone s1 := fun a b h => Real.smoothTransition.monotone (by
      have := mul_le_mul_of_nonneg_left h hc0.le; linarith)
    exact this.deriv_nonneg
  have m2 : ∀ y, deriv s2 y ≤ 0 := fun y => by
    have : Monotone fun y => -s2 y := fun a b h => neg_le_neg (Real.smoothTransition.monotone (by
      have := mul_le_mul_of_nonneg_left h hc0.le; linarith))
    have := this.deriv_nonneg (x := y)
    rw [(d2 y).fun_neg.deriv] at this
    linarith
  have e : ∀ y, |deriv (vCut l) y| ≤ deriv s1 y - deriv s2 y := fun y => by
    have : deriv (vCut l) y = deriv s1 y * s2 y + s1 y * deriv s2 y := ((d1 y).mul (d2 y)).deriv
    rw [this]
    have a1 := Real.smoothTransition.nonneg (c * y - 1)
    have a2 := Real.smoothTransition.le_one (c * y - 1)
    have b1 := Real.smoothTransition.nonneg (c * (π - y) - 1)
    have b2 := Real.smoothTransition.le_one (c * (π - y) - 1)
    have u1 : deriv s1 y * s2 y ≤ deriv s1 y := mul_le_of_le_one_right (m1 y) b2
    have u2 : 0 ≤ deriv s1 y * s2 y := mul_nonneg (m1 y) b1
    have u3 : deriv s2 y ≤ s1 y * deriv s2 y := by
      have := mul_le_mul_of_nonpos_right a2 (m2 y); rwa [one_mul] at this
    have u4 : s1 y * deriv s2 y ≤ 0 := mul_nonpos_of_nonneg_of_nonpos a1 (m2 y)
    rw [abs_le]; constructor <;> linarith [m1 y, m2 y]
  have hv : Continuous (deriv (vCut l)) := (vCut_smooth l).continuous_deriv (by simp)
  refine (intervalIntegral.integral_mono_on hp.le (hv.abs.intervalIntegrable _ _)
    ((k1.sub k2).intervalIntegrable _ _) fun y _ => e y).trans ?_
  have es : ∫ y in (0 : ℝ)..π, (deriv s1 - deriv s2) y =
      (∫ y in (0 : ℝ)..π, deriv s1 y) - ∫ y in (0 : ℝ)..π, deriv s2 y :=
    intervalIntegral.integral_sub (k1.intervalIntegrable _ _) (k2.intervalIntegrable _ _)
  rw [es, intervalIntegral.integral_eq_sub_of_hasDerivAt (fun y _ => d1 y) (k1.intervalIntegrable _ _),
    intervalIntegral.integral_eq_sub_of_hasDerivAt (fun y _ => d2 y) (k2.intervalIntegrable _ _)]
  have a1 : s1 π ≤ 1 := Real.smoothTransition.le_one _
  have a2 : 0 ≤ s1 0 := Real.smoothTransition.nonneg _
  have b1 : s2 0 ≤ 1 := Real.smoothTransition.le_one _
  have b2 : 0 ≤ s2 π := Real.smoothTransition.nonneg _
  linarith

/-- An oscillating integral against the cutoff. -/
theorem vCut_osc (l : ℕ) {j : ℝ} (hj : 0 < j) : |∫ y in (0 : ℝ)..π, vCut l y * Real.cos (j * y)| ≤ 2 / j := by
  have hp := Real.pi_pos
  have hv : Continuous (deriv (vCut l)) := (vCut_smooth l).continuous_deriv (by simp)
  have h1 := intervalIntegral.integral_mul_deriv_eq_deriv_mul (a := 0) (b := π) (u := vCut l) (u' := deriv (vCut l))
    (v := fun y => Real.sin (j * y) / j) (v' := fun y => Real.cos (j * y))
    (fun y _ => ((vCut_smooth l).differentiable (by simp) y).hasDerivAt)
    (fun y _ => by
      have hl : HasDerivAt (fun y : ℝ => j * y) j y := by simpa using (hasDerivAt_id y).const_mul j
      exact (hl.sin.div_const j).congr_deriv (by field_simp))
    (hv.intervalIntegrable _ _) ((by fun_prop : Continuous fun y : ℝ => Real.cos (j * y)).intervalIntegrable _ _)
  rw [h1, vCut_out l (y := π) (by simp), vCut_out l (y := 0) (by simp), zero_mul, zero_mul, sub_zero, zero_sub, abs_neg]
  refine (intervalIntegral.abs_integral_le_integral_abs hp.le).trans ?_
  have hc : Continuous fun y : ℝ => Real.sin (j * y) / j := by fun_prop
  refine (intervalIntegral.integral_mono_on (g := fun y => |deriv (vCut l) y| * (1 / j)) hp.le
    ((hv.mul hc).abs.intervalIntegrable _ _) ((hv.abs.mul continuous_const).intervalIntegrable _ _)
    fun y _ => ?_).trans ?_
  · show |deriv (vCut l) y * (Real.sin (j * y) / j)| ≤ _
    rw [abs_mul, abs_div, abs_of_pos hj]
    gcongr; exact Real.abs_sin_le_one _
  · rw [intervalIntegral.integral_mul_const, div_eq_mul_one_div (2 : ℝ)]
    exact mul_le_mul_of_nonneg_right (vCut_var l) (by positivity)

/-! ## The coefficients of products of cosines -/

/-- `∫ χ_l(y) cos (m y) cos (n y) dy`. -/
def J (l m n : ℕ) : ℝ := ∫ y in (0 : ℝ)..π, vCut l y * (Real.cos (m * y) * Real.cos (n * y))

theorem J_line (l m n : ℕ) : ∫ y : ℝ, vCut l y * (Real.cos (m * y) * Real.cos (n * y)) = J l m n := by
  unfold J
  rw [intervalIntegral.integral_of_le Real.pi_pos.le, integral_Ioc_eq_integral_Ioo]
  refine (setIntegral_eq_integral_of_forall_compl_eq_zero fun y hy => ?_).symm
  rw [vCut_out l hy, zero_mul]

theorem J_le (l m n : ℕ) : |J l (m + 1) n| ≤ 4 * ((n : ℝ) + 1) / ((m : ℝ) + 1) := by
  have hp := Real.pi_pos
  have hm : (0 : ℝ) < (m : ℝ) + 1 := by positivity
  have hv : Continuous (vCut l) := (vCut_smooth l).continuous
  by_cases h : n ≤ m
  · have h' : (n : ℝ) ≤ m := by exact_mod_cast h
    have j1 : (0 : ℝ) < (m : ℝ) + 1 - n := by linarith
    have j2 : (0 : ℝ) < (m : ℝ) + 1 + n := by positivity
    have e : J l (m + 1) n = 1 / 2 * ((∫ y in (0 : ℝ)..π, vCut l y * Real.cos (((m : ℝ) + 1 - n) * y)) +
        ∫ y in (0 : ℝ)..π, vCut l y * Real.cos (((m : ℝ) + 1 + n) * y)) := by
      unfold J
      have i : ∀ c : ℝ, IntervalIntegrable (fun y => vCut l y * Real.cos (c * y)) volume 0 π := fun c =>
        (hv.mul (by fun_prop : Continuous fun y : ℝ => Real.cos (c * y))).intervalIntegrable _ _
      rw [← intervalIntegral.integral_add (i _) (i _), ← intervalIntegral.integral_const_mul]
      refine intervalIntegral.integral_congr fun y _ => ?_
      have := Real.two_mul_cos_mul_cos (((m : ℝ) + 1) * y) (n * y)
      rw [show ((m : ℝ) + 1 - n) * y = ((m : ℝ) + 1) * y - n * y by ring,
        show ((m : ℝ) + 1 + n) * y = ((m : ℝ) + 1) * y + n * y by ring]
      push_cast
      linear_combination (vCut l y / 2) * this
    have a1 := vCut_osc l j1
    have a2 := (vCut_osc l j2).trans (div_le_div_of_nonneg_left zero_le_two j1
      (by linarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)] : (m : ℝ) + 1 - n ≤ (m : ℝ) + 1 + n))
    have a3 : |J l (m + 1) n| ≤ 2 / ((m : ℝ) + 1 - n) := by
      rw [e, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
      linarith [abs_add_le (∫ y in (0 : ℝ)..π, vCut l y * Real.cos (((m : ℝ) + 1 - n) * y))
        (∫ y in (0 : ℝ)..π, vCut l y * Real.cos (((m : ℝ) + 1 + n) * y))]
    refine a3.trans ((div_le_div_iff₀ j1 hm).2 ?_)
    have n0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
    nlinarith [mul_nonneg n0 (by linarith : (0 : ℝ) ≤ (m : ℝ) - n)]
  · have h' : (m : ℝ) + 1 ≤ n := by exact_mod_cast not_le.1 h
    have a1 : |J l (m + 1) n| ≤ 4 := by
      unfold J
      have := intervalIntegral.norm_integral_le_of_norm_le_const (a := 0) (b := π) (C := 1)
        (f := fun y => vCut l y * (Real.cos ((m + 1 : ℕ) * y) * Real.cos (n * y))) fun y _ => by
          rw [Real.norm_eq_abs]; exact abs3 l y _ _
      rw [Real.norm_eq_abs, sub_zero, abs_of_pos hp, one_mul] at this
      exact this.trans Real.pi_le_four
    refine a1.trans ((le_div_iff₀ hm).2 ?_)
    linarith

theorem J_lim (m n : ℕ) : Tendsto (fun l => J l m n) atTop
    (𝓝 (if m = n then (if n = 0 then π else π / 2) else 0)) := by
  have hv : ∀ l, Continuous (vCut l) := fun l => (vCut_smooth l).continuous
  have h : Tendsto (fun l => J l m n) atTop (𝓝 (∫ y in (0 : ℝ)..π, Real.cos (m * y) * Real.cos (n * y))) := by
    unfold J
    simp only [intervalIntegral.integral_of_le Real.pi_pos.le, integral_Ioc_eq_integral_Ioo]
    refine tendsto_integral_of_dominated_convergence (fun _ => 1) (fun l => ((hv l).mul (by fun_prop)).aestronglyMeasurable)
      (integrableOn_const (by simp)) (fun l => Eventually.of_forall fun y => ?_) ?_
    · rw [Real.norm_eq_abs]; exact abs3 l y _ _
    · filter_upwards [ae_restrict_mem measurableSet_Ioo] with y hy
      simpa using (vCut_lim hy).mul_const (Real.cos (m * y) * Real.cos (n * y))
  have e : ∫ y in (0 : ℝ)..π, Real.cos (m * y) * Real.cos (n * y) =
      if m = n then (if n = 0 then π else π / 2) else 0 := by
    have e1 : (fun y : ℝ => Real.cos (m * y) * Real.cos (n * y)) =
        fun y => (1 / 2 : ℝ) * (Real.cos (((m : ℤ) - n : ℤ) * y) + Real.cos (((m : ℤ) + n : ℤ) * y)) := by
      funext y
      have := Real.two_mul_cos_mul_cos (m * y) (n * y)
      push_cast
      rw [sub_mul, add_mul]; linarith
    rw [e1, int_ccc _ _ _ _ (by fun_prop) (by fun_prop)]
    by_cases hmn : m = n
    · subst hmn
      by_cases h0 : m = 0
      · subst h0; simp; ring
      · rw [icos_int (k := (m : ℤ) + m) (by omega)]; simp [h0]; ring
    · rw [icos_int (k := (m : ℤ) - n) (by omega), icos_int (k := (m : ℤ) + n) (by omega)]; simp [hmn]
  rwa [e] at h

/-- **The abstract reading.** -/
theorem read_limit (A₀ : ℝ) {A : ℕ → ℝ} (hA : Summable fun m => |A m| / ((m : ℝ) + 1)) (n : ℕ) :
    Tendsto (fun l => (if n = 0 then 1 / π else 2 / π) * (A₀ * J l 0 n + ∑' m, A m * J l (m + 1) n)) atTop
      (𝓝 (if n = 0 then A₀ else A (n - 1))) := by
  have hp := Real.pi_pos
  have h1 : Tendsto (fun l => ∑' m, A m * J l (m + 1) n) atTop
      (𝓝 (∑' m, A m * (if m + 1 = n then (if n = 0 then π else π / 2) else 0))) := by
    refine tendsto_tsum_of_dominated_convergence (hA.mul_left (4 * ((n : ℝ) + 1)))
      (fun m => (J_lim (m + 1) n).const_mul _) (Eventually.of_forall fun l m => ?_)
    rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs]
    calc _ ≤ |A m| * (4 * ((n : ℝ) + 1) / ((m : ℝ) + 1)) := mul_le_mul_of_nonneg_left (J_le l m n) (abs_nonneg _)
      _ = _ := by ring
  have h2 := (((J_lim 0 n).const_mul A₀).add h1).const_mul (if n = 0 then 1 / π else 2 / π)
  convert h2 using 2
  rcases n with _ | n
  · simp; field_simp
  · rw [tsum_eq_single n fun m hm => by rw [ite_eq_right (by omega), mul_zero]]
    simp; field_simp

/-! ## The tests -/

/-- Horizontal tests supported in `x > 0`. -/
structure HT (ψ : ℝ → ℝ) : Prop where
  smooth : ContDiff ℝ ∞ ψ
  cpt : HasCompactSupport ψ
  supp : tsupport ψ ⊆ Ioi 0

theorem HT.off {ψ : ℝ → ℝ} (h : HT ψ) {x : ℝ} (hx : ψ x ≠ 0) : 0 < x := h.supp (subset_tsupport _ hx)

/-- A left bound of the support. -/
theorem HT.left {ψ : ℝ → ℝ} (h : HT ψ) : ∃ δ > 0, ∀ x, ψ x ≠ 0 → δ ≤ x := by
  by_cases he : (tsupport ψ).Nonempty
  · obtain ⟨x₀, hx₀, hm⟩ := h.cpt.isCompact.exists_isMinOn he continuousOn_id
    exact ⟨x₀, h.supp hx₀, fun x hx => hm (subset_tsupport _ hx)⟩
  · exact ⟨1, one_pos, fun x hx => absurd ⟨x, subset_tsupport _ hx⟩ he⟩

theorem modeTest_smooth (n l : ℕ) {ψ : ℝ → ℝ} (h : HT ψ) : ContDiff ℝ ∞ (modeTest n l ψ) := by
  unfold modeTest
  exact ((contDiff_const.mul (h.smooth.comp Complex.reCLM.contDiff)).mul
    ((vCut_smooth l).comp Complex.imCLM.contDiff)).mul
    (Real.contDiff_cos.comp (contDiff_const.mul Complex.imCLM.contDiff))

theorem modeTest_supp (n l : ℕ) {ψ : ℝ → ℝ} (h : HT ψ) : HasCompactSupport (modeTest n l ψ) ∧
    tsupport (modeTest n l ψ) ⊆ {z | z ∈ stripArea ∧ 0 < z.re} := by
  have hp : (0 : ℝ) < (1 / 2) ^ (l + 1) := by positivity
  let K : Set ℂ := tsupport ψ ×ℂ Icc ((1 / 2) ^ (l + 1)) (π - (1 / 2) ^ (l + 1))
  have hK : IsCompact K := h.cpt.isCompact.reProdIm isCompact_Icc
  have hs : Function.support (modeTest n l ψ) ⊆ K := fun z hz => by
    rw [Function.mem_support] at hz
    refine Complex.mem_reProdIm.2 ⟨subset_tsupport _ fun h0 => hz ?_, ?_⟩
    · unfold modeTest; rw [h0]; ring
    · by_contra hc
      refine hz ?_
      have : vCut l z.im = 0 := S06O2.chi_edge l (by
        by_contra hc'
        rw [not_or, not_le, not_le] at hc'
        exact hc ⟨hc'.1.le, hc'.2.le⟩)
      unfold modeTest; rw [this]; ring
  have ht : tsupport (modeTest n l ψ) ⊆ K := closure_minimal hs hK.isClosed
  refine ⟨hK.of_isClosed_subset (isClosed_tsupport _) ht, fun z hz => ?_⟩
  obtain ⟨h1, h2⟩ := Complex.mem_reProdIm.1 (ht hz)
  exact ⟨⟨by linarith [h2.1], by linarith [h2.2]⟩, h.supp h1⟩

theorem open_right : IsOpen {z : ℂ | z ∈ stripArea ∧ 0 < z.re} :=
  ((isOpen_lt continuous_const Complex.continuous_im).inter (isOpen_lt Complex.continuous_im continuous_const)).inter
    (isOpen_lt continuous_const Complex.continuous_re)

theorem open_strip : IsOpen stripArea :=
  (isOpen_lt continuous_const Complex.continuous_im).inter (isOpen_lt Complex.continuous_im continuous_const)

theorem points_right : points rightStrip = {z | z ∈ stripArea ∧ 0 < z.re} := open_right.interior_eq
theorem points_strip : points quantumStrip = stripArea := open_strip.interior_eq

theorem right_le : rightStrip ≤ quantumStrip := by
  show points rightStrip ⊆ points quantumStrip
  rw [points_right, points_strip]; exact fun z hz => hz.1

theorem test_right (n l : ℕ) {ψ : ℝ → ℝ} (h : HT ψ) (z : ℂ) :
    asTest rightStrip (modeTest n l ψ) z = modeTest n l ψ z :=
  Lib.N4_7Inv.asTest_apply_of _ (modeTest_smooth n l h) (modeTest_supp n l h).1
    ((modeTest_supp n l h).2.trans points_right.symm.subset) z

theorem test_strip (n l : ℕ) {ψ : ℝ → ℝ} (h : HT ψ) (z : ℂ) :
    asTest quantumStrip (modeTest n l ψ) z = modeTest n l ψ z :=
  Lib.N4_7Inv.asTest_apply_of _ (modeTest_smooth n l h) (modeTest_supp n l h).1
    ((modeTest_supp n l h).2.trans fun _ hz => points_strip.symm.subset hz.1) z

/-- Fubini on `ℂ`. -/
theorem int_re_im (f g : ℝ → ℝ) : ∫ z : ℂ, f z.re * g z.im = (∫ x, f x) * ∫ y, g y := by
  rw [← Complex.volume_preserving_equiv_real_prod.symm.integral_comp
    Complex.measurableEquivRealProd.symm.measurableEmbedding fun z : ℂ => f z.re * g z.im]
  exact integral_prod_mul f g

/-- The integral of one term against the test. -/
theorem term_test (f ψ : ℝ → ℝ) (m n l : ℕ) :
    ∫ z : ℂ, f z.re * Real.cos (m * z.im) * modeTest n l ψ z =
      (if n = 0 then 1 / π else 2 / π) * ((∫ x, f x * ψ x) * J l m n) := by
  rw [← J_line, ← int_re_im, ← integral_const_mul]
  refine integral_congr_ae (Eventually.of_forall fun z => ?_)
  unfold modeTest; ring

/-- The `L¹` pairings of the paths with a horizontal test. -/
theorem sum_paths {a : ℕ → HalfPath} (h : TameH a) {ψ : ℝ → ℝ} (hψ : HT ψ) :
    Summable fun m : ℕ => |∫ x, a m x.toNNReal * ψ x| / ((m : ℝ) + 1) := by
  obtain ⟨R, hR⟩ := hψ.cpt.isCompact.isBounded.subset_closedBall 0
  obtain ⟨M, hM, hs⟩ := h R.toNNReal
  have hψi : Integrable ψ := hψ.smooth.continuous.integrable_of_hasCompactSupport hψ.cpt
  refine (hs.mul_right (∫ x, |ψ x|)).of_nonneg_of_le (fun m => by positivity) fun m => ?_
  have : |∫ x, a m x.toNNReal * ψ x| ≤ M m * ∫ x, |ψ x| := by
    rw [← integral_const_mul, ← Real.norm_eq_abs]
    refine norm_integral_le_of_norm_le (hψi.abs.const_mul _) (Eventually.of_forall fun x => ?_)
    rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs]
    by_cases hx : ψ x = 0
    · simp [hx]
    · refine mul_le_mul_of_nonneg_right (hM m _ (Real.toNNReal_le_toNNReal ?_)) (abs_nonneg _)
      have := hR (subset_tsupport _ hx)
      rw [Metric.mem_closedBall, dist_zero_right] at this
      exact (le_abs_self x).trans this
  calc _ ≤ (M m * ∫ x, |ψ x|) / ((m : ℝ) + 1) := by gcongr
    _ = _ := by ring

/-- **The paths are read from the field.** -/
theorem HalfSeries.read {b : HalfPath} {a : ℕ → HalfPath} {G : Fld rightStrip} (h : HalfSeries b a G)
    {ψ : ℝ → ℝ} (hψ : HT ψ) (n : ℕ) : Tendsto (fun l => G (asTest rightStrip (modeTest n l ψ))) atTop
      (𝓝 (if n = 0 then ∫ x, b x.toNNReal * ψ x else ∫ x, a (n - 1) x.toNNReal * ψ x)) := by
  refine (read_limit (∫ x, b x.toNNReal * ψ x) (A := fun m => ∫ x, a m x.toNNReal * ψ x)
    (sum_paths h.tame hψ) n).congr fun l => ?_
  have h1 := h.sum (asTest rightStrip (modeTest n l ψ))
  simp only [test_right n l hψ] at h1
  have h2 : ∀ m : ℕ, ∫ z : ℂ, a m z.re.toNNReal * Real.cos (((m : ℝ) + 1) * z.im) * modeTest n l ψ z =
      (if n = 0 then 1 / π else 2 / π) * ((∫ x, a m x.toNNReal * ψ x) * J l (m + 1) n) := fun m => by
    rw [← term_test (fun x => a m x.toNNReal)]; push_cast; rfl
  have h3 : ∫ z : ℂ, b z.re.toNNReal * modeTest n l ψ z =
      (if n = 0 then 1 / π else 2 / π) * ((∫ x, b x.toNNReal * ψ x) * J l 0 n) := by
    rw [← term_test (fun x => b x.toNNReal)]; simp
  simp only [h2, h3] at h1
  have h4 := h1.tsum_eq
  rw [tsum_mul_left] at h4
  rw [mul_add, h4]; ring

/-- Continuous functions on `x ≥ 0` with the same pairings are equal. -/
theorem eq_of_pairings {f g : ℝ → ℝ} (hf : Continuous f) (hg : Continuous g)
    (h : ∀ ψ : ℝ → ℝ, HT ψ → ∫ x, f x * ψ x = ∫ x, g x * ψ x) {x : ℝ} (hx : 0 ≤ x) : f x = g x := by
  have hae : ∀ᵐ x, x ∈ Ioi (0 : ℝ) → f x - g x = 0 := by
    refine isOpen_Ioi.ae_eq_zero_of_integral_contDiff_smul_eq_zero
      ((hf.sub hg).locallyIntegrable.locallyIntegrableOn _) fun ψ h1 h2 h3 => ?_
    have hi : ∀ F : ℝ → ℝ, Continuous F → Integrable fun x => F x * ψ x := fun F hF =>
      (hF.mul h1.continuous).integrable_of_hasCompactSupport h2.mul_left
    have := h ψ ⟨h1, h2, h3⟩
    rw [← sub_eq_zero, ← integral_sub (hi f hf) (hi g hg)] at this
    rw [← this]
    exact integral_congr_ae (Eventually.of_forall fun x => by simp only [smul_eq_mul]; ring)
  have h0 : EqOn f g (Ioi 0) := by
    refine Measure.eqOn_open_of_ae_eq (μ := (volume : Measure ℝ)) ?_ isOpen_Ioi hf.continuousOn hg.continuousOn
    refine (ae_restrict_iff' measurableSet_Ioi).2 ?_
    filter_upwards [hae] with x hx' hx0 using sub_eq_zero.1 (hx' hx0)
  have h1 := h0.closure hf hg
  rw [closure_Ioi] at h1
  exact h1 hx

theorem HalfSeries.uniq {b b' : HalfPath} {a a' : ℕ → HalfPath} {G : Fld rightStrip}
    (h : HalfSeries b a G) (h' : HalfSeries b' a' G) : b = b' ∧ a = a' := by
  refine ⟨ContinuousMap.ext fun t => ?_, funext fun n => ContinuousMap.ext fun t => ?_⟩
  · have := eq_of_pairings (lift b).continuous (lift b').continuous (fun ψ hψ => by
      have h1 := tendsto_nhds_unique (h.read hψ 0) (h'.read hψ 0)
      simp only [ite_true] at h1
      exact h1) t.2
    simpa [lift_apply] using this
  · have := eq_of_pairings (lift (a n)).continuous (lift (a' n)).continuous (fun ψ hψ => by
      have h1 := tendsto_nhds_unique (h.read hψ (n + 1)) (h'.read hψ (n + 1))
      simp only [Nat.succ_ne_zero, ite_false, Nat.add_sub_cancel] at h1
      exact h1) t.2
    simpa [lift_apply] using this

end MoT.S03F5
