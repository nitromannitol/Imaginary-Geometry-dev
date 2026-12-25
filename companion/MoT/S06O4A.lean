import MoT.S06O4Def
import MoT.S03F5E
import MoT.S06O2E

/-!
# 6.O4, part A: an even harmonic function of `e^{-z}` is determined by its values on the cut
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped NNReal ENNReal Real Classical

namespace MoT.S06O4

open S06O2 (pt2 dep wave)

/-! ## The swept density -/

/-- A left bound of the support of a test on `x > 0`. -/
theorem test_left (φ : Test Anc6.rightStrip) : ∃ a : ℝ, 0 < a ∧ ∀ z, φ z ≠ 0 → a ≤ z.re := by
  by_cases he : (tsupport (φ : ℂ → ℝ)).Nonempty
  · obtain ⟨z₀, hz₀, hm⟩ := φ.hasCompactSupport.isCompact.exists_isMinOn he Complex.continuous_re.continuousOn
    have h : z₀ ∈ points Anc6.rightStrip := φ.tsupport_subset hz₀
    rw [S03F5.points_right] at h
    exact ⟨z₀.re, h.2, fun z hz => hm (subset_tsupport _ hz)⟩
  · refine ⟨1, one_pos, fun z hz => ?_⟩
    exact absurd ⟨z, subset_tsupport _ hz⟩ he

theorem test_int {U : Window} (φ : Test U) : Integrable (φ : ℂ → ℝ) :=
  φ.contDiff.continuous.integrable_of_hasCompactSupport φ.hasCompactSupport

/-- The Fourier coefficient of a test on `x ≥ a` decays like `e^{-n a}`. -/
theorem cf_le {φ : Test Anc6.rightStrip} {a : ℝ} (ha : ∀ z, φ z ≠ 0 → a ≤ z.re) (n : ℕ) :
    |cf φ n| ≤ (∫ z, |φ z|) * Real.exp (-a) ^ n := by
  unfold cf
  rw [← Real.norm_eq_abs, mul_comm, ← integral_const_mul]
  refine norm_integral_le_of_norm_le ((test_int φ).abs.const_mul _) (Eventually.of_forall fun z => ?_)
  by_cases hz : φ z = 0
  · simp [hz]
  rw [norm_mul, Real.norm_eq_abs, norm_mul, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _),
    mul_comm |φ z|]
  refine mul_le_mul_of_nonneg_right ?_ (abs_nonneg _)
  refine (mul_le_of_le_one_right (Real.exp_pos _).le (Real.abs_cos_le_one _)).trans ?_
  rw [← Real.exp_nat_mul]
  exact Real.exp_le_exp.2 (by nlinarith [ha z hz, (Nat.cast_nonneg n : (0 : ℝ) ≤ n)])

theorem exp_neg_lt {a : ℝ} (ha : 0 < a) : Real.exp (-a) < 1 := by
  rw [Real.exp_lt_one_iff]; linarith

theorem summable_cf {φ : Test Anc6.rightStrip} {a : ℝ} (ha0 : 0 < a) (_ha : ∀ z, φ z ≠ 0 → a ≤ z.re) :
    Summable fun n : ℕ => (∫ z, |φ z|) * Real.exp (-a) ^ n :=
  (summable_geometric_of_lt_one (Real.exp_pos _).le (exp_neg_lt ha0)).mul_left _

theorem term_swept_le {φ : Test Anc6.rightStrip} {a : ℝ} (ha : ∀ z, φ z ≠ 0 → a ≤ z.re) (n : ℕ) (y : ℝ) :
    ‖cf φ n * wave n y‖ ≤ (∫ z, |φ z|) * Real.exp (-a) ^ n := by
  rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs]
  exact (mul_le_of_le_one_right (abs_nonneg _) (S06O2.abs_wave_le n y)).trans (cf_le ha n)

/-- The partial sums of the swept density converge uniformly. -/
theorem swept_unif (φ : Test Anc6.rightStrip) :
    TendstoUniformly (fun (N : ℕ) y => ∑ n ∈ Finset.range N, cf φ n * wave n y) (swept φ) atTop := by
  obtain ⟨a, ha0, ha⟩ := test_left φ
  exact tendstoUniformly_tsum_nat (summable_cf ha0 ha) (term_swept_le ha)

theorem swept_cont (φ : Test Anc6.rightStrip) : Continuous (swept φ) := by
  obtain ⟨a, ha0, ha⟩ := test_left φ
  exact continuous_tsum (fun n => continuous_const.mul (S06O2.wave_smooth n).continuous) (summable_cf ha0 ha)
    (term_swept_le ha)

theorem swept_bdd (φ : Test Anc6.rightStrip) : ∃ B : ℝ, 0 ≤ B ∧ (∀ y, |swept φ y| ≤ B) ∧
    ∀ (N : ℕ) y, |∑ n ∈ Finset.range N, cf φ n * wave n y| ≤ B := by
  obtain ⟨a, ha0, ha⟩ := test_left φ
  have hs := summable_cf ha0 ha
  have h0 : ∀ n : ℕ, 0 ≤ (∫ z, |φ z|) * Real.exp (-a) ^ n := fun n => by positivity
  refine ⟨∑' n : ℕ, (∫ z, |φ z|) * Real.exp (-a) ^ n, tsum_nonneg h0, fun y => ?_, fun N y => ?_⟩
  · exact tsum_of_norm_bounded hs.hasSum fun n => term_swept_le ha n y
  · exact ((norm_sum_le _ _).trans (Finset.sum_le_sum fun n _ => term_swept_le ha n y)).trans
      (hs.sum_le_tsum _ fun n _ => h0 n)

/-! ## The series of an even harmonic function -/

theorem exp_mem {z : ℂ} (hz : 0 < z.re) : Complex.exp (-z) ∈ Metric.ball (0 : ℂ) 1 := by
  rw [mem_ball_zero_iff, Complex.norm_exp, Complex.neg_re, Real.exp_lt_one_iff]; linarith

theorem term_re (α : ℂ) (n : ℕ) (z : ℂ) : (α * Complex.exp (-z) ^ n).re =
    Real.exp (-(n * z.re)) * (α.re * Real.cos (n * z.im) + α.im * Real.sin (n * z.im)) := by
  rw [← Complex.exp_nat_mul, Complex.mul_re, Complex.exp_re, Complex.exp_im]
  have h1 : ((n : ℂ) * -z).re = -(n * z.re) := by simp
  have h2 : ((n : ℂ) * -z).im = -(n * z.im) := by simp
  rw [h1, h2, Real.cos_neg, Real.sin_neg]; ring

theorem even_series {g : ℂ → ℝ} (hg : InnerProductSpace.HarmonicOnNhd g (Metric.ball 0 1))
    (he : ∀ ζ ∈ Metric.ball (0 : ℂ) 1, g (star ζ) = g ζ) :
    ∃ A : ℕ → ℝ, (∀ r : ℝ, 0 ≤ r → r < 1 → Summable fun n => |A n| * r ^ n) ∧
      ∀ z : ℂ, 0 < z.re →
        HasSum (fun n : ℕ => A n * (Real.exp (-(n * z.re)) * Real.cos (n * z.im))) (g (Complex.exp (-z))) := by
  obtain ⟨G, hG, hGg⟩ := hg.exists_analyticOnNhd_ball_re_eq
  set α : ℕ → ℂ := fun n => (n.factorial : ℂ)⁻¹ * iteratedDeriv n G 0 with hα
  have hs : ∀ ζ ∈ Metric.ball (0 : ℂ) 1, HasSum (fun n : ℕ => α n * ζ ^ n) (G ζ) := fun ζ hζ => by
    have := Complex.hasSum_taylorSeries_on_ball hG.differentiableOn hζ
    refine this.congr_fun fun n => ?_
    simp only [hα, smul_eq_mul, sub_zero]; ring
  refine ⟨fun n => (α n).re, fun r h0 h1 => ?_, fun z hz => ?_⟩
  · have h2 := (hs (r : ℂ) (by rw [mem_ball_zero_iff, Complex.norm_real, Real.norm_of_nonneg h0]; exact h1)).summable.norm
    refine h2.of_nonneg_of_le (fun n => by positivity) fun n => ?_
    rw [norm_mul, norm_pow, Complex.norm_real, Real.norm_of_nonneg h0]
    exact mul_le_mul_of_nonneg_right (Complex.abs_re_le_norm _) (by positivity)
  · have h1 := exp_mem hz
    have hz' : 0 < (star z).re := by simpa using hz
    have h2 : star (Complex.exp (-z)) = Complex.exp (-star z) := S03F5.star_exp z
    have h3 := Complex.hasSum_re (hs _ h1)
    have h4 := Complex.hasSum_re (hs _ (exp_mem hz'))
    have e3 : (G (Complex.exp (-z))).re = g (Complex.exp (-z)) := hGg h1
    have e4 : (G (Complex.exp (-star z))).re = g (Complex.exp (-z)) := by
      rw [← he _ h1, h2]; exact hGg (exp_mem hz')
    rw [e3] at h3
    rw [e4] at h4
    have h5 := (h3.add h4).mul_left (1 / 2)
    rw [show 1 / 2 * (g (Complex.exp (-z)) + g (Complex.exp (-z))) = g (Complex.exp (-z)) by ring] at h5
    refine h5.congr_fun fun n => ?_
    rw [term_re, term_re]
    have h6 : (star z).re = z.re := by simp
    have h7 : (star z).im = -z.im := by simp
    rw [h6, h7, mul_neg, Real.cos_neg, Real.sin_neg]; ring

/-! ## The modes at the cut -/

theorem int_wave (m n : ℕ) : ∫ y in Ioo 0 π, Real.cos (m * y) * wave n y = if m = n then 1 else 0 := by
  have h1 := S03F5.J_lim m n
  have h2 : Tendsto (fun l => S03F5.J l m n) atTop (𝓝 (∫ y in Ioo 0 π, Real.cos (m * y) * Real.cos (n * y))) := by
    unfold S03F5.J
    simp only [intervalIntegral.integral_of_le Real.pi_pos.le, integral_Ioc_eq_integral_Ioo]
    refine tendsto_integral_of_dominated_convergence (fun _ => 1)
      (fun l => ((S03F5.vCut_smooth l).continuous.mul (by fun_prop)).aestronglyMeasurable)
      (integrableOn_const (by simp)) (fun l => Eventually.of_forall fun y => ?_) ?_
    · rw [Real.norm_eq_abs]; exact S03F5.abs3 l y _ _
    · filter_upwards [ae_restrict_mem measurableSet_Ioo] with y hy
      simpa using (S03F5.vCut_lim hy).mul_const (Real.cos (m * y) * Real.cos (n * y))
  have h3 := tendsto_nhds_unique h2 h1
  have hp := Real.pi_pos.ne'
  unfold wave
  simp only [mul_left_comm _ (if n = 0 then 1 / π else 2 / π)]
  rw [integral_const_mul, h3]
  by_cases h : m = n
  · by_cases h0 : n = 0
    · simp [h, h0, hp]
    · simp only [h, h0, ite_true, ite_false]; field_simp
  · simp [h]

theorem right_mem {x y : ℝ} (hx : 0 < x) (hy : y ∈ Ioo 0 π) : pt2 x y ∈ points Anc6.rightStrip := by
  rw [S03F5.points_right]; exact ⟨S06O2.pt2_strip hy, hx⟩

theorem EdgeOK.vert {u : ℂ → ℝ} (hu : EdgeOK u) {t : ℝ} (ht : 0 ≤ t) :
    ContinuousOn (fun y => u (pt2 t y)) (Ioo 0 π) :=
  hu.cont.comp (S06O2.continuous_pt2.comp (continuous_const.prodMk continuous_id)).continuousOn
    fun _ hy => ⟨S06O2.pt2_strip hy, ht⟩

/-- The coefficients of the series are the coefficients of the values on the cut. -/
theorem coef_cut {u : ℂ → ℝ} (hu : EdgeOK u) {A : ℕ → ℝ}
    (hs : ∀ r : ℝ, 0 ≤ r → r < 1 → Summable fun n => |A n| * r ^ n)
    (hA : ∀ z ∈ points Anc6.rightStrip,
      HasSum (fun n : ℕ => A n * (Real.exp (-(n * z.re)) * Real.cos (n * z.im))) (u z)) (n : ℕ) :
    A n = ∫ y in Ioo 0 π, u (pt2 0 y) * wave n y := by
  have h1 : ∀ x : ℝ, 0 < x → ∫ y in Ioo 0 π, u (pt2 x y) * wave n y = A n * Real.exp (-(n * x)) := fun x hx => by
    have hb : Summable fun m : ℕ => |A m| * Real.exp (-x) ^ m := hs _ (Real.exp_pos _).le (exp_neg_lt hx)
    have h2 := hasSum_integral_of_dominated_convergence (μ := volume.restrict (Ioo 0 π))
      (F := fun (m : ℕ) y => A m * (Real.exp (-(m * x)) * Real.cos (m * y)) * wave n y)
      (f := fun y => u (pt2 x y) * wave n y) (fun m _ => |A m| * Real.exp (-x) ^ m)
      (fun m => (Continuous.mul (by fun_prop) (S06O2.wave_smooth n).continuous).aestronglyMeasurable)
      (fun m => Eventually.of_forall fun y => by
        rw [norm_mul, norm_mul, norm_mul, Real.norm_eq_abs, Real.norm_eq_abs, Real.norm_eq_abs, Real.norm_eq_abs,
          abs_of_pos (Real.exp_pos _), ← Real.exp_nat_mul, mul_neg]
        have a1 := S06O2.abs_wave_le n y
        have a2 := Real.abs_cos_le_one (m * y)
        have a3 := abs_nonneg (A m)
        have a4 := (Real.exp_pos (-(m * x))).le
        calc |A m| * (Real.exp (-(m * x)) * |Real.cos (m * y)|) * |wave n y|
            ≤ |A m| * (Real.exp (-(m * x)) * 1) * 1 := by gcongr
          _ = _ := by ring)
      (Eventually.of_forall fun y => hb) (integrableOn_const (by simp))
      ((ae_restrict_mem measurableSet_Ioo).mono fun y hy => (hA _ (right_mem hx hy)).mul_right _)
    have h3 : ∀ m : ℕ, ∫ y in Ioo 0 π, A m * (Real.exp (-(m * x)) * Real.cos (m * y)) * wave n y =
        if m = n then A n * Real.exp (-(n * x)) else 0 := fun m => by
      have e : ∀ y, A m * (Real.exp (-(m * x)) * Real.cos (m * y)) * wave n y =
        A m * Real.exp (-(m * x)) * (Real.cos (m * y) * wave n y) := fun y => by ring
      simp only [e]
      rw [integral_const_mul, int_wave]
      by_cases h : m = n
      · simp [h]
      · simp [h]
    simp only [h3] at h2
    exact h2.unique (hasSum_ite_eq n _)
  obtain ⟨C, δ, hδ, hC⟩ := hu.bdd
  have h2 : Tendsto (fun x : ℝ => ∫ y in Ioo 0 π, u (pt2 x y) * wave n y) (𝓝[>] 0)
      (𝓝 (∫ y in Ioo 0 π, u (pt2 0 y) * wave n y)) := by
    refine tendsto_integral_filter_of_dominated_convergence (fun y => C * dep y ^ (-(1 / 4) : ℝ)) ?_ ?_
      (S06O2.int_dep.const_mul C) ?_
    · filter_upwards [self_mem_nhdsWithin] with x hx
      exact ((hu.vert (le_of_lt hx)).mul (S06O2.wave_smooth n).continuous.continuousOn).aestronglyMeasurable
        measurableSet_Ioo
    · filter_upwards [Ioc_mem_nhdsGT hδ] with x hx
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with y hy
      rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs]
      exact (mul_le_of_le_one_right (abs_nonneg _) (S06O2.abs_wave_le n y)).trans (hC x ⟨hx.1.le, hx.2⟩ y hy)
    · filter_upwards [ae_restrict_mem measurableSet_Ioo] with y hy
      refine Tendsto.mul_const _ ?_
      have h3 := hu.cont (pt2 0 y) ⟨S06O2.pt2_strip hy, le_rfl⟩
      refine h3.tendsto.comp (tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩)
      · exact ((S06O2.continuous_pt2.comp (continuous_id.prodMk continuous_const)).tendsto 0).mono_left nhdsWithin_le_nhds
      · filter_upwards [self_mem_nhdsWithin] with x hx using ⟨S06O2.pt2_strip hy, le_of_lt hx⟩
  have h3 : Tendsto (fun x : ℝ => ∫ y in Ioo 0 π, u (pt2 x y) * wave n y) (𝓝[>] 0) (𝓝 (A n)) := by
    have h4 : Tendsto (fun x : ℝ => A n * Real.exp (-(n * x))) (𝓝[>] 0) (𝓝 (A n)) := by
      have : Continuous fun x : ℝ => A n * Real.exp (-(n * x)) := by fun_prop
      simpa using (this.tendsto 0).mono_left nhdsWithin_le_nhds
    refine h4.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with x hx using (h1 x hx).symm
  exact tendsto_nhds_unique h3 h2

theorem EdgeOK.int_cut {u : ℂ → ℝ} (hu : EdgeOK u) : IntegrableOn (fun y => u (pt2 0 y)) (Ioo 0 π) := by
  obtain ⟨C, δ, hδ, hC⟩ := hu.bdd
  exact Integrable.mono' (S06O2.int_dep.const_mul C) ((hu.vert le_rfl).aestronglyMeasurable measurableSet_Ioo)
    ((ae_restrict_mem measurableSet_Ioo).mono fun y hy => hC 0 ⟨le_rfl, hδ.le⟩ y hy)

/-- **Sweeping.** An even harmonic function of `e^{-z}` is integrated against a test on `x > 0` by its values on
the cut. -/
theorem sweep {u : ℂ → ℝ} (hr : Reflects u) (hu : EdgeOK u) (φ : Test Anc6.rightStrip) :
    ∫ z, u z * φ z = ∫ y in Ioo 0 π, u (pt2 0 y) * swept φ y := by
  obtain ⟨g, hg, he, hug⟩ := hr
  obtain ⟨A, hs, hA'⟩ := even_series hg he
  have hA : ∀ z ∈ points Anc6.rightStrip,
      HasSum (fun n : ℕ => A n * (Real.exp (-(n * z.re)) * Real.cos (n * z.im))) (u z) := fun z hz => by
    rw [hug z hz]; exact hA' z (by rw [S03F5.points_right] at hz; exact hz.2)
  obtain ⟨a, ha0, ha⟩ := test_left φ
  have hφ : ∀ z, φ z ≠ 0 → z ∈ points Anc6.rightStrip := fun z hz => φ.tsupport_subset (subset_tsupport _ hz)
  have h1 := hasSum_integral_of_dominated_convergence (μ := (volume : Measure ℂ))
    (F := fun (n : ℕ) z => A n * (Real.exp (-(n * z.re)) * Real.cos (n * z.im)) * φ z)
    (f := fun z => u z * φ z) (fun n z => |A n| * Real.exp (-a) ^ n * |φ z|)
    (fun n => (Continuous.mul (by fun_prop) φ.contDiff.continuous).aestronglyMeasurable)
    (fun n => Eventually.of_forall fun z => by
      by_cases hz : φ z = 0
      · simp [hz]
      rw [norm_mul, norm_mul, norm_mul, Real.norm_eq_abs, Real.norm_eq_abs, Real.norm_eq_abs, Real.norm_eq_abs,
        abs_of_pos (Real.exp_pos _)]
      have a2 := Real.abs_cos_le_one (n * z.im)
      have a3 := abs_nonneg (A n)
      have a4 : Real.exp (-(n * z.re)) ≤ Real.exp (-a) ^ n := by
        rw [← Real.exp_nat_mul]
        exact Real.exp_le_exp.2 (by nlinarith [ha z hz, (Nat.cast_nonneg n : (0 : ℝ) ≤ n)])
      have a5 := (Real.exp_pos (-(n * z.re))).le
      calc |A n| * (Real.exp (-(n * z.re)) * |Real.cos (n * z.im)|) * |φ z|
          ≤ |A n| * (Real.exp (-(n * z.re)) * 1) * |φ z| := by gcongr
        _ ≤ |A n| * (Real.exp (-a) ^ n * 1) * |φ z| := by gcongr
        _ = _ := by ring)
    (Eventually.of_forall fun z => (hs _ (Real.exp_pos _).le (exp_neg_lt ha0)).mul_right _)
    (by simp only [tsum_mul_right]; exact (test_int φ).abs.const_mul _)
    (Eventually.of_forall fun z => by
      by_cases hz : φ z = 0
      · simp only [hz, mul_zero]; exact hasSum_zero
      · exact (hA z (hφ z hz)).mul_right _)
  have h2 := hasSum_integral_of_dominated_convergence (μ := volume.restrict (Ioo 0 π))
    (F := fun (n : ℕ) y => u (pt2 0 y) * (cf φ n * wave n y))
    (f := fun y => u (pt2 0 y) * swept φ y) (fun n y => |u (pt2 0 y)| * ((∫ z, |φ z|) * Real.exp (-a) ^ n))
    (fun n => (((hu.vert le_rfl).mul (continuous_const.mul (S06O2.wave_smooth n).continuous).continuousOn).aestronglyMeasurable
      measurableSet_Ioo))
    (fun n => Eventually.of_forall fun y => by
      rw [norm_mul, Real.norm_eq_abs]
      exact mul_le_mul_of_nonneg_left (term_swept_le ha n y) (abs_nonneg _))
    (Eventually.of_forall fun y => (summable_cf ha0 ha).mul_left _)
    (by simp only [tsum_mul_left]; exact hu.int_cut.abs.mul_const _)
    (Eventually.of_forall fun y => ((summable_cf ha0 ha).of_norm_bounded (term_swept_le ha · y)).hasSum.mul_left _)
  refine h1.unique (h2.congr_fun fun n => ?_)
  have e1 : ∀ z : ℂ, A n * (Real.exp (-(n * z.re)) * Real.cos (n * z.im)) * φ z =
      A n * (φ z * (Real.exp (-(n * z.re)) * Real.cos (n * z.im))) := fun z => by ring
  have e2 : ∀ y, u (pt2 0 y) * (cf φ n * wave n y) = u (pt2 0 y) * wave n y * cf φ n := fun y => by ring
  simp only [e1, e2]
  rw [integral_const_mul, integral_mul_const, ← coef_cut hu hs hA n]; rfl

end MoT.S06O4
