import IGBlueprint.Lib.N78_KmiMom
import IGBlueprint.Lib.N78_KmiSum

/-!
# Node 78.1, sub-part E0: the pieces of a test at a dyadic scale

`near`: the pieces `φ ψ_{n,k}` whose support meets the trace. Their number times `4⁻ⁿ` is at most a constant times the area of a
neighbourhood of the trace (`near_card`); the squares of the conditional means of all the pieces sum to at most
`S (n + 1)³ 4⁻ⁿ` (`pieces_sq`).
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped NNReal ENNReal Real

namespace IGBlueprint.Lib.N78_Kmi

open IGBlueprint IGBlueprint.E3 InteractingSLE.WangWu

theorem cell_dist {n : ℕ} {k : ℤ × ℤ} {z y : ℂ} (hz : z ∈ pouCell n k) (hy : y ∈ pouCell n k) : dist z y ≤ 4 / 2 ^ n := by
  have h2 : (0 : ℝ) < 2 ^ n := pow_pos two_pos n
  have key : ∀ a b j : ℝ, |a * 2 ^ n - j| ≤ 1 → |b * 2 ^ n - j| ≤ 1 → |a - b| ≤ 2 / 2 ^ n := fun a b j h1 h3 => by
    have e : |a - b| * 2 ^ n = |a * 2 ^ n - b * 2 ^ n| := by rw [← sub_mul, abs_mul, abs_of_pos h2]
    rw [le_div_iff₀ h2, e]
    rw [abs_le] at h1 h3 ⊢
    constructor <;> nlinarith [h1.1, h1.2, h3.1, h3.2]
  rw [dist_eq_norm]
  calc ‖z - y‖ ≤ |(z - y).re| + |(z - y).im| := Complex.norm_le_abs_re_add_abs_im _
    _ ≤ 2 / 2 ^ n + 2 / 2 ^ n := by
        rw [Complex.sub_re, Complex.sub_im]
        exact add_le_add (key _ _ _ hz.1 hy.1) (key _ _ _ hz.2 hy.2)
    _ = 4 / 2 ^ n := by ring

theorem small_ball {n : ℕ} {k : ℤ × ℤ} {z : ℂ} (hz : z ∈ ball (pouCentre n k) (1 / 2 / 2 ^ n)) :
    |z.re * 2 ^ n - k.1| < 1 / 2 ∧ |z.im * 2 ^ n - k.2| < 1 / 2 := by
  have h2 : (0 : ℝ) < 2 ^ n := pow_pos two_pos n
  rw [mem_ball, dist_eq_norm, lt_div_iff₀ h2] at hz
  constructor
  · have h := mul_le_mul_of_nonneg_right (Complex.abs_re_le_norm (z - pouCentre n k)) h2.le
    have e : z.re * 2 ^ n - k.1 = (z - pouCentre n k).re * 2 ^ n := by
      rw [Complex.sub_re, show (pouCentre n k).re = (k.1 : ℝ) / 2 ^ n from rfl]; field_simp
    rw [e, abs_mul, abs_of_pos h2]
    exact h.trans_lt hz
  · have h := mul_le_mul_of_nonneg_right (Complex.abs_im_le_norm (z - pouCentre n k)) h2.le
    have e : z.im * 2 ^ n - k.2 = (z - pouCentre n k).im * 2 ^ n := by
      rw [Complex.sub_im, show (pouCentre n k).im = (k.2 : ℝ) / 2 ^ n from rfl]; field_simp
    rw [e, abs_mul, abs_of_pos h2]
    exact h.trans_lt hz

theorem small_disj (n : ℕ) (k j : ℤ × ℤ) (h : k ≠ j) :
    Disjoint (ball (pouCentre n k) (1 / 2 / 2 ^ n)) (ball (pouCentre n j) (1 / 2 / 2 ^ n)) := by
  rw [Set.disjoint_left]
  intro z h1 h2
  obtain ⟨a1, a2⟩ := small_ball h1
  obtain ⟨b1, b2⟩ := small_ball h2
  have key : ∀ (x : ℝ) (a b : ℤ), |x - a| < 1 / 2 → |x - b| < 1 / 2 → a = b := fun x a b h3 h4 => by
    rw [abs_lt] at h3 h4
    have h5 : (a : ℝ) < b + 1 := by linarith [h3.1, h4.2]
    have h6 : (b : ℝ) < a + 1 := by linarith [h3.2, h4.1]
    have h7 : a < b + 1 := by exact_mod_cast h5
    have h8 : b < a + 1 := by exact_mod_cast h6
    omega
  exact h (Prod.ext (key _ _ _ a1 b1) (key _ _ _ a2 b2))

open scoped Classical in
/-- The pieces whose support meets the trace. -/
def near (φ : Test hWin) (R : ℝ) (n : ℕ) (c : Curve) : Finset (ℤ × ℤ) :=
  (pouIdx (scaleIdx R n)).filter fun k => ∃ y ∈ tsupport (pouTest φ n k), pt y ∈ c.trace

theorem near_cell {φ : Test hWin} {R : ℝ} {n : ℕ} {c : Curve} {k : ℤ × ℤ} (hk : k ∈ near φ R n c) {δ : ℝ}
    (hδ : 4 / 2 ^ n ≤ δ) : pouCell n k ⊆ nearTrace (cthickening δ (tsupport φ)) c (4 / 2 ^ n) := by
  classical
  obtain ⟨y, hy, hyt⟩ := (Finset.mem_filter.1 hk).2
  obtain ⟨h1, h2⟩ := tsupport_pouTest_subset φ n k hy
  intro z hz
  have hd := cell_dist hz h2
  exact ⟨mem_cthickening_of_dist_le z y δ _ h1 (hd.trans hδ), y, hyt, hd⟩

theorem near_card (φ : Test hWin) (R : ℝ) (n : ℕ) (c : Curve) {δ : ℝ} (hδ : 4 / 2 ^ n ≤ δ) :
    ((near φ R n c).card : ℝ≥0∞) * ENNReal.ofReal (4 ^ n)⁻¹ ≤
      2 * volume (nearTrace (cthickening δ (tsupport φ)) c (4 / 2 ^ n)) := by
  have hv : ∀ k, ENNReal.ofReal (4 ^ n)⁻¹ ≤ 2 * volume (ball (pouCentre n k) (1 / 2 / 2 ^ n)) := fun k => by
    rw [Complex.volume_ball, ← ENNReal.ofReal_pow (by positivity), ← ENNReal.ofReal_coe_nnreal, NNReal.coe_real_pi,
      ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_ofNat, ← ENNReal.ofReal_mul (by norm_num)]
    refine ENNReal.ofReal_le_ofReal ?_
    have e : ((1 : ℝ) / 2 / 2 ^ n) ^ 2 = (4 ^ n)⁻¹ / 4 := by
      rw [div_pow, ← pow_mul, mul_comm n 2, pow_mul]; norm_num; ring
    rw [e]
    have : (0 : ℝ) < (4 ^ n)⁻¹ := by positivity
    nlinarith [Real.pi_gt_three]
  calc ((near φ R n c).card : ℝ≥0∞) * ENNReal.ofReal (4 ^ n)⁻¹ = ∑ _k ∈ near φ R n c, ENNReal.ofReal (4 ^ n)⁻¹ := by
        rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ ∑ k ∈ near φ R n c, 2 * volume (ball (pouCentre n k) (1 / 2 / 2 ^ n)) := Finset.sum_le_sum fun k _ => hv k
    _ = 2 * volume (⋃ k ∈ near φ R n c, ball (pouCentre n k) (1 / 2 / 2 ^ n)) := by
        rw [← Finset.mul_sum, measure_biUnion_finset (fun k _ j _ h => small_disj n k j h) fun k _ => measurableSet_ball]
    _ ≤ _ := by
        refine mul_le_mul_right (measure_mono (iUnion₂_subset fun k hk => ?_)) _
        refine subset_trans (fun z hz => ?_) (near_cell hk hδ)
        obtain ⟨h1, h2⟩ := small_ball hz
        exact ⟨by linarith, by linarith⟩

theorem centre_le {R : ℝ} (hR : 0 ≤ R) {n : ℕ} {k : ℤ × ℤ} (hk : k ∈ pouIdx (scaleIdx R n)) :
    ‖pouCentre n k‖ ≤ 2 * (R + 1) := by
  have h2 : (0 : ℝ) < 2 ^ n := pow_pos two_pos n
  have h1 : (1 : ℝ) ≤ 2 ^ n := one_le_pow₀ (by norm_num)
  obtain ⟨ha, hb⟩ := Finset.mem_product.1 hk
  have key : ∀ j : ℤ, j ∈ Finset.Icc (-(scaleIdx R n : ℤ)) (scaleIdx R n) → |(j : ℝ) / 2 ^ n| ≤ R + 1 := fun j hj => by
    obtain ⟨h3, h4⟩ := Finset.mem_Icc.1 hj
    have h5 : |(j : ℝ)| ≤ scaleIdx R n := abs_le.2 ⟨by exact_mod_cast h3, by exact_mod_cast h4⟩
    rw [abs_div, abs_of_pos h2, div_le_iff₀ h2]
    nlinarith [scaleIdx_le hR n]
  calc ‖pouCentre n k‖ ≤ |(k.1 : ℝ) / 2 ^ n| + |(k.2 : ℝ) / 2 ^ n| := Complex.norm_le_abs_re_add_abs_im _
    _ ≤ _ := by linarith [key _ ha, key _ hb]

/-- **The conditional means of the pieces.** -/
theorem pieces_sq (k : ℝ) (hk : 0 < k) (w : Word) (hw : w.ordered)
    (μ : Measure (Curve × HField)) [IsProbabilityMeasure μ] (hμ : μ.map Prod.snd = (paired k w).map Prod.snd)
    (φ : Test hWin) {R : ℝ} (hR : 0 ≤ R) :
    (∀ᵐ c ∂μ.map Prod.fst, ∀ (n : ℕ), ∀ j ∈ pouIdx (scaleIdx R n),
      Integrable (fun u : HField => u (pouTest φ n j)) (μ.condKernel c)) ∧
    ∀ᵐ c ∂μ.map Prod.fst, ∃ S : ℝ, 0 ≤ S ∧ ∀ n : ℕ,
      ENNReal.ofReal (4 ^ n) * ∑ j ∈ pouIdx (scaleIdx R n), ‖∫ u, u (pouTest φ n j) ∂μ.condKernel c‖ₑ ^ 2 ≤
        ENNReal.ofReal (S * (n + 1) ^ 3) := by
  obtain ⟨A, hA, h⟩ := field_sq_le k w (R := 2 * (R + 1)) (by positivity)
  obtain ⟨B, hB⟩ := φ.continuous.bounded_above_of_compact_support φ.hasCompactSupport
  have hs : μ.map Prod.snd = w.field k := hμ.trans (N4_1.paired_snd' hk hw)
  have hp : ∀ (n : ℕ), ∀ j ∈ pouIdx (scaleIdx R n), MemLp (fun T : HField => T (pouTest φ n j)) 2 (μ.map Prod.snd) ∧
      ∫ T, (T (pouTest φ n j)) ^ 2 ∂μ.map Prod.snd ≤ A * B ^ 2 / 16 ^ n * (n + 1) := fun n j hj => by
    rw [hs]
    refine h n _ B _ (centre_le hR hj) (fun z => ?_) fun z hz => ?_
    · rw [pouTest_apply, abs_mul]
      calc |φ z| * |pouSq n j z| ≤ B * 1 :=
            mul_le_mul (hB z) (abs_pouSq_le_one n j z) (abs_nonneg _) ((norm_nonneg _).trans (hB z))
        _ = B := mul_one B
    · rw [pouTest_apply, pouSq_eq_zero_of_notMem_ball hz, mul_zero]
  have hm : ∀ ψ : Test hWin, Measurable fun c => ∫ u, u ψ ∂μ.condKernel c := fun ψ =>
    ((LQGMetric.measurable_distOn_apply ψ).stronglyMeasurable.integral_kernel (κ := μ.condKernel)).measurable
  constructor
  · refine ae_all_iff.2 fun n => (ae_ball_iff (Finset.countable_toSet _)).2 fun j hj => ?_
    exact (kernel_sq_le (hp n j hj).1).1
  · refine ae_growth (A := A * B ^ 2 * (2 * R + 3) ^ 2) (fun n => (Finset.measurable_sum _ fun j _ => (hm _).enorm.pow_const 2).const_mul _) fun n => ?_
    rw [lintegral_const_mul _ (Finset.measurable_sum _ fun j _ => (hm _).enorm.pow_const 2),
      lintegral_finsetSum _ fun j _ => (hm _).enorm.pow_const 2]
    calc ENNReal.ofReal (4 ^ n) * ∑ j ∈ pouIdx (scaleIdx R n), ∫⁻ c, ‖∫ u, u (pouTest φ n j) ∂μ.condKernel c‖ₑ ^ 2 ∂μ.map Prod.fst
        ≤ ENNReal.ofReal (4 ^ n) * ∑ _j ∈ pouIdx (scaleIdx R n), ENNReal.ofReal (A * B ^ 2 / 16 ^ n * (n + 1)) := by
          gcongr with j hj
          exact (kernel_sq_le (hp n j hj).1).2.trans (ENNReal.ofReal_le_ofReal (hp n j hj).2)
      _ = ENNReal.ofReal (4 ^ n * ((pouIdx (scaleIdx R n)).card * (A * B ^ 2 / 16 ^ n * (n + 1)))) := by
          rw [Finset.sum_const, nsmul_eq_mul, ENNReal.ofReal_mul (p := (4 : ℝ) ^ n) (by positivity),
            ENNReal.ofReal_mul (p := ((pouIdx (scaleIdx R n)).card : ℝ)) (by positivity), ENNReal.ofReal_natCast]
      _ ≤ _ := by
          refine ENNReal.ofReal_le_ofReal ?_
          have h16 : (16 : ℝ) ^ n = 4 ^ n * 4 ^ n := by rw [← mul_pow]; norm_num
          calc 4 ^ n * (((pouIdx (scaleIdx R n)).card : ℝ) * (A * B ^ 2 / 16 ^ n * (n + 1)))
              ≤ 4 ^ n * (((2 * R + 3) ^ 2 * 4 ^ n) * (A * B ^ 2 / 16 ^ n * (n + 1))) := by
                gcongr
                exact card_pouIdx_scaleIdx_le hR n
            _ = _ := by rw [h16]; field_simp

end IGBlueprint.Lib.N78_Kmi
