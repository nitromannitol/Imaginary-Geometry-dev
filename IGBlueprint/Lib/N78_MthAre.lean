import IGBlueprint.Lib.N78_MthTxt
import IGBlueprint.Lib.N28_4FinPolar

/-!
# Node 78.1, thin seed lines: from the one-point estimate to the area

`area_mean`: the expected area of the `δ`-neighbourhood of the ray in a ball is at most a power of `δ`. `plane_thin`: almost surely the range of the
whole-plane ray is thin.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped NNReal ENNReal Real

namespace IGBlueprint.Lib.N78_Mth

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N78_Mco (nearSet)

theorem good_flow {q : ℝ} (hq : flowing q) : (Seed.flow q 0 0).good := by
  refine ⟨hq.1, ?_⟩
  have := hq.2
  simp only [Seed.flow, mul_zero, zero_div, add_zero]
  linarith

/-- Points of the ball within `δ` of a rational time. -/
def Nr (R : ℕ) (δ : ℝ) : Set (PlaneRay × ℂ) := {p | p.2 ∈ closedBall (0 : ℂ) R ∧ ∃ t : ℚ, ‖p.1.η t - p.2‖ < δ}

theorem measurableSet_nr (R : ℕ) (δ : ℝ) : MeasurableSet (Nr R δ) := by
  have h1 : Nr R δ = (Prod.snd ⁻¹' closedBall (0 : ℂ) R) ∩ ⋃ t : ℚ, {p : PlaneRay × ℂ | ‖p.1.η t - p.2‖ < δ} := by
    ext p; simp [Nr]
  rw [h1]
  refine (measurable_snd isClosed_closedBall.measurableSet).inter (MeasurableSet.iUnion fun t => ?_)
  exact measurableSet_lt (((N24_5.measurable_rayη (t : ℝ)).comp measurable_fst).sub measurable_snd).norm measurable_const

theorem near_sub {e : PlaneRay} (he : Continuous e.η) (R : ℕ) {ε δ : ℝ} (h : ε < δ) :
    nearSet (closedBall 0 R) (range e.η) ε ⊆ Prod.mk e ⁻¹' Nr R δ := by
  rintro z ⟨hz, _, ⟨t, rfl⟩, hd⟩
  have ho : IsOpen {s : ℝ | ‖e.η s - z‖ < δ} := isOpen_lt ((he.sub continuous_const).norm) continuous_const
  obtain ⟨u, hu⟩ := Rat.denseRange_cast.exists_mem_open ho ⟨t, by
    show ‖e.η t - z‖ < δ
    rw [← dist_eq_norm, dist_comm]
    exact hd.trans_lt h⟩
  exact ⟨hz, u, hu⟩

theorem vol_ball (r : ℝ) (hr : 0 ≤ r) : volume (closedBall (0 : ℂ) r) = ENNReal.ofReal (π * r ^ 2) := by
  rw [Complex.volume_closedBall, mul_comm, ENNReal.ofReal_mul Real.pi_pos.le, ENNReal.ofReal_pow hr]
  congr 1
  rw [← ENNReal.ofReal_coe_nnreal]
  rfl

/-- **The expected area.** -/
theorem area_mean {P : Measure PlaneRay} [IsProbabilityMeasure P] {C α : ℝ} (hC : 0 < C) (hα : 0 < α)
    (h : ∀ (y : ℂ) (δ : ℝ), y ≠ 0 → 0 < δ → P {a | ∃ t, ‖a.η t - y‖ < δ} ≤ ENNReal.ofReal (C * (δ / ‖y‖) ^ α)) (R : ℕ) :
    ∃ D β : ℝ, 0 < D ∧ 0 < β ∧ ∀ δ ∈ Ioc (0 : ℝ) 1, ∫⁻ e, volume (Prod.mk e ⁻¹' Nr R δ) ∂P ≤ ENNReal.ofReal (D * δ ^ β) := by
  refine ⟨π + C * (π * R ^ 2), min 1 (α / 2), by positivity, by positivity, fun δ hδ => ?_⟩
  have hs : 0 < √δ := Real.sqrt_pos.2 hδ.1
  rw [← Measure.prod_apply (measurableSet_nr R δ), Measure.prod_apply_symm (measurableSet_nr R δ)]
  have hb : ∀ y : ℂ, P ((fun e => (e, y)) ⁻¹' Nr R δ) ≤
      (closedBall (0 : ℂ) √δ).indicator (fun _ => 1) y + (closedBall (0 : ℂ) R).indicator (fun _ => ENNReal.ofReal (C * √δ ^ α)) y := by
    intro y
    by_cases h1 : y ∈ closedBall (0 : ℂ) √δ
    · rw [indicator_of_mem h1]
      exact prob_le_one.trans le_self_add
    · by_cases h2 : y ∈ closedBall (0 : ℂ) R
      · rw [indicator_of_notMem h1, indicator_of_mem h2, zero_add]
        rw [mem_closedBall, dist_zero_right, not_le] at h1
        have hy : 0 < ‖y‖ := hs.trans h1
        refine (measure_mono ?_).trans ((h y δ (norm_pos_iff.1 hy) hδ.1).trans (ENNReal.ofReal_le_ofReal ?_))
        · rintro e ⟨-, t, ht⟩
          exact ⟨t, ht⟩
        · refine mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (by have := hδ.1; positivity) ?_ hα.le) hC.le
          rw [div_le_iff₀ hy]
          nlinarith [Real.mul_self_sqrt hδ.1.le]
      · have h3 : (fun e : PlaneRay => (e, y)) ⁻¹' Nr R δ = ∅ := by
          ext e
          simp only [Nr, mem_preimage, mem_ofPred_eq, mem_empty_iff_false, iff_false]
          exact fun h4 => h2 h4.1
        rw [h3, measure_empty]
        exact zero_le
  refine (lintegral_mono hb).trans ?_
  rw [lintegral_add_left ((measurable_const).indicator isClosed_closedBall.measurableSet), lintegral_indicator isClosed_closedBall.measurableSet,
    lintegral_indicator isClosed_closedBall.measurableSet, setLIntegral_const, setLIntegral_const, one_mul, vol_ball _ hs.le, vol_ball _ (Nat.cast_nonneg R),
    ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_add (by positivity) (by positivity)]
  refine ENNReal.ofReal_le_ofReal ?_
  have e1 : √δ ^ 2 = δ := Real.sq_sqrt hδ.1.le
  have e2 : √δ ^ α = δ ^ (α / 2) := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_mul hδ.1.le]
    congr 1; ring
  have h1 : δ ≤ δ ^ min 1 (α / 2) := by
    conv_lhs => rw [← Real.rpow_one δ]
    exact Real.rpow_le_rpow_of_exponent_ge hδ.1 hδ.2 (min_le_left _ _)
  have h2 : δ ^ (α / 2) ≤ δ ^ min 1 (α / 2) := Real.rpow_le_rpow_of_exponent_ge hδ.1 hδ.2 (min_le_right _ _)
  rw [e1, e2, add_mul]
  refine add_le_add (mul_le_mul_of_nonneg_left h1 Real.pi_pos.le) ?_
  calc C * δ ^ (α / 2) * (π * R ^ 2) = C * (π * R ^ 2) * δ ^ (α / 2) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left h2 (by positivity)

/-- Random numbers with means at most a power of the scale are almost surely at most a power of the scale. -/
theorem ae_power {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {f : ℕ → Ω → ℝ≥0∞} (hf : ∀ n, Measurable (f n)) {D β : ℝ} (hD : 0 < D) (hβ : 0 < β)
    (h : ∀ n, ∫⁻ x, f n x ∂P ≤ ENNReal.ofReal (D * ((1 / 2 : ℝ) ^ n) ^ β)) :
    ∀ᵐ x ∂P, ∃ M : ℝ, 0 < M ∧ ∀ n, f n x ≤ ENNReal.ofReal (M * ((1 / 2 : ℝ) ^ n) ^ (β / 2)) := by
  have hp : ∀ (n : ℕ) (c : ℝ), 0 < ((1 / 2 : ℝ) ^ n) ^ c := fun n c => by positivity
  set g : ℕ → Ω → ℝ≥0∞ := fun n x => ENNReal.ofReal (((1 / 2 : ℝ) ^ n) ^ (-(β / 2))) * f n x with hg
  have hgm : ∀ n, Measurable (g n) := fun n => (hf n).const_mul _
  have h1 : ∀ n, ∫⁻ x, g n x ∂P ≤ ENNReal.ofReal (D * ((1 / 2 : ℝ) ^ (β / 2)) ^ n) := fun n => by
    simp only [hg]
    rw [lintegral_const_mul _ (hf n)]
    refine (mul_le_mul_right (h n) _).trans ?_
    rw [← ENNReal.ofReal_mul (hp n _).le]
    refine ENNReal.ofReal_le_ofReal (le_of_eq ?_)
    have e : ((1 / 2 : ℝ) ^ (β / 2)) ^ n = ((1 / 2 : ℝ) ^ n) ^ (β / 2) := by
      rw [← Real.rpow_natCast, ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num), ← Real.rpow_mul (by norm_num), mul_comm]
    rw [e, mul_left_comm, ← Real.rpow_add (by positivity)]
    congr 2; ring
  have hr0 : (0 : ℝ) ≤ (1 / 2 : ℝ) ^ (β / 2) := by positivity
  have hr1 : (1 / 2 : ℝ) ^ (β / 2) < 1 := Real.rpow_lt_one (by norm_num) (by norm_num) (by positivity)
  have hs : Summable fun n : ℕ => D * ((1 / 2 : ℝ) ^ (β / 2)) ^ n := (summable_geometric_of_lt_one hr0 hr1).mul_left D
  have h2 : ∫⁻ x, ∑' n, g n x ∂P ≠ ⊤ := by
    rw [lintegral_tsum fun n => (hgm n).aemeasurable]
    refine ne_top_of_le_ne_top ?_ (ENNReal.tsum_le_tsum h1)
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun n => by positivity) hs]
    exact ENNReal.ofReal_ne_top
  filter_upwards [ae_lt_top (Measurable.tsum hgm) h2] with x hx
  refine ⟨(∑' n, g n x).toReal + 1, by positivity, fun n => ?_⟩
  have h3 : g n x ≤ ENNReal.ofReal ((∑' n, g n x).toReal + 1) := by
    refine (ENNReal.le_tsum (f := fun n => g n x) n).trans ?_
    conv_lhs => rw [← ENNReal.ofReal_toReal hx.ne]
    exact ENNReal.ofReal_le_ofReal (by linarith)
  have h4 : f n x = ENNReal.ofReal (((1 / 2 : ℝ) ^ n) ^ (β / 2)) * g n x := by
    simp only [hg]
    rw [← mul_assoc, ← ENNReal.ofReal_mul (hp n _).le, ← Real.rpow_add (by positivity), add_neg_cancel, Real.rpow_zero, ENNReal.ofReal_one, one_mul]
  rw [h4, mul_comm _ (((1 / 2 : ℝ) ^ n) ^ (β / 2)), ENNReal.ofReal_mul (hp n _).le]
  exact mul_le_mul_right h3 _

/-- **The whole-plane ray is thin.** -/
theorem plane_thin (hS : PlaneOneStep) {q : ℝ} (hq : flowing q) : ∀ᵐ e ∂(Seed.flow q 0 0).rayLaw, ThinPl (range e.η) := by
  have hp : (Seed.flow q 0 0).good := good_flow hq
  have : IsProbabilityMeasure (Seed.flow q 0 0).rayLaw := (N24_5.planeLaw_rayLaw hp).1
  obtain ⟨C, α, hC, hα, h⟩ := hS q hq
  have h1 : ∀ R : ℕ, ∀ᵐ e ∂(Seed.flow q 0 0).rayLaw, ∃ β M : ℝ, 0 < β ∧ 0 < M ∧
      ∀ n : ℕ, volume (Prod.mk e ⁻¹' Nr R ((1 / 2 : ℝ) ^ n)) ≤ ENNReal.ofReal (M * ((1 / 2 : ℝ) ^ n) ^ β) := fun R => by
    obtain ⟨D, β, hD, hβ, h2⟩ := area_mean hC hα h R
    filter_upwards [ae_power (f := fun n e => volume (Prod.mk e ⁻¹' Nr R ((1 / 2 : ℝ) ^ n)))
      (fun n => measurable_measure_prodMk_left (measurableSet_nr R _)) hD hβ
      fun n => h2 _ ⟨by positivity, pow_le_one₀ (by norm_num) (by norm_num)⟩] with e he
    obtain ⟨M, hM, h3⟩ := he
    exact ⟨β / 2, M, by positivity, hM, h3⟩
  filter_upwards [ae_all_iff.2 h1, N28_4Fin.ae_continuous_eta hp] with e he hc R
  obtain ⟨β, M, hβ, hM, h2⟩ := he R
  have hV : volume (closedBall (0 : ℂ) R) = ENNReal.ofReal (π * (R : ℝ) ^ 2) := vol_ball _ (Nat.cast_nonneg R)
  refine ⟨β, max M (π * R ^ 2) * 4 ^ β, hβ, fun ε hε => ?_⟩
  have hεβ : 0 ≤ ε ^ β := Real.rpow_nonneg hε.1.le β
  rcases lt_or_ge ε (1 / 4) with h3 | h3
  · obtain ⟨n, hn1, hn2⟩ := exists_nat_pow_near_of_lt_one (x := 2 * ε) (y := (1 / 2 : ℝ)) (by linarith [hε.1]) (by linarith) (by norm_num) (by norm_num)
    refine (measure_mono (near_sub hc R (show ε < (1 / 2 : ℝ) ^ n by linarith [hε.1]))).trans ((h2 n).trans (ENNReal.ofReal_le_ofReal ?_))
    rw [pow_succ] at hn1
    have h4 : ((1 / 2 : ℝ) ^ n) ^ β ≤ (4 * ε) ^ β := Real.rpow_le_rpow (by positivity) (by linarith) hβ.le
    rw [Real.mul_rpow (by norm_num) hε.1.le] at h4
    rw [mul_assoc]
    exact mul_le_mul (le_max_left _ _) h4 (by positivity) (by positivity)
  · refine (measure_mono fun u hu => hu.1).trans ?_
    rw [hV]
    refine ENNReal.ofReal_le_ofReal ?_
    have h4 : (1 : ℝ) ≤ (4 * ε) ^ β := Real.one_le_rpow (by linarith) hβ.le
    rw [Real.mul_rpow (by norm_num) hε.1.le] at h4
    rw [mul_assoc]
    calc π * (R : ℝ) ^ 2 ≤ max M (π * R ^ 2) * 1 := by rw [mul_one]; exact le_max_right _ _
      _ ≤ _ := mul_le_mul_of_nonneg_left h4 (by positivity)

end IGBlueprint.Lib.N78_Mth
