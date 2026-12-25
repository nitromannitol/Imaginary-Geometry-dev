import MoT.S04L1J
import MoT.S04L1G

/-!
# L1, part K: the motion is positive at positive times and tends to infinity

From `y` it goes below `b` with probability at most `b/y`, for all `d ≥ 0`: for `d > 0` by the quotient of the survival probabilities, for
`d = 0` by weak continuity.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real

namespace MoT.S04L1

/-- `condPosFrom` as a point of the space of probability measures. -/
def pm (v : ℝ) (p : ℝ × ℝ) : ProbabilityMeasure HalfPath := ⟨condPosFrom v p.1 p.2, isProbabilityMeasure' v p.1 p.2⟩

theorem continuous_pm (v : ℝ) : Continuous (pm v) := by
  refine continuous_iff_continuousAt.2 fun p => ?_
  exact ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.2 fun F => (continuous_integral_condPosFrom v F).tendsto p

/-- The paths which go below `b`. -/
def below (b : ℝ) : Set HalfPath := {w | ∃ t, w t < b}

theorem isOpen_below (b : ℝ) : IsOpen (below b) := by
  have : below b = ⋃ t : ℝ≥0, (fun w : HalfPath => w t) ⁻¹' Iio b := by ext w; simp [below]
  rw [this]
  exact isOpen_iUnion fun t => isOpen_Iio.preimage (continuous_eval_const t)

theorem srv_ratio {v d b y : ℝ} (hv : 0 < v) (hd : 0 < d) (hb : 0 < b) (hby : b < y) :
    (y - b) / y ≤ srv v d (y - b) / srv v d y := by
  have hy : 0 < y := hb.trans hby
  rw [div_le_div_iff₀ hy (srv_pos hv hd hy)]
  have h := convexOn_exp.2 (mem_univ (0 : ℝ)) (mem_univ (-2 * d * y / v)) (show 0 ≤ b / y by positivity)
    (show 0 ≤ (y - b) / y from div_nonneg (by linarith) hy.le) (by field_simp; ring)
  have e : (b / y) • (0 : ℝ) + ((y - b) / y) • (-2 * d * y / v) = -2 * d * (y - b) / v := by
    simp only [smul_eq_mul]; field_simp; ring
  rw [e] at h
  simp only [smul_eq_mul, Real.exp_zero, mul_one] at h
  have h2 := mul_le_mul_of_nonneg_right h hy.le
  have e2 : (b / y + (y - b) / y * Real.exp (-2 * d * y / v)) * y = b + (y - b) * Real.exp (-2 * d * y / v) := by
    field_simp
  rw [e2] at h2
  unfold srv
  nlinarith

theorem below_le_pos {v d b y : ℝ} (hv : 0 < v) (hd : 0 < d) (hb : 0 < b) (hy : 0 < y) :
    condPosFrom v d y (below b) ≤ ENNReal.ofReal (b / y) := by
  have := isProbabilityMeasure' v d y
  rcases le_or_gt y b with h | hby
  · refine prob_le_one.trans ?_
    rw [← ENNReal.ofReal_one]
    exact ENNReal.ofReal_le_ofReal ((one_le_div hy).2 h)
  have hyb : 0 < y - b := by linarith
  have hB := (isOpen_below b).measurableSet
  have h1 : ENNReal.ofReal (srv v d (y - b)) ≤ ENNReal.ofReal (srv v d y) * condPosFrom v d y (below b)ᶜ := by
    rw [← lintegral_indicator_one hB.compl, ← E1_survive hv hd hy (measurable_one.indicator hB.compl)]
    have h2 := E1_aliveInf hv hd hyb
    rw [srv, ← h2]
    refine lintegral_mono fun w => ?_
    have hs : ∀ t, lin v d y w t = lin v d (y - b) w t + b := fun t => by simp only [lin, ContinuousMap.coe_mk]; ring
    by_cases hw : lin v d (y - b) w ∈ aliveInf
    · have h3 : lin v d y w ∈ aliveInf := fun t => by rw [hs]; linarith [hw t]
      have h4 : lin v d y w ∈ (below b)ᶜ := by
        rintro ⟨t, ht⟩
        rw [hs] at ht
        linarith [hw t]
      rw [indicator_of_mem hw, indicator_of_mem h3, indicator_of_mem h4]
      simp
    · rw [indicator_of_notMem hw]; exact zero_le
  have hsy := srv_pos hv hd hy
  have hr := srv_ratio hv hd hb hby
  have h5 : ENNReal.ofReal ((y - b) / y) ≤ condPosFrom v d y (below b)ᶜ := by
    refine (ENNReal.ofReal_le_ofReal hr).trans ?_
    rw [ENNReal.ofReal_div_of_pos hsy]
    exact ENNReal.div_le_of_le_mul' h1
  have h6 := prob_add_prob_compl (μ := condPosFrom v d y) hB
  have h7 : condPosFrom v d y (below b) = 1 - condPosFrom v d y (below b)ᶜ :=
    ENNReal.eq_sub_of_add_eq (measure_ne_top _ _) h6
  rw [h7]
  refine (tsub_le_tsub_left h5 1).trans ?_
  rw [← ENNReal.ofReal_one, ← ENNReal.ofReal_sub _ (div_nonneg hyb.le hy.le)]
  refine ENNReal.ofReal_le_ofReal (le_of_eq ?_)
  field_simp; ring

/-- From `y` the motion goes below `b` with probability at most `b/y`. -/
theorem below_le {v d b y : ℝ} (hv : 0 < v) (hd : 0 ≤ d) (hb : 0 < b) (hy : 0 < y) :
    condPosFrom v d y (below b) ≤ ENNReal.ofReal (b / y) := by
  rcases hd.eq_or_lt with rfl | hd
  swap
  · exact below_le_pos hv hd hb hy
  have hlim : Tendsto (fun n : ℕ => pm v (1 / ((n : ℝ) + 1), y)) atTop (𝓝 (pm v (0, y))) :=
    ((continuous_pm v).tendsto (0, y)).comp (tendsto_one_div_add_atTop_nhds_zero_nat.prodMk_nhds tendsto_const_nhds)
  have h := ProbabilityMeasure.le_liminf_measure_open_of_tendsto hlim (isOpen_below b)
  refine h.trans (liminf_le_of_le (by isBoundedDefault) fun c hc => ?_)
  obtain ⟨n, hn⟩ := hc.exists
  exact hn.trans (below_le_pos hv (by positivity) hb hy)

/-- After the time `T` the motion goes below `b` with probability at most `E min(1, b/R_T)`. -/
theorem below_after_le {v d b x : ℝ} (hv : 0 < v) (hd : 0 ≤ d) (hb : 0 < b) (hx : 0 ≤ x) {T : ℝ≥0} (hT : 0 < T) :
    condPosFrom v d x (shiftPath T ⁻¹' below b) ≤ ∫⁻ w, min 1 (ENNReal.ofReal (b / w T)) ∂condPosFrom v d x := by
  have hB := (isOpen_below b).measurableSet
  have hm1 : Measurable fun p : ℝ × HalfPath => (below b).indicator (1 : HalfPath → ℝ≥0∞) p.2 :=
    (measurable_one.indicator hB).comp measurable_snd
  have hm2 : Measurable fun p : ℝ × HalfPath => min 1 (ENNReal.ofReal (b / p.1)) := by fun_prop
  have h1 := markov' (d := d) hv hx hT hm1
  have h2 := markov' (d := d) hv hx hT hm2
  dsimp only at h1 h2
  have e : condPosFrom v d x (shiftPath T ⁻¹' below b) =
      ∫⁻ w, (below b).indicator (1 : HalfPath → ℝ≥0∞) (shiftPath T w) ∂condPosFrom v d x := by
    rw [← lintegral_indicator_one (measurable_shiftPath T hB)]; rfl
  rw [e, h1, h2]
  refine setLIntegral_mono' measurableSet_Ioi fun y hy => mul_le_mul_right ?_ _
  have := isProbabilityMeasure' v d y
  rw [lintegral_indicator_one hB, lintegral_const, measure_univ, mul_one]
  exact le_min prob_le_one (below_le hv hd hb hy)

/-- At a fixed positive time the motion is positive. -/
theorem ae_pos_fixed {v d x : ℝ} (hv : 0 < v) (hx : 0 ≤ x) {T : ℝ≥0} (hT : 0 < T) :
    ∀ᵐ w ∂condPosFrom v d x, 0 < w T := by
  have hS : MeasurableSet {w : HalfPath | ¬ 0 < w T} := (measurable_eval T measurableSet_Ioi).compl
  have hm : Measurable fun p : ℝ × HalfPath => (Iic (0 : ℝ)).indicator (1 : ℝ → ℝ≥0∞) p.1 :=
    (measurable_one.indicator measurableSet_Iic).comp measurable_fst
  have h := markov' (d := d) hv hx hT hm
  have e : condPosFrom v d x {w : HalfPath | ¬ 0 < w T} =
      ∫⁻ w, (Iic (0 : ℝ)).indicator (1 : ℝ → ℝ≥0∞) (w T) ∂condPosFrom v d x := by
    rw [← lintegral_indicator_one hS]
    refine lintegral_congr fun w => ?_
    by_cases hw : 0 < w T <;> simp [indicator]
  rw [ae_iff, e, h]
  rw [setLIntegral_congr_fun (g := fun _ => 0) measurableSet_Ioi fun y hy => ?_]
  · simp
  · have hy : ¬ y ≤ 0 := not_le.2 hy
    simp [indicator, hy]

theorem ae_pos_from {v d x : ℝ} (hv : 0 < v) (hd : 0 ≤ d) (hx : 0 ≤ x) {T : ℝ≥0} (hT : 0 < T) :
    ∀ᵐ w ∂condPosFrom v d x, ∀ s, T ≤ s → 0 < w s := by
  have := isProbabilityMeasure' v d x
  let b : ℕ → ℝ := fun n => 1 / ((n : ℝ) + 1)
  have hb : ∀ n, 0 < b n := fun n => by positivity
  have hlim : Tendsto (fun n => ∫⁻ w, min 1 (ENNReal.ofReal (b n / w T)) ∂condPosFrom v d x) atTop (𝓝 0) := by
    have h0 : ∫⁻ _, (0 : ℝ≥0∞) ∂condPosFrom v d x = 0 := lintegral_zero
    rw [← h0]
    refine tendsto_lintegral_of_dominated_convergence (fun _ => 1) (fun n => ?_) (fun n => ae_of_all _ fun w => min_le_left _ _)
      (by simp) ?_
    · exact measurable_const.min ((measurable_const.div (measurable_eval T)).ennreal_ofReal)
    · refine ae_of_all _ fun w => ?_
      have h1 : Tendsto (fun n => ENNReal.ofReal (b n / w T)) atTop (𝓝 0) := by
        have h2 : Tendsto (fun n => b n / w T) atTop (𝓝 (0 / w T)) := tendsto_one_div_add_atTop_nhds_zero_nat.div_const _
        rw [zero_div] at h2
        simpa using ENNReal.tendsto_ofReal h2
      simpa using (tendsto_const_nhds (x := (1 : ℝ≥0∞))).min h1
  have hz : condPosFrom v d x (⋂ n, shiftPath T ⁻¹' below (b n)) = 0 := by
    refine le_antisymm (ge_of_tendsto' hlim fun n => ?_) zero_le
    exact (measure_mono (iInter_subset _ n)).trans (below_after_le hv hd (hb n) hx hT)
  rw [ae_iff]
  refine measure_mono_null (fun w hw => mem_iInter.2 fun n => ?_) hz
  simp only [mem_ofPred_eq, not_forall, not_lt] at hw
  obtain ⟨s, hs, h⟩ := hw
  refine ⟨s - T, ?_⟩
  simp only [shiftPath, ContinuousMap.coe_mk, add_tsub_cancel_of_le hs]
  exact h.trans_lt (hb n)

theorem ae_pos' {v d x : ℝ} (hv : 0 < v) (hd : 0 ≤ d) (hx : 0 ≤ x) :
    ∀ᵐ w ∂condPosFrom v d x, ∀ t : ℝ≥0, 0 < t → 0 < w t := by
  have h := ae_all_iff.2 fun n : ℕ => ae_pos_from hv hd hx (T := 1 / ((n : ℝ≥0) + 1)) (by positivity)
  filter_upwards [h] with w hw t ht
  obtain ⟨n, hn⟩ := exists_nat_one_div_lt (NNReal.coe_pos.2 ht)
  refine hw n t ?_
  rw [← NNReal.coe_le_coe]
  push_cast
  exact hn.le

/-! ## At infinity -/

theorem En_small {v : ℝ} (hv : 0 < v) (d K : ℝ) {T : ℝ≥0} (hT : 0 < T) (z : ℝ × ℝ × ℝ) :
    En v d z ({w : HalfPath | w T < K}.indicator 1) ≤ ENNReal.ofReal ((√(2 * π * (v * T)))⁻¹ * (2 * K)) := by
  have hI : MeasurableSet (Ioo (-K) K) := measurableSet_Ioo
  have hm : Measurable fun w : HalfPath => z.2.2 + √v * w T := ((measurable_eval T).const_mul _).const_add _
  have h1 : En v d z ({w : HalfPath | w T < K}.indicator 1) ≤
      ∫⁻ w, (Ioo (-K) K).indicator (1 : ℝ → ℝ≥0∞) (z.2.2 + √v * w.2.2 T) ∂W3 := by
    refine lintegral_mono fun w => ?_
    by_cases hw : pth v d z w ∈ {w : HalfPath | w T < K}
    · have h2 : |z.2.2 + √v * w.2.2 T| < K := by
        refine lt_of_le_of_lt ?_ hw
        simp only [pth, nrm, ContinuousMap.coe_mk]
        rw [← Real.sqrt_sq_eq_abs]
        exact Real.sqrt_le_sqrt (by nlinarith [sq_nonneg (z.1 + √v * w.1 T + d * T), sq_nonneg (z.2.1 + √v * w.2.1 T)])
      rw [indicator_of_mem hw, indicator_of_mem (show _ ∈ Ioo (-K) K from abs_lt.1 h2)]
      exact le_rfl
    · rw [indicator_of_notMem hw]; exact zero_le
  refine h1.trans ?_
  have hg : Measurable fun w : HalfPath => (Ioo (-K) K).indicator (1 : ℝ → ℝ≥0∞) (z.2.2 + √v * w T) :=
    (measurable_one.indicator hI).comp hm
  have hp : MeasurePreserving (fun w : HalfPath × HalfPath × HalfPath => w.2.2) W3 Lev.wiener :=
    measurePreserving_snd.comp measurePreserving_snd
  rw [hp.lintegral_comp hg]
  have hg2 : Measurable fun c : ℝ => (Ioo (-K) K).indicator (1 : ℝ → ℝ≥0∞) (z.2.2 + √v * c) :=
    (measurable_one.indicator hI).comp (by fun_prop)
  rw [← lintegral_map (f := fun c : ℝ => (Ioo (-K) K).indicator (1 : ℝ → ℝ≥0∞) (z.2.2 + √v * c)) hg2 (measurable_eval T),
    map_eval, (measurePreserving_gauss hv hT z.2.2).lintegral_comp (measurable_one.indicator hI), lintegral_indicator_one hI,
    withDensity_apply _ hI]
  calc _ ≤ ∫⁻ _ in Ioo (-K) K, ENNReal.ofReal (√(2 * π * (v * T)))⁻¹ := by
        refine lintegral_mono fun y => ENNReal.ofReal_le_ofReal ?_
        unfold gKer
        refine mul_le_of_le_one_right (by positivity) (Real.exp_le_one_iff.2 ?_)
        exact div_nonpos_of_nonpos_of_nonneg (neg_nonpos.2 (sq_nonneg _)) (by positivity)
    _ = ENNReal.ofReal ((√(2 * π * (v * T)))⁻¹ * (2 * K)) := by
        rw [setLIntegral_const, Real.volume_Ioo, ← ENNReal.ofReal_mul (by positivity)]
        congr 2; ring

theorem small_ball {v : ℝ} (hv : 0 < v) (d x K : ℝ) {T : ℝ≥0} (hT : 0 < T) :
    condPosFrom v d x {w | w T < K} ≤ ENNReal.ofReal ((√(2 * π * (v * T)))⁻¹ * (2 * K)) := by
  have hS : MeasurableSet {w : HalfPath | w T < K} := measurable_eval T measurableSet_Iio
  have h1 := lintegral_condPosFrom v d x (measurable_one.indicator hS)
  have h2 := lintegral_condPosFrom v d x (G := fun _ => ENNReal.ofReal ((√(2 * π * (v * T)))⁻¹ * (2 * K))) measurable_const
  have := isProbabilityMeasure' v d x
  rw [lintegral_const, measure_univ, mul_one] at h2
  rw [← lintegral_indicator_one hS, h1, h2]
  refine mul_le_mul_right ?_ _
  unfold dirInt
  refine lintegral_mono fun a => mul_le_mul_right (mul_le_mul_right ?_ _) _
  refine (En_small hv d K hT _).trans (le_of_eq ?_)
  rw [En, lintegral_const, measure_univ, mul_one]

theorem ae_eventually_ge {v d x : ℝ} (hv : 0 < v) (hd : 0 ≤ d) (hx : 0 ≤ x) {b : ℝ} (hb : 0 < b) :
    ∀ᵐ w ∂condPosFrom v d x, ∃ T : ℝ≥0, ∀ s, T ≤ s → b ≤ w s := by
  have := isProbabilityMeasure' v d x
  have key : ∀ K : ℝ, 0 < K → ∀ T : ℝ≥0, 0 < T → condPosFrom v d x (shiftPath T ⁻¹' below b) ≤
      ENNReal.ofReal ((√(2 * π * (v * T)))⁻¹ * (2 * K)) + ENNReal.ofReal (b / K) := by
    intro K hK T hT
    have hS : MeasurableSet {w : HalfPath | w T < K} := measurable_eval T measurableSet_Iio
    refine (below_after_le hv hd hb hx hT).trans ?_
    calc _ ≤ ∫⁻ w, ({w : HalfPath | w T < K}.indicator 1 w + ENNReal.ofReal (b / K)) ∂condPosFrom v d x := by
          refine lintegral_mono fun w => ?_
          by_cases hw : w T < K
          · rw [indicator_of_mem (show w ∈ {w : HalfPath | w T < K} from hw)]
            exact (min_le_left _ _).trans le_self_add
          · rw [indicator_of_notMem (show w ∉ {w : HalfPath | w T < K} from hw), zero_add]
            refine (min_le_right _ _).trans (ENNReal.ofReal_le_ofReal ?_)
            exact div_le_div_of_nonneg_left hb.le hK (not_lt.1 hw)
      _ = condPosFrom v d x {w | w T < K} + ENNReal.ofReal (b / K) := by
          rw [lintegral_add_right _ measurable_const, lintegral_indicator_one hS, lintegral_const, measure_univ, mul_one]
      _ ≤ _ := by gcongr; exact small_ball hv d x K hT
  have hz : condPosFrom v d x (⋂ n : ℕ, shiftPath ((n : ℝ≥0) + 1) ⁻¹' below b) = 0 := by
    have h1 : ∀ K : ℝ, 0 < K → condPosFrom v d x (⋂ n : ℕ, shiftPath ((n : ℝ≥0) + 1) ⁻¹' below b) ≤ ENNReal.ofReal (b / K) := by
      intro K hK
      have hl : Tendsto (fun n : ℕ => ENNReal.ofReal ((√(2 * π * (v * ((n : ℝ≥0) + 1 : ℝ≥0))))⁻¹ * (2 * K)) + ENNReal.ofReal (b / K))
          atTop (𝓝 (ENNReal.ofReal (0 * (2 * K)) + ENNReal.ofReal (b / K))) := by
        refine (ENNReal.tendsto_ofReal (Tendsto.mul_const _ ?_)).add tendsto_const_nhds
        refine tendsto_inv_atTop_zero.comp (Real.tendsto_sqrt_atTop.comp ?_)
        push_cast
        have h2 : Tendsto (fun n : ℕ => (n : ℝ) + 1) atTop atTop := tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop
        exact (h2.const_mul_atTop hv).const_mul_atTop (by positivity)
      rw [zero_mul, ENNReal.ofReal_zero, zero_add] at hl
      exact ge_of_tendsto' hl fun n => (measure_mono (iInter_subset _ n)).trans (key K hK _ (by positivity))
    have hl : Tendsto (fun n : ℕ => ENNReal.ofReal (b / ((n : ℝ) + 1))) atTop (𝓝 0) := by
      have h2 : Tendsto (fun n : ℕ => b / ((n : ℝ) + 1)) atTop (𝓝 0) :=
        tendsto_const_nhds.div_atTop (tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop)
      simpa using ENNReal.tendsto_ofReal h2
    exact le_antisymm (ge_of_tendsto' hl fun n => h1 _ (by positivity)) zero_le
  rw [ae_iff]
  refine measure_mono_null (fun w hw => mem_iInter.2 fun n => ?_) hz
  simp only [mem_ofPred_eq, not_exists, not_forall, not_le] at hw
  obtain ⟨s, hs, h⟩ := hw ((n : ℝ≥0) + 1)
  refine ⟨s - ((n : ℝ≥0) + 1), ?_⟩
  simp only [shiftPath, ContinuousMap.coe_mk, add_tsub_cancel_of_le hs]
  exact h

theorem ae_tendsto_atTop' {v d x : ℝ} (hv : 0 < v) (hd : 0 ≤ d) (hx : 0 ≤ x) :
    ∀ᵐ w ∂condPosFrom v d x, Tendsto (fun t => w t) atTop atTop := by
  have h := ae_all_iff.2 fun n : ℕ => ae_eventually_ge hv hd hx (b := (n : ℝ) + 1) (by positivity)
  filter_upwards [h] with w hw
  refine tendsto_atTop.2 fun b => ?_
  obtain ⟨n, hn⟩ := exists_nat_ge b
  obtain ⟨T, hT⟩ := hw n
  filter_upwards [eventually_ge_atTop T] with s hs
  linarith [hT s hs]

end MoT.S04L1
