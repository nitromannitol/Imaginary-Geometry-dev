import IGBlueprint.Lib.N78_MliRec
import IGBlueprint.Lib.N78_MliMol
import IGBlueprint.Lib.N78_McoGen

/-!
# Node 78.1, limit step: the weight

The weight at a point `z` is a constant plus the logarithm of the distance between `z` and the finite trace of the curve.
It bounds the loss of variance at small round bumps (`var_wt`), and its fourth power is integrable on compact sets when the
trace is thin (`wt_int`).
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real

namespace IGBlueprint.Lib.N78_Mli

open IGBlueprint IGBlueprint.Lib.N42_1Fin
open IGBlueprint.Lib.N78_Mct (SetRec Loc)
open IGBlueprint.Lib.N78_Mco (ThinIn nearSet thin_geomS)

/-- The distance to the finite trace, at most one. -/
def ds (y : Curve) (z : ℂ) : ℝ := (min (Metric.infEDist z y.finiteTrace) 1).toReal

/-- The weight. -/
def wt (c : ℝ) (y : Curve) (z : ℂ) : ℝ := 1 + c * Real.log (1 + (2 * |z.im| + 1) / (ds y z / 2))

theorem ds_nonneg (y : Curve) (z : ℂ) : 0 ≤ ds y z := ENNReal.toReal_nonneg

theorem ds_le (y : Curve) (z : ℂ) : ds y z ≤ 1 := ENNReal.toReal_mono ENNReal.one_ne_top (min_le_right _ _)

theorem ds_dist {y : Curve} {z x : ℂ} (h : x ∈ y.finiteTrace) : ds y z ≤ ‖x - z‖ := by
  rw [← dist_eq_norm, dist_comm]
  refine ENNReal.toReal_le_of_le_ofReal dist_nonneg ((min_le_left _ _).trans ?_)
  rw [← edist_dist]; exact Metric.infEDist_le_edist_of_mem h

theorem ds_near {y : Curve} {z : ℂ} {r : ℝ} (hr : r ≤ 1) (h : ds y z < r) : ∃ x ∈ y.finiteTrace, dist z x < r := by
  have h1 : min (Metric.infEDist z y.finiteTrace) 1 < ENNReal.ofReal r :=
    (ENNReal.lt_ofReal_iff_toReal_lt (ne_top_of_le_ne_top ENNReal.one_ne_top (min_le_right _ _))).2 h
  rcases min_lt_iff.1 h1 with h2 | h2
  · obtain ⟨x, hx, h3⟩ := Metric.infEDist_lt_iff.1 h2
    refine ⟨x, hx, ?_⟩
    rw [edist_dist] at h3
    exact (ENNReal.ofReal_lt_ofReal_iff ((ds_nonneg y z).trans_lt h)).1 h3
  · exact absurd h2 (not_lt.2 (ENNReal.ofReal_le_one.2 hr))

/-- The distance to the finite trace. -/
def di (z : ℂ) (y : Curve) : ℝ≥0∞ := Metric.infEDist z y.finiteTrace

theorem di_meas0 (z : ℂ) : Measurable (di z) := by
  refine measurable_of_Iio fun r => ?_
  have e : di z ⁻¹' Iio r = {y | (pt ⁻¹' y.trace ∩ {x | edist z x < r}).Nonempty} := by
    ext y
    show Metric.infEDist z y.finiteTrace < r ↔ _
    rw [Metric.infEDist_lt_iff]
    rfl
  rw [e]
  exact hit_open N78_Mct.setRec_trace (isOpen_lt (continuous_const.edist continuous_id) continuous_const)

theorem di_cont (y : Curve) : Continuous fun z => di z y := Metric.continuous_infEDist

theorem di_meas : Measurable (Function.uncurry di) :=
  measurable_uncurry_of_continuous_of_measurable di_cont di_meas0

theorem ds_meas : Measurable fun p : Curve × ℂ => ds p.1 p.2 := by
  have h1 : Measurable fun p : Curve × ℂ => Function.uncurry di p.swap := di_meas.comp measurable_swap
  have h3 : Measurable fun p : Curve × ℂ => min (Function.uncurry di p.swap) 1 := h1.min measurable_const
  exact ENNReal.measurable_toReal.comp h3

theorem wt_meas (c : ℝ) : Measurable fun p : Curve × ℂ => wt c p.1 p.2 := by
  have h := ds_meas
  have h1 : Measurable fun p : Curve × ℂ => |p.2.im| := (Complex.measurable_im.comp measurable_snd).abs
  exact measurable_const.add (measurable_const.mul (Real.measurable_log.comp (measurable_const.add
    (((measurable_const.mul h1).add measurable_const).div (h.div_const 2)))))

theorem wt_one {c : ℝ} (hc : 0 ≤ c) (y : Curve) (z : ℂ) : 1 ≤ wt c y z := by
  have h : 0 ≤ (2 * |z.im| + 1) / (ds y z / 2) := div_nonneg (by positivity) (div_nonneg (ds_nonneg y z) zero_le_two)
  have h1 : 0 ≤ c * Real.log (1 + (2 * |z.im| + 1) / (ds y z / 2)) := mul_nonneg hc (Real.log_nonneg (by linarith))
  unfold wt; linarith

/-- **The loss of variance is at most the weight.** -/
theorem var_wt : ∃ c, 0 < c ∧ ∀ {S : Set ℂ}, IsClosed S → ∀ {y : Curve} {p : ℂ} {ε : ℝ} (hε : 0 < ε), ε ≤ 1 →
    ∀ h : Metric.closedBall p ε ⊆ H, 0 < ds y p →
      gc (H \ S) (bt ε p hε h) (bt ε p hε h) - gc (H \ (S ∪ y.finiteTrace)) (bt ε p hε h) (bt ε p hε h) ≤ wt c y p := by
  obtain ⟨c, hc, h⟩ := var_bump
  refine ⟨c, hc, fun {S} hS {y p ε} hε h1 hb hd => ?_⟩
  have hp : 0 < p.im := hb (Metric.mem_closedBall_self hε.le)
  have hy : IsClosed y.finiteTrace := pre_closed N78_Mct.setRec_trace y
  have h2 : gc (H \ S) (bt ε p hε hb) (bt ε p hε hb) ≤ gc (H \ (S ∪ y.finiteTrace)) (bt ε p hε hb) (bt ε p hε hb) +
      c * Real.log (1 + (2 * p.im + 1) / (ds y p / 2)) := h (QuantumZipper.isOpen_H.sdiff hS) sdiff_subset (QuantumZipper.isOpen_H.sdiff (hS.union hy))
    (sdiff_subset_sdiff_right subset_union_left) hε h1 hb hd fun x hx => ds_dist (by
      by_contra h3
      exact hx.2 ⟨hx.1.1, fun h4 => h4.elim hx.1.2 h3⟩)
  unfold wt
  rw [abs_of_pos hp]
  linarith

/-! ### The weight is integrable -/

theorem wt_dy {c M : ℝ} (hc : 0 ≤ c) {y : Curve} {z : ℂ} (hz : |z.im| ≤ M) {m : ℕ} (hd : (1 / 2 : ℝ) ^ (m + 1) ≤ ds y z) :
    wt c y z ≤ (1 + c * (Real.log (1 + (4 * M + 2) * 2) + 1)) * ((m : ℝ) + 1) := by
  have hM : 0 ≤ M := (abs_nonneg _).trans hz
  have h0 : (0 : ℝ) < (1 / 2) ^ (m + 1) := by positivity
  have h2 : (1 : ℝ) ≤ 2 ^ m := one_le_pow₀ one_le_two
  have h1 : (2 * |z.im| + 1) / (ds y z / 2) ≤ (4 * M + 2) * 2 * 2 ^ m := by
    calc (2 * |z.im| + 1) / (ds y z / 2) ≤ (2 * M + 1) / ((1 / 2) ^ (m + 1) / 2) := by gcongr
      _ = (4 * M + 2) * 2 * 2 ^ m := by
        rw [one_div, inv_pow, pow_succ]; field_simp; ring
  have h3 : Real.log (1 + (2 * |z.im| + 1) / (ds y z / 2)) ≤ Real.log (1 + (4 * M + 2) * 2) + m := by
    have h4 : 0 ≤ (2 * |z.im| + 1) / (ds y z / 2) := div_nonneg (by positivity) (div_nonneg (ds_nonneg y z) zero_le_two)
    calc Real.log (1 + (2 * |z.im| + 1) / (ds y z / 2)) ≤ Real.log ((1 + (4 * M + 2) * 2) * 2 ^ m) :=
          Real.log_le_log (by linarith) (by nlinarith)
      _ = Real.log (1 + (4 * M + 2) * 2) + m * Real.log 2 := by
          rw [Real.log_mul (by positivity) (by positivity), Real.log_pow]
      _ ≤ _ := by
          have h5 : Real.log 2 ≤ 1 := by linarith [Real.log_two_lt_d9]
          nlinarith [(Nat.cast_nonneg m : (0 : ℝ) ≤ m)]
  have h6 : 0 ≤ Real.log (1 + (4 * M + 2) * 2) := Real.log_nonneg (by nlinarith)
  have h7 : (0 : ℝ) ≤ m := Nat.cast_nonneg m
  unfold wt
  have h8 := mul_le_mul_of_nonneg_left h3 hc
  have h9 : 0 ≤ c * Real.log (1 + (4 * M + 2) * 2) * m := by positivity
  nlinarith

/-- The points at distance less than `2⁻ᵐ`. -/
def nr (y : Curve) (m : ℕ) : Set ℂ := {z | ds y z < (1 / 2) ^ m}

theorem nr_meas (y : Curve) (m : ℕ) : MeasurableSet (nr y m) := by
  have h0 : Measurable (Function.uncurry ds) := ds_meas
  have h : Measurable (ds y) := h0.of_uncurry_left
  exact measurableSet_lt h measurable_const

/-- The constant of the weight on a strip. -/
def wa (c M : ℝ) : ℝ := 1 + c * (Real.log (1 + (4 * M + 2) * 2) + 1)

theorem wt_pt {c M : ℝ} (hc : 0 ≤ c) {y : Curve} {z : ℂ} (hz : |z.im| ≤ M) :
    ENNReal.ofReal (wt c y z ^ 4) ≤ ENNReal.ofReal (wa c M ^ 4 + 1) +
      ∑' m : ℕ, (nr y m).indicator (fun _ => ENNReal.ofReal (wa c M ^ 4 * ((m : ℝ) + 1) ^ 4)) z := by
  have wd : ∀ {m : ℕ}, (1 / 2 : ℝ) ^ (m + 1) ≤ ds y z → wt c y z ≤ wa c M * ((m : ℝ) + 1) := fun h => wt_dy hc hz h
  have hw := wt_one hc y z
  rcases (ds_nonneg y z).eq_or_lt with h0 | h0
  · refine le_add_right (ENNReal.ofReal_le_ofReal ?_)
    have : wt c y z = 1 := by unfold wt; rw [← h0]; simp
    rw [this]; nlinarith [sq_nonneg (wa c M ^ 2)]
  · rcases (ds_le y z).eq_or_lt with h2 | h2
    · have h3 := wd (m := 0) (by rw [h2]; norm_num)
      refine le_add_right (ENNReal.ofReal_le_ofReal ?_)
      have h4 : wt c y z ≤ wa c M := by simpa using h3
      linarith [pow_le_pow_left₀ (zero_le_one.trans hw) h4 4]
    · obtain ⟨m, h3, h4⟩ := exists_nat_pow_near_of_lt_one h0 h2.le (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num)
      have h5 := wd (m := m) h3.le
      rcases h4.eq_or_lt with h6 | h6
      · rcases m with _ | m
        · rw [h6] at h2; norm_num at h2
        have h5 := wd (m := m) h6.ge
        refine le_add_left (le_trans ?_ (ENNReal.le_tsum m))
        rw [indicator_of_mem (show z ∈ nr y m by
          show ds y z < _; rw [h6]; exact pow_lt_pow_right_of_lt_one₀ (by norm_num) (by norm_num) (Nat.lt_succ_self m)), ← mul_pow]
        exact ENNReal.ofReal_le_ofReal (pow_le_pow_left₀ (zero_le_one.trans hw) h5 4)
      · refine le_add_left (le_trans ?_ (ENNReal.le_tsum m))
        rw [indicator_of_mem (show z ∈ nr y m from h6), ← mul_pow]
        exact ENNReal.ofReal_le_ofReal (pow_le_pow_left₀ (zero_le_one.trans hw) h5 4)

theorem sum_geo {q : ℝ} (hq : 0 < q) (hq1 : q < 1) : Summable fun m : ℕ => ((m : ℝ) + 1) ^ 4 * (q ^ 2) ^ m := by
  have h4 : ‖q ^ 2‖ < 1 := by rw [Real.norm_of_nonneg (by positivity)]; exact pow_lt_one₀ hq.le hq1 two_ne_zero
  have h1 : Summable fun m : ℕ => (m : ℝ) ^ 4 * (q ^ 2) ^ m := summable_pow_mul_geometric_of_norm_lt_one 4 h4
  have h5 : Summable fun m : ℕ => ((m + 1 : ℕ) : ℝ) ^ 4 * (q ^ 2) ^ (m + 1) := (summable_nat_add_iff 1).2 h1
  have h6 : (q ^ 2 : ℝ) ≠ 0 := by positivity
  refine (h5.mul_left (q ^ 2)⁻¹).congr fun m => ?_
  rw [pow_succ (q ^ 2) m, Nat.cast_add, Nat.cast_one]
  field_simp

theorem wt_int {c : ℝ} (hc : 0 ≤ c) {y : Curve} (hy : ThinIn y.finiteTrace) {K : Set ℂ} (hK : IsCompact K) (hKH : K ⊆ H) :
    ∫⁻ z in K, ENNReal.ofReal (wt c y z ^ 4) < ⊤ := by
  obtain ⟨M, hM⟩ : ∃ M : ℝ, ∀ z ∈ K, |z.im| ≤ M := by
    obtain ⟨M, h⟩ := hK.isBounded.exists_norm_le
    exact ⟨M, fun z hz => (Complex.abs_im_le_norm z).trans (h z hz)⟩
  obtain ⟨D, q, hq, hq1, hD⟩ := thin_geomS hy hK hKH one_pos le_rfl
  set a := wa c M with ha
  have h1 : ∀ z ∈ K, _ := fun z hz => wt_pt hc (y := y) (hM z hz)
  refine (setLIntegral_mono' hK.measurableSet h1).trans_lt ?_
  rw [lintegral_add_left measurable_const, lintegral_tsum fun m => (measurable_const.indicator (nr_meas y m)).aemeasurable]
  refine ENNReal.add_lt_top.2 ⟨by rw [setLIntegral_const]; exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top hK.measure_lt_top, ?_⟩
  have h2 : ∀ m : ℕ, ∫⁻ z in K, (nr y m).indicator (fun _ => ENNReal.ofReal (a ^ 4 * ((m : ℝ) + 1) ^ 4)) z ≤
      ENNReal.ofReal (a ^ 4 * |D| * (((m : ℝ) + 1) ^ 4 * (q ^ 2) ^ m)) := fun m => by
    rw [lintegral_indicator_const (nr_meas y m), Measure.restrict_apply (nr_meas y m)]
    have h3 : volume (nr y m ∩ K) ≤ ENNReal.ofReal (|D| * (q ^ 2) ^ m) := by
      refine (measure_mono ?_).trans ((hD m).trans (ENNReal.ofReal_le_ofReal ?_))
      · rintro z ⟨hz, hzK⟩
        obtain ⟨x, hx, h4⟩ := ds_near (pow_le_one₀ (by norm_num) (by norm_num)) hz
        exact ⟨hzK, x, hx, by rw [← one_div_pow]; exact h4.le⟩
      · rw [show (q ^ 2) ^ m = q ^ m * q ^ m by ring]
        exact mul_le_mul_of_nonneg_right (le_abs_self D) (by positivity)
    calc _ ≤ ENNReal.ofReal (a ^ 4 * ((m : ℝ) + 1) ^ 4) * ENNReal.ofReal (|D| * (q ^ 2) ^ m) := by gcongr
      _ = _ := by rw [← ENNReal.ofReal_mul (by positivity)]; congr 1; ring
  refine (ENNReal.tsum_le_tsum h2).trans_lt ?_
  have h3 := sum_geo hq hq1
  have h6 := (h3.mul_left (a ^ 4 * |D|))
  rw [← ENNReal.ofReal_tsum_of_nonneg (fun m => by positivity) h6]
  exact ENNReal.ofReal_lt_top

/-! ### Almost every point is off the trace -/

theorem thin_null {y : Curve} (hy : ThinIn y.finiteTrace) : ∀ᵐ z ∂volume.restrict H, 0 < ds y z := by
  have h1 : ∀ n, volume ((KK n : Set ℂ) ∩ {z | ds y z = 0}) = 0 := fun n => by
    obtain ⟨D, q, hq, hq1, hD⟩ := thin_geomS hy (KK n).isCompact (KK_sub n) one_pos le_rfl
    have h2 : Tendsto (fun m : ℕ => ENNReal.ofReal (D * (q ^ m * q ^ m))) atTop (𝓝 0) := by
      have h3 := tendsto_pow_atTop_nhds_zero_of_lt_one hq.le hq1
      have h4 := ENNReal.tendsto_ofReal ((h3.mul h3).const_mul D)
      simpa using h4
    refine le_antisymm (ge_of_tendsto' h2 fun m => (measure_mono ?_).trans (hD m)) bot_le
    rintro z ⟨hz, h3⟩
    have h5 : (0 : ℝ) < 1 / 2 ^ m := by positivity
    obtain ⟨x, hx, h4⟩ := ds_near (z := z) (y := y) (by rw [← one_div_pow]; exact pow_le_one₀ (by norm_num) (by norm_num)) ((show ds y z = 0 from h3) ▸ h5)
    exact ⟨hz, x, hx, h4.le⟩
  have h2 : H ⊆ ⋃ n, (KK n : Set ℂ) := fun z hz => by
    have h3 : 0 < z.im := hz
    obtain ⟨n, hn⟩ := exists_nat_ge (max ‖z‖ (1 / z.im))
    refine mem_iUnion.2 ⟨n, ?_, ?_⟩
    · rw [mem_closedBall_zero_iff]; linarith [le_max_left ‖z‖ (1 / z.im)]
    · show 1 / (2 * ((n : ℝ) + 1)) ≤ z.im
      have h4 := (div_le_iff₀ h3).1 ((le_max_right ‖z‖ (1 / z.im)).trans hn)
      rw [div_le_iff₀ (by positivity)]
      nlinarith
  refine (ae_restrict_iff' QuantumZipper.isOpen_H.measurableSet).2 ?_
  refine measure_mono_null (fun z hz => ?_) (measure_iUnion_null h1)
  simp only [mem_compl_iff, mem_ofPred_eq, Classical.not_imp, not_lt] at hz
  obtain ⟨n, hn⟩ := mem_iUnion.1 (h2 hz.1)
  exact mem_iUnion.2 ⟨n, hn, le_antisymm hz.2 (ds_nonneg y z)⟩

theorem thin_ae {P : Measure HField} [SFinite P] {Y : HField → Curve} (hY : Measurable Y) (h : ∀ᵐ ω ∂P, ThinIn (Y ω).finiteTrace) :
    ∀ᵐ z ∂volume.restrict H, ∀ᵐ ω ∂P, 0 < ds (Y ω) z := by
  have h1 : MeasurableSet {x : HField × ℂ | 0 < ds (Y x.1) x.2} :=
    (ds_meas.comp ((hY.comp measurable_fst).prodMk measurable_snd)) measurableSet_Ioi
  exact (Measure.ae_ae_comm h1).1 (h.mono fun ω h2 => thin_null h2)

end IGBlueprint.Lib.N78_Mli
