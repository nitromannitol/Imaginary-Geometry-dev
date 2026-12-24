import IGBlueprint.Lib.N78_MctPts
import IGBlueprint.Lib.N78_McoGen
import IGBlueprint.Lib.N78_MstStp
import IGBlueprint.Lib.N78_Thn

/-!
# Node 78.1, `AreaStep` in the almost sure form

`log_of_thin`: near a thin closed set every power of the logarithm of the distance is integrable. `areaAs`: almost surely, for every compact set of the
half-plane and every power, the logarithm of the distance to the boundary line is integrable. Nothing is said about the expectation.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped NNReal ENNReal Real

namespace IGBlueprint.Lib.N78_Mth

open IGBlueprint IGBlueprint.E3 IGBlueprint.Lib
open IGBlueprint.Lib.N78_Mco (nearSet ThinIn)
open IGBlueprint.Lib.N78_Mct (logGap)

/-- A power of the logarithm, over the dyadic shells. -/
theorem logGap_le (d : ℝ) (n : ℕ) : logGap d ^ n ≤ 1 + ∑' k : ℕ, (Iic ((1 / 2 : ℝ) ^ k)).indicator (fun _ => ENNReal.ofReal (((k : ℝ) + 1) ^ n)) d := by
  rcases le_or_gt d 0 with h | h
  · have h1 : (∑' k : ℕ, (Iic ((1 / 2 : ℝ) ^ k)).indicator (fun _ => ENNReal.ofReal (((k : ℝ) + 1) ^ n)) d) = ⊤ := by
      refine top_unique ?_
      rw [← ENNReal.tsum_const_eq_top_of_ne_zero (α := ℕ) one_ne_zero]
      refine ENNReal.tsum_le_tsum fun k => ?_
      rw [indicator_of_mem (mem_Iic.2 (h.trans (by positivity)))]
      rw [← ENNReal.ofReal_one]
      exact ENNReal.ofReal_le_ofReal (one_le_pow₀ (by linarith [k.cast_nonneg (α := ℝ)]))
    rw [h1, add_top]
    exact le_top
  · unfold logGap
    rw [ite_eq_right (not_le.2 h)]
    rcases le_or_gt 1 d with h1 | h1
    · rw [ENNReal.ofReal_of_nonpos (by linarith [Real.log_nonneg h1])]
      exact (pow_le_one' zero_le_one n).trans le_self_add
    · obtain ⟨k, hk1, hk2⟩ := exists_nat_pow_near_of_lt_one h h1.le (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num)
      refine le_trans ?_ (le_trans (ENNReal.le_tsum k) le_add_self)
      rw [indicator_of_mem (mem_Iic.2 hk2), ENNReal.ofReal_pow (by positivity)]
      refine pow_le_pow_left' (ENNReal.ofReal_le_ofReal ?_) n
      have h2 := Real.log_le_log (by positivity) hk1.le
      rw [Real.log_pow, one_div, Real.log_inv] at h2
      push_cast at h2
      have h3 : Real.log 2 ≤ 1 := by linarith [Real.log_two_lt_d9]
      nlinarith [k.cast_nonneg (α := ℝ)]

theorem summable_shift' (n : ℕ) {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1) : Summable fun k : ℕ => ((k : ℝ) + 1) ^ n * r ^ k := by
  have h0 : ‖r‖ < 1 := by rwa [Real.norm_of_nonneg hr0.le]
  have h1 : Summable fun k : ℕ => (((k + 1 : ℕ) : ℝ) ^ n * r ^ (k + 1)) :=
    (summable_nat_add_iff (f := fun k : ℕ => ((k : ℝ) ^ n * r ^ k)) 1).2 (summable_pow_mul_geometric_of_norm_lt_one n h0)
  have h2 := h1.mul_left r⁻¹
  have h3 : (fun k : ℕ => r⁻¹ * (((k + 1 : ℕ) : ℝ) ^ n * r ^ (k + 1))) = fun k : ℕ => ((k : ℝ) + 1) ^ n * r ^ k := by
    funext k
    rw [pow_succ, Nat.cast_succ, mul_left_comm, mul_comm (r ^ k) r, inv_mul_cancel_left₀ hr0.ne']
  rwa [h3] at h2

theorem summable_shift (n : ℕ) {α : ℝ} (hα : 0 < α) : Summable fun k : ℕ => ((k : ℝ) + 1) ^ n * ((1 / 2 : ℝ) ^ α) ^ k :=
  summable_shift' n (Real.rpow_pos_of_pos (by norm_num) _) (Real.rpow_lt_one (by norm_num) (by norm_num) hα)

/-- **Near a thin closed set every power of the logarithm of the distance is integrable.** -/
theorem log_of_thin {A K : Set ℂ} (hA : IsClosed A) (hAn : A.Nonempty) (hK : IsCompact K)
    (h : ∃ α C : ℝ, 0 < α ∧ ∀ ε ∈ Ioc (0 : ℝ) 1, volume (nearSet K A ε) ≤ ENNReal.ofReal (C * ε ^ α)) (n : ℕ) :
    ∫⁻ z in K, logGap (infDist z A) ^ n < ⊤ := by
  obtain ⟨α, C, hα, hC⟩ := h
  have hd : Continuous fun z => infDist z A := continuous_infDist_pt A
  have hm : ∀ k : ℕ, MeasurableSet {z | infDist z A ≤ (1 / 2 : ℝ) ^ k} := fun k => (isClosed_le hd continuous_const).measurableSet
  have hi : ∀ (k : ℕ) (z : ℂ), (Iic ((1 / 2 : ℝ) ^ k)).indicator (fun _ => ENNReal.ofReal (((k : ℝ) + 1) ^ n)) (infDist z A) =
      {z | infDist z A ≤ (1 / 2 : ℝ) ^ k}.indicator (fun _ => ENNReal.ofReal (((k : ℝ) + 1) ^ n)) z := fun k z => rfl
  refine (lintegral_mono fun z => logGap_le (infDist z A) n).trans_lt ?_
  rw [lintegral_add_left measurable_const, lintegral_const, one_mul, Measure.restrict_apply_univ]
  refine ENNReal.add_lt_top.2 ⟨hK.measure_lt_top, ?_⟩
  simp only [hi]
  rw [lintegral_tsum fun k => ((measurable_const).indicator (hm k)).aemeasurable]
  have hr0 : (0 : ℝ) ≤ (1 / 2 : ℝ) ^ α := by positivity
  have hs : Summable fun k : ℕ => |C| * (((k : ℝ) + 1) ^ n * ((1 / 2 : ℝ) ^ α) ^ k) := (summable_shift n hα).mul_left _
  have hfin : ∑' k : ℕ, ENNReal.ofReal (|C| * (((k : ℝ) + 1) ^ n * ((1 / 2 : ℝ) ^ α) ^ k)) < ⊤ := by
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun k => by positivity) hs]
    exact ENNReal.ofReal_lt_top
  refine lt_of_le_of_lt (ENNReal.tsum_le_tsum fun k => ?_) hfin
  rw [lintegral_indicator (hm k), Measure.restrict_restrict (hm k), setLIntegral_const]
  have h1 : {z | infDist z A ≤ (1 / 2 : ℝ) ^ k} ∩ K ⊆ nearSet K A ((1 / 2 : ℝ) ^ k) := by
    rintro z ⟨hz, hzK⟩
    obtain ⟨y, hy, hyd⟩ := hA.exists_infDist_eq_dist hAn z
    exact ⟨hzK, y, hy, hyd ▸ hz⟩
  refine (mul_le_mul_right ((measure_mono h1).trans (hC _ ⟨by positivity, pow_le_one₀ (by norm_num) (by norm_num)⟩)) _).trans ?_
  rw [← ENNReal.ofReal_mul (by positivity)]
  refine ENNReal.ofReal_le_ofReal ?_
  have e : ((1 / 2 : ℝ) ^ k) ^ α = ((1 / 2 : ℝ) ^ α) ^ k := by
    rw [← Real.rpow_natCast, ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num), ← Real.rpow_mul (by norm_num), mul_comm]
  rw [e]
  have h2 : 0 ≤ ((k : ℝ) + 1) ^ n * ((1 / 2 : ℝ) ^ α) ^ k := by positivity
  nlinarith [le_abs_self C]

/-- The compact sets which exhaust the half-plane. -/
def Kn (n : ℕ) : Set ℂ := closedBall 0 n ∩ {z | 1 / ((n : ℝ) + 1) ≤ z.im}

theorem Kn_compact (n : ℕ) : IsCompact (Kn n) :=
  (isCompact_closedBall _ _).inter_right (isClosed_le continuous_const Complex.continuous_im)

theorem Kn_sub (n : ℕ) : Kn n ⊆ H := fun z hz => lt_of_lt_of_le (show (0 : ℝ) < 1 / ((n : ℝ) + 1) by positivity) hz.2

theorem exists_Kn {O : Set ℂ} (hO : IsCompact O) (hOH : O ⊆ H) : ∃ n, O ⊆ Kn n := by
  rcases O.eq_empty_or_nonempty with rfl | hne
  · exact ⟨0, empty_subset _⟩
  obtain ⟨z₀, hz₀, hmin⟩ := hO.exists_isMinOn hne Complex.continuous_im.continuousOn
  obtain ⟨R, hR⟩ := hO.isBounded.subset_closedBall 0
  obtain ⟨m, hm⟩ := exists_nat_one_div_lt (show (0 : ℝ) < z₀.im from hOH hz₀)
  obtain ⟨n, hn⟩ := exists_nat_ge R
  refine ⟨max m n, fun z hz => ⟨closedBall_subset_closedBall (hn.trans (by exact_mod_cast le_max_right m n)) (hR hz), ?_⟩⟩
  have h1 : (1 : ℝ) / (((max m n : ℕ) : ℝ) + 1) ≤ 1 / ((m : ℝ) + 1) :=
    one_div_le_one_div_of_le (by positivity) (by exact_mod_cast Nat.succ_le_succ (le_max_left m n))
  exact h1.trans (hm.le.trans (hmin hz))

/-- **`AreaStep` almost surely, for every power**, for each word which is ready. -/
theorem area_word {q : ℝ} (hq : flowing q) {w : Word} (hw : w.ordered) (hr : w.ready) :
    ∀ᵐ h ∂w.field q, ∀ O ⊆ H, IsCompact O → ∀ n : ℕ, ∫⁻ z in O, logGap (infDist z (graphPath q w h).finiteTrace) ^ n < ⊤ := by
  have hG := N47_3Fin.graph_spec hq.1 hw
  have he := N78_Mst.paired_eq hq.1 hw hG
  have hm : Measurable fun h : HField => (graphPath q w h, h) := hG.1.prodMk measurable_id
  have h1 : ∀ᵐ h ∂w.field q, ∀ n : ℕ, ∃ α C : ℝ, 0 < α ∧ ∀ ε ∈ Ioc (0 : ℝ) 1, volume (nearTrace (Kn n) (graphPath q w h) ε) ≤ ENNReal.ofReal (C * ε ^ α) := by
    refine ae_all_iff.2 fun n => ?_
    have h2 := ae_of_ae_map measurable_fst.aemeasurable (N78_Thn.thinTraceStep q hq.1 hq.2 w hw hr (Kn n) (Kn_compact n) (Kn_sub n))
    rw [he] at h2
    exact ae_of_ae_map hm.aemeasurable h2
  have h3 : ∀ᵐ h ∂w.field q, (graphPath q w h).start = pt 0 := by
    have h2 := N37_3.ae_paired_geom hq.1 hw
    rw [he] at h2
    exact (ae_of_ae_map hm.aemeasurable h2).mono fun _ h => h.1
  filter_upwards [h1, h3] with h a b O hOH hO n
  obtain ⟨m, hm⟩ := exists_Kn hO hOH
  refine lt_of_le_of_lt (lintegral_mono_set hm) (log_of_thin (ChartChoice.isClosed_finiteTrace _) ⟨0, ?_⟩ (Kn_compact m) (a m) n)
  show pt 0 ∈ (graphPath q w h).trace
  rw [← b]
  exact ⟨0, ⟨le_rfl, zero_le_one⟩, rfl⟩

/-- **`AreaStep` in the almost sure form**, for the two moving words. -/
theorem areaAs (p : PairParameters) (hp : p.good) (j : Bool) :
    ∀ᵐ h ∂(movingWord p j).field p.q, ∀ O ⊆ H, IsCompact O →
      ∀ n : ℕ, ∫⁻ z in O, logGap (infDist z (graphPath p.q (movingWord p j) h).finiteTrace) ^ n < ⊤ :=
  area_word hp.1 (N78_Msp.moving_ordered p j) (N78_Mst.moving_ready p hp j)

end IGBlueprint.Lib.N78_Mth
