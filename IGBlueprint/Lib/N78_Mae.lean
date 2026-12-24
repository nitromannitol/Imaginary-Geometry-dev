import IGBlueprint.Lib.N78_MotGeo
import IGBlueprint.Lib.N78_MthLog

/-!
# Node 78.1: **`AreaStep`**

The logarithm of the distance to the boundary line is integrable on compact sets of the half-plane, also in the mean. By `N78_Mot.chordal_point` the line comes
within `2 ^ (-k)` of a point of the compact set with probability at most a constant times `2 ^ (-a k)`; the sum over the dyadic shells (`N78_Mth.logGap_le`)
is finite.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped NNReal ENNReal Real

namespace IGBlueprint.Lib.N78_Mae

open IGBlueprint IGBlueprint.E3 IGBlueprint.Lib
open IGBlueprint.Lib.N78_Mct (logGap LogArea AreaStep)
open IGBlueprint.Lib.N78_Mot (Near measurable_near)

/-- The graph of the boundary line carries the field to the law `chordal`. -/
theorem graph_law {k : ℝ} (hk : 0 < k) {w : Word} (hw : w.ordered) : (w.field k).map (graphPath k w) = chordal k w := by
  have h1 := N47_3Fin.graph_spec hk hw
  rw [← N4_1.paired_snd' hk hw, ← N15_6.paired_fst hk hw, Measure.map_map h1.1 measurable_snd]
  exact Measure.map_congr h1.2

/-- The points of the shell `k`, in all variables. -/
def Sh (k : ℕ) : Set (Curve × ℂ) := {p | Near p.1 p.2 ((1 / 2 : ℝ) ^ k)}

theorem measurableSet_sh (k : ℕ) : MeasurableSet (Sh k) :=
  (measurable_fst.prodMk (measurable_snd.prodMk measurable_const) : Measurable fun p : Curve × ℂ => (p.1, p.2, (1 / 2 : ℝ) ^ k)) measurable_near

/-- The logarithm of the distance, over the shells. -/
theorem gap_le {c : Curve} (hc : c.finiteTrace.Nonempty) (z : ℂ) :
    logGap (infDist z c.finiteTrace) ≤ 1 + ∑' k : ℕ, (Sh k).indicator (fun _ => ENNReal.ofReal ((k : ℝ) + 1)) (c, z) := by
  have h := N78_Mth.logGap_le (infDist z c.finiteTrace) 1
  simp only [pow_one] at h
  refine h.trans (add_le_add le_rfl (ENNReal.tsum_le_tsum fun k => ?_))
  by_cases hk : infDist z c.finiteTrace ≤ (1 / 2 : ℝ) ^ k
  · obtain ⟨y, hy, hd⟩ := (ChartChoice.isClosed_finiteTrace c).exists_infDist_eq_dist hc z
    have h1 : (c, z) ∈ Sh k := ⟨y, hy, hd ▸ hk⟩
    rw [indicator_of_mem (mem_Iic.2 hk), indicator_of_mem h1]
  · rw [indicator_of_notMem (show infDist z c.finiteTrace ∉ Iic ((1 / 2 : ℝ) ^ k) from fun h => hk h)]; exact zero_le

/-- **The mean of the logarithm of the distance is finite**, for a law with the one-point estimate. -/
theorem area_of_point {μ : Measure Curve} [IsProbabilityMeasure μ] {a C : ℝ} (ha : 0 < a) (hC : 0 ≤ C)
    (hone : ∀ u : ℂ, 0 < u.im → ∀ δ : ℝ, 0 < δ → μ {c | Near c u (δ * u.im)} ≤ ENNReal.ofReal (C * δ ^ a)) {O : Set ℂ} (hOH : O ⊆ H) (hO : IsCompact O) :
    ∫⁻ c, (∫⁻ z in O, (1 + ∑' k : ℕ, (Sh k).indicator (fun _ => ENNReal.ofReal ((k : ℝ) + 1)) (c, z))) ∂μ < ⊤ := by
  obtain ⟨m, hm, hOm⟩ : ∃ m : ℝ, 0 < m ∧ ∀ z ∈ O, m ≤ z.im := by
    obtain ⟨n, hn⟩ := N78_Mth.exists_Kn hO hOH
    exact ⟨_, show (0 : ℝ) < 1 / ((n : ℝ) + 1) by positivity, fun z hz => (hn hz).2⟩
  have hf : IsFiniteMeasure (volume.restrict O) := ⟨by rw [Measure.restrict_apply_univ]; exact hO.measure_lt_top⟩
  have hi : ∀ k : ℕ, Measurable ((Sh k).indicator fun _ => ENNReal.ofReal ((k : ℝ) + 1)) := fun k => measurable_const.indicator (measurableSet_sh k)
  have hmeas : Measurable fun p : Curve × ℂ => 1 + ∑' k : ℕ, (Sh k).indicator (fun _ => ENNReal.ofReal ((k : ℝ) + 1)) p :=
    measurable_const.add (Measurable.tsum hi)
  rw [lintegral_lintegral_swap (f := fun c z => 1 + ∑' k : ℕ, (Sh k).indicator (fun _ => ENNReal.ofReal ((k : ℝ) + 1)) (c, z)) hmeas.aemeasurable]
  set r : ℝ := (1 / 2 : ℝ) ^ a
  have hs : Summable fun k : ℕ => C * (1 / m) ^ a * (((k : ℝ) + 1) ^ 1 * r ^ k) := (N78_Mth.summable_shift 1 ha).mul_left _
  have hr : ∀ k : ℕ, ((1 / 2 : ℝ) ^ k) ^ a = r ^ k := fun k => by
    rw [← Real.rpow_natCast, ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num), ← Real.rpow_mul (by norm_num), mul_comm]
  have hr0 : 0 ≤ r := by positivity
  have key : ∀ z ∈ O, ∫⁻ c, (1 + ∑' k : ℕ, (Sh k).indicator (fun _ => ENNReal.ofReal ((k : ℝ) + 1)) (c, z)) ∂μ ≤
      1 + ENNReal.ofReal (∑' k : ℕ, C * (1 / m) ^ a * (((k : ℝ) + 1) ^ 1 * r ^ k)) := fun z hz => by
    have hzi : 0 < z.im := hm.trans_le (hOm z hz)
    have hk : ∀ k : ℕ, Measurable fun c : Curve => (Sh k).indicator (fun _ => ENNReal.ofReal ((k : ℝ) + 1)) (c, z) := fun k =>
      (hi k).comp (measurable_id.prodMk measurable_const)
    rw [lintegral_add_left measurable_const, lintegral_const, measure_univ, mul_one, lintegral_tsum fun k => (hk k).aemeasurable,
      ENNReal.ofReal_tsum_of_nonneg (fun k => by positivity) hs]
    refine add_le_add le_rfl (ENNReal.tsum_le_tsum fun k => ?_)
    have e : (fun c : Curve => (Sh k).indicator (fun _ => ENNReal.ofReal ((k : ℝ) + 1)) (c, z)) =
        {c | Near c z ((1 / 2 : ℝ) ^ k)}.indicator fun _ => ENNReal.ofReal ((k : ℝ) + 1) := rfl
    have hS : MeasurableSet {c : Curve | Near c z ((1 / 2 : ℝ) ^ k)} := N78_Mot.measurable_near_at z _
    rw [e, lintegral_indicator_const hS]
    have h1 := hone z hzi ((1 / 2) ^ k / z.im) (by positivity)
    rw [div_mul_cancel₀ _ hzi.ne'] at h1
    refine (mul_le_mul_right h1 _).trans ?_
    rw [← ENNReal.ofReal_mul (by positivity)]
    refine ENNReal.ofReal_le_ofReal ?_
    have h2 : ((1 / 2 : ℝ) ^ k / z.im) ^ a ≤ (1 / m) ^ a * r ^ k := by
      rw [← hr, ← Real.mul_rpow (by positivity) (by positivity)]
      refine Real.rpow_le_rpow (by positivity) ?_ ha.le
      rw [div_eq_mul_one_div, mul_comm]
      exact mul_le_mul_of_nonneg_right (one_div_le_one_div_of_le hm (hOm z hz)) (by positivity)
    calc ((k : ℝ) + 1) * (C * ((1 / 2 : ℝ) ^ k / z.im) ^ a) ≤ ((k : ℝ) + 1) * (C * ((1 / m) ^ a * r ^ k)) := by gcongr
      _ = _ := by ring
  refine (setLIntegral_mono' hO.measurableSet key).trans_lt ?_
  rw [setLIntegral_const]
  exact ENNReal.mul_lt_top (ENNReal.add_lt_top.2 ⟨ENNReal.one_lt_top, ENNReal.ofReal_lt_top⟩) hO.measure_lt_top

/-- **The logarithm of the distance to the boundary line is integrable**, for every word which is ready. -/
theorem logArea_word {q : ℝ} (hq : flowing q) {w : Word} (hw : w.ordered) (hr : w.ready) : LogArea (w.field q) (graphPath q w) := by
  intro O hOH hO
  have hG := N47_3Fin.graph_spec hq.1 hw
  obtain ⟨a, C, ha, hC, hone⟩ := N78_Mot.chordal_point hq.1 hq.2 hr
  have hP : IsProbabilityMeasure (w.field q) := by
    rw [← N43_2Fin.law_stepsOf w]; exact N43_2Fin.isProb_law hq (N7_1H.stepsOf_valid q w)
  have hμ : IsProbabilityMeasure (chordal q w) := by
    rw [← graph_law hq.1 hw]; exact (Measure.isProbabilityMeasure_map_iff hG.1.aemeasurable).2 hP
  have h0 : ∀ᵐ h ∂w.field q, (graphPath q w h).start = pt 0 := by
    have h2 := N37_3.ae_paired_geom hq.1 hw
    rw [N78_Mst.paired_eq hq.1 hw hG] at h2
    exact (ae_of_ae_map (hG.1.prodMk measurable_id).aemeasurable h2).mono fun _ h => h.1
  have hA := area_of_point ha hC hone hOH hO
  have hm' : Measurable fun p : Curve × ℂ => 1 + ∑' k : ℕ, (Sh k).indicator (fun _ => ENNReal.ofReal ((k : ℝ) + 1)) p :=
    (Measurable.tsum (f := fun (k : ℕ) (p : Curve × ℂ) => (Sh k).indicator (fun _ => ENNReal.ofReal ((k : ℝ) + 1)) p)
      fun k => measurable_const.indicator (measurableSet_sh k)).const_add 1
  have hm : Measurable fun c : Curve => ∫⁻ z in O, (1 + ∑' k : ℕ, (Sh k).indicator (fun _ => ENNReal.ofReal ((k : ℝ) + 1)) (c, z)) :=
    hm'.lintegral_prod_right'
  rw [← graph_law hq.1 hw, lintegral_map hm hG.1] at hA
  refine lt_of_le_of_lt (lintegral_mono_ae ?_) hA
  filter_upwards [h0] with h h1
  refine lintegral_mono fun z => gap_le ⟨0, ?_⟩ z
  show pt 0 ∈ (graphPath q w h).trace
  rw [← h1]; exact ⟨0, ⟨le_rfl, zero_le_one⟩, rfl⟩

/-- **`AreaStep`.** -/
theorem areaStep : AreaStep := fun p hp j => logArea_word hp.1 (N78_Msp.moving_ordered p j) (N78_Mst.moving_ready p hp j)

end IGBlueprint.Lib.N78_Mae
