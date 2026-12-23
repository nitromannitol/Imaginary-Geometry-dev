import IGBlueprint.Lib.N78_MopOne
import IGBlueprint.Lib.N78_MotGeo
import IGBlueprint.Lib.N78_Mae
import IGBlueprint.Lib.N78_Mct
import IGBlueprint.Lib.N15_6

/-!
# Node 78.1, the uniform one-point estimate: the logarithm of the distance

`chordal_point'`: a boundary line passes within `δ Im u` of `u` with probability at most `C δ ^ a`, with the same `a` and `C` for all words with cumulative
weights at most `M`. `flowLine_one_point`: the statement of the other group for the second moment of the change of the mean along a flow line, in its words.
-/

set_option autoImplicit false
noncomputable section

namespace IGBlueprint.Lib.N78_Mop

open MeasureTheory ProbabilityTheory Set Filter Topology Metric InteractingSLE InteractingSLE.Ito QuantumZipper QuantumZipper.FwdClock
open scoped Real NNReal ENNReal
open IGBlueprint.Lib.N78_Mot
open IGBlueprint.Lib.N78_Mct (logGap logGap_anti trace_through)

/-- **The one-point estimate for a boundary line, uniform over the words.** -/
theorem chordal_point' {k : ℝ} (hk : 0 < k) (hk4 : k < 4) {M : ℝ} (hM : 0 ≤ M) : ∃ a C : ℝ, 0 < a ∧ 0 ≤ C ∧
    ∀ w : Word, w.ready → (∀ s r, |w.cum s r| ≤ M) → ∀ u : ℂ, 0 < u.im → ∀ δ : ℝ, 0 < δ → chordal k w {c | Near c u (δ * u.im)} ≤ ENNReal.ofReal (C * δ ^ a) := by
  set a := ex k M
  have ha : 0 < a := ex_pos hk hk4 hM
  have hc := CA.Koebe.koebeCovConst_pos
  have ht : 0 < Tp M := Tp_pos hM
  set A := Tp M * (2 / CA.Koebe.koebeCovConst) ^ a
  have hA : 0 ≤ A := by positivity
  refine ⟨a, A + 2 ^ a, ha, by positivity, fun w hr hcum u hu δ hδ => ?_⟩
  obtain ⟨e, X, hR, hX⟩ : IsStageLaw k w (stageLaw k w) := Classical.epsilon_spec (StageLaw.exists_isStageLaw hk hr.1)
  have hp : AEMeasurable Stage.path (e.law.map X) := by rw [hX.2]; exact PathMeasurable.aemeasurable_path hk hr.1
  have hlaw : chordal k w = e.law.map (Stage.path ∘ X) := by
    rw [chordal, ← AEMeasurable.map_map_of_aemeasurable hp hX.1, hX.2]
  obtain ⟨-, ⟨F, B, hP, hE⟩, hfg⟩ := hR
  have : IsProbabilityMeasure e.law := hP
  rw [hlaw, Measure.map_apply_of_aemeasurable (hp.comp_aemeasurable hX.1) (measurable_near_at u _)]
  rcases le_or_gt δ (1 / 2) with h2 | h2
  · refine le_trans (measure_mono_ae ?_) ((one_point' hk hk4 hE hM hr.1 (fun r => hcum .left r) (fun r => hcum .right r) hr.2 hu (δ := 2 / CA.Koebe.koebeCovConst * δ) (by positivity)).trans
      (ENNReal.ofReal_le_ofReal ?_))
    · filter_upwards [hfg, hE.2.2.2.2] with ω h1 h3 ⟨y, hy, hd⟩
      obtain ⟨t, ht, rfl⟩ := (N72_7Fin.Fpl.mem_trace_iff h1.2).1 hy
      have hδu : 0 < δ * u.im := mul_pos hδ hu
      obtain ⟨s, h4, h5, h6⟩ := small_lcr h1.1.1 h3.1 h1.2 hu (r := 2 * δ * u.im) (by nlinarith) ht (by linarith)
      refine ⟨s, h4, h5, h6.trans (le_of_eq ?_)⟩
      congr 1; ring
    · rw [Real.mul_rpow (by positivity) hδ.le, add_mul, ← mul_assoc]
      exact le_add_of_nonneg_right (by positivity)
  · refine prob_le_one.trans ?_
    rw [← ENNReal.ofReal_one]
    refine ENNReal.ofReal_le_ofReal ?_
    have h3 : 1 ≤ (2 * δ) ^ a := Real.one_le_rpow (by linarith) ha.le
    rw [Real.mul_rpow (by norm_num) hδ.le] at h3
    rw [add_mul]
    exact h3.trans (le_add_of_nonneg_left (by positivity))

/-- The logarithm for the stopped line, over the shells of the whole line. -/
theorem log_le {u : ℂ} (hu : 0 < u.im) (c : Curve) (S : Set Sph) :
    ENNReal.ofReal (Real.log (u.im / infDist u (pt ⁻¹' (c.through S).trace))) ≤
      1 + ∑' k : ℕ, {c | Near c u ((1 / 2 : ℝ) ^ k * u.im)}.indicator (fun _ => ENNReal.ofReal ((k : ℝ) + 1)) c := by
  rcases (infDist_nonneg (x := u) (s := pt ⁻¹' (c.through S).trace)).eq_or_lt with h | h
  · rw [← h, div_zero, Real.log_zero, ENNReal.ofReal_zero]; exact zero_le
  have hne : (pt ⁻¹' (c.through S).trace).Nonempty := by
    by_contra h'
    rw [not_nonempty_iff_eq_empty.1 h', infDist_empty] at h
    exact lt_irrefl _ h
  have hsub : pt ⁻¹' (c.through S).trace ⊆ pt ⁻¹' c.trace := preimage_mono (trace_through c S)
  have h1 := infDist_le_infDist_of_subset (x := u) hsub hne
  have h2 : ENNReal.ofReal (Real.log (u.im / infDist u (pt ⁻¹' (c.through S).trace))) = logGap (infDist u (pt ⁻¹' (c.through S).trace) / u.im) := by
    unfold logGap
    rw [ite_eq_right (not_le.2 (div_pos h hu)), ← Real.log_inv, inv_div]
  have h3 := N78_Mth.logGap_le (infDist u (pt ⁻¹' c.trace) / u.im) 1
  simp only [pow_one] at h3
  refine (h2.le.trans (logGap_anti (div_le_div_of_nonneg_right h1 hu.le))).trans (h3.trans (add_le_add le_rfl (ENNReal.tsum_le_tsum fun k => ?_)))
  by_cases hk : infDist u (pt ⁻¹' c.trace) / u.im ≤ (1 / 2 : ℝ) ^ k
  · have hcl : IsClosed (pt ⁻¹' c.trace) := ChartChoice.isClosed_finiteTrace c
    obtain ⟨y, hy, hd⟩ := hcl.exists_infDist_eq_dist (hne.mono hsub) u
    have h4 : c ∈ {c | Near c u ((1 / 2 : ℝ) ^ k * u.im)} := ⟨y, hy, hd ▸ (div_le_iff₀ hu).1 hk⟩
    rw [indicator_of_mem (mem_Iic.2 hk), indicator_of_mem h4]
  · rw [indicator_of_notMem (show infDist u (pt ⁻¹' c.trace) / u.im ∉ Iic ((1 / 2 : ℝ) ^ k) from fun h => hk h)]; exact zero_le

/-- The mean of the sum over the shells, for a law with the one-point estimate. -/
theorem mean_le {μ : Measure Curve} [IsProbabilityMeasure μ] {a C : ℝ} (ha : 0 < a) (hC : 0 ≤ C) {u : ℂ}
    (hone : ∀ δ : ℝ, 0 < δ → μ {c | Near c u (δ * u.im)} ≤ ENNReal.ofReal (C * δ ^ a)) :
    ∫⁻ c, (1 + ∑' k : ℕ, {c | Near c u ((1 / 2 : ℝ) ^ k * u.im)}.indicator (fun _ => ENNReal.ofReal ((k : ℝ) + 1)) c) ∂μ ≤
      1 + ENNReal.ofReal (∑' k : ℕ, C * (((k : ℝ) + 1) ^ 1 * ((1 / 2 : ℝ) ^ a) ^ k)) := by
  have hs : Summable fun k : ℕ => C * (((k : ℝ) + 1) ^ 1 * ((1 / 2 : ℝ) ^ a) ^ k) := (N78_Mth.summable_shift 1 ha).mul_left _
  have hS : ∀ k : ℕ, MeasurableSet {c : Curve | Near c u ((1 / 2 : ℝ) ^ k * u.im)} := fun k => measurable_near_at u _
  rw [lintegral_add_left measurable_const, lintegral_const, measure_univ, mul_one,
    lintegral_tsum fun k => (measurable_const.indicator (hS k)).aemeasurable, ENNReal.ofReal_tsum_of_nonneg (fun k => by positivity) hs]
  refine add_le_add le_rfl (ENNReal.tsum_le_tsum fun k => ?_)
  rw [lintegral_indicator_const (hS k)]
  refine (mul_le_mul_right (hone ((1 / 2) ^ k) (by positivity)) _).trans ?_
  rw [← ENNReal.ofReal_mul (by positivity)]
  refine ENNReal.ofReal_le_ofReal (le_of_eq ?_)
  have hr : ((1 / 2 : ℝ) ^ k) ^ a = ((1 / 2 : ℝ) ^ a) ^ k := by
    rw [← Real.rpow_natCast, ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num), ← Real.rpow_mul (by norm_num), mul_comm]
  rw [hr]; ring

end IGBlueprint.Lib.N78_Mop

namespace IGBlueprint.E3
open MeasureTheory ProbabilityTheory Set
open scoped NNReal ENNReal Real Classical

/-- The uniform interior one-point estimate, for any number of force points with bounded cumulative weights. -/
theorem flowLine_one_point (q : ℝ) (hq : q ∈ Ioo (0 : ℝ) 4) (M : ℝ) : ∃ K : ℝ≥0, ∀ w : Word, w.ready →
    (∀ s r, |w.cum s r| ≤ M) → ∀ S : Set Sph, IsClosed S → ∀ z ∈ QuantumZipper.H,
      ∫⁻ c, ENNReal.ofReal (Real.log (z.im / Metric.infDist z (pt ⁻¹' c.trace)))
        ∂(paired q w).map (fun x => x.1.through S) ≤ K := by
  obtain ⟨a, C, ha, hC, hone⟩ := Lib.N78_Mop.chordal_point' hq.1 hq.2 (le_max_right M 0)
  refine ⟨1 + (∑' k : ℕ, C * (((k : ℝ) + 1) ^ 1 * ((1 / 2 : ℝ) ^ a) ^ k)).toNNReal, fun w hw hcum S hS z hz => ?_⟩
  have hz' : 0 < z.im := hz
  have hG := Lib.N47_3Fin.graph_spec hq.1 hw.1
  have hP : IsProbabilityMeasure (w.field q) := by
    rw [← Lib.N43_2Fin.law_stepsOf w]; exact Lib.N43_2Fin.isProb_law hq (Lib.N7_1H.stepsOf_valid q w)
  have hμ : IsProbabilityMeasure (chordal q w) := by
    rw [← Lib.N78_Mae.graph_law hq.1 hw.1]; exact (Measure.isProbabilityMeasure_map_iff hG.1.aemeasurable).2 hP
  have h1 := Lib.N78_Mop.mean_le ha hC (hone w hw (fun s r => (hcum s r).trans (le_max_left M 0)) z hz')
  rw [ENNReal.coe_add, ENNReal.coe_one]
  have hg : AEMeasurable (fun x : Curve × HField => x.1.through S) (paired q w) := ((Lib.N37_3.measurable_through hS).comp measurable_fst).aemeasurable
  refine (lintegral_map_le _ hg).trans (le_trans (lintegral_mono fun x => Lib.N78_Mop.log_le hz' x.1 S) (le_trans (le_of_eq ?_) h1))
  rw [← Lib.N15_6.paired_fst hq.1 hw.1, lintegral_map ?_ measurable_fst]
  exact (Measurable.tsum (f := fun (k : ℕ) (c : Curve) => {c | Lib.N78_Mot.Near c z ((1 / 2 : ℝ) ^ k * z.im)}.indicator (fun _ => ENNReal.ofReal ((k : ℝ) + 1)) c)
    fun k => measurable_const.indicator (Lib.N78_Mot.measurable_near_at z _)).const_add 1

end IGBlueprint.E3
