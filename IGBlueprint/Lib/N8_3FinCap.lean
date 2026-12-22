import IGBlueprint.Lib.N8_1FinTv
import IGBlueprint.Lib.N10_1MarkedTail
import IGBlueprint.Lib.N5_4Mirror
import IGBlueprint.Lib.N7_1Check
import IGBlueprint.Lib.N6_3FinBox
import IGBlueprint.Lib.N6_3Seeded

/-!
# Node 8.3: two far groups of marks are not approached

`cap_static`: a word whose right marks lie in `[p, p + A]` with total `tR > -2`, whose left marks lie
in `[-q - A, -q]` with total `tL > -2`, except for a last left mark beyond `-3 q`, has a chord that
comes within a fixed distance of `p` or `-q` with a probability that is small when `p` and `q` are
large. The groups are collapsed to one mark each (`N8_1Fin.tv_step`, node 6.1); the collapsed word is
handled by the front estimate `N10_1.uniform_cap_estimate`, on the left through the mirror.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology
open scoped NNReal ENNReal

namespace IGBlueprint.Lib.N8_3Fin

open IGBlueprint IGBlueprint.Lib.N8_1Fin IGBlueprint.Lib.N6_3Fin

/-- The collapsed word. -/
def two (q Y p tL tR : ℝ) : Word := ⟨[(-q, tL), (-Y, -2 - tL)], [(p, tR)]⟩

section Two

variable {q Y p tL tR : ℝ}

theorem cum_two_left (hq : 0 < q) (hY : 0 < Y) (r : ℝ) : (two q Y p tL tR).cum .left r =
    (if q ≤ r then tL else 0) + if Y ≤ r then -2 - tL else 0 := by
  rw [N6_3.cum_eq']
  show (([(-q, tL), (-Y, -2 - tL)] : List (ℝ × ℝ)).map _).sum = _
  simp [abs_of_pos hq, abs_of_pos hY]

theorem cum_two_right (hp : 0 < p) (r : ℝ) : (two q Y p tL tR).cum .right r =
    if p ≤ r then tR else 0 := by
  rw [N6_3.cum_eq']
  show (([(p, tR)] : List (ℝ × ℝ)).map _).sum = _
  simp [abs_of_pos hp]

theorem ready_two (hq : 0 < q) (hY : q ≤ Y) (hp : 0 < p) : (two q Y p tL tR).ready := by
  refine ready_of_cum ((N7_1K.ordered_iff _).2 ⟨⟨?_, ?_⟩, ?_, ?_⟩) fun s => ?_
  · show ([(-q, tL), (-Y, -2 - tL)] : List (ℝ × ℝ)).Pairwise _
    simpa using hY
  · show ∀ m ∈ ([(-q, tL), (-Y, -2 - tL)] : List (ℝ × ℝ)), m.1 ≤ 0
    simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
    constructor <;> linarith
  · exact List.pairwise_singleton _ _
  · show ∀ m ∈ ([(p, tR)] : List (ℝ × ℝ)), 0 ≤ m.1
    simpa using hp.le
  · cases s
    · rw [cum_two_left hq (hq.trans_le hY), ite_eq_right (not_le.2 hq),
        ite_eq_right (not_le.2 (hq.trans_le hY))]
      norm_num
    · rw [cum_two_right hp, ite_eq_right (not_le.2 hp)]
      norm_num

theorem marks_two {x : ℝ} (hx : x ∈ (two q Y p tL tR).marks) :
    x = 0 ∨ x = -q ∨ x = -Y ∨ x = p := by
  rcases marks_position hx with h | ⟨s, i, rfl⟩
  · exact .inl h
  · cases s
    · match i with
      | 0 => exact .inr (.inl rfl)
      | 1 => exact .inr (.inr (.inl rfl))
      | (n + 2) => exact .inl rfl
    · match i with
      | 0 => exact .inr (.inr (.inr rfl))
      | (n + 1) => exact .inl rfl

end Two

/-- The chords that come to distance at most `r` of the real point `x`. -/
def Near (x r : ℝ) : Set Curve := {c | ∃ z ∈ c.finiteTrace, ‖z - (x : ℂ)‖ ≤ r}

theorem cap_right {k tR : ℝ} (tL : ℝ) (hk : ordinary k) (hR : -2 < tR) {ε : ℝ} (hε : 0 < ε) :
    ∃ h : ℝ, 0 < h ∧ h < 1 / 16 ∧ ∀ q Y p : ℝ, 0 < q → q ≤ Y → 0 < p →
      chordal k (two q Y p tL tR) (Near p (h * p)) ≤ ENNReal.ofReal ε := by
  obtain ⟨a, ha, hC⟩ := N10_1.uniform_cap_estimate k (min 0 tR) (min 0 tR) hk
    (lt_min (by norm_num) hR)
  obtain ⟨C, hC0, hcap⟩ := hC (max 0 tL) (le_max_left _ _)
  have hlim : Tendsto (fun h : ℝ => C * (2 * h) ^ a) (𝓝[>] 0) (𝓝 0) := by
    have h1 : Tendsto (fun h : ℝ => C * (2 * h) ^ a) (𝓝 0) (𝓝 (C * (2 * 0) ^ a)) :=
      ((tendsto_id.const_mul 2).rpow_const (Or.inr ha.le)).const_mul C
    rw [mul_zero, Real.zero_rpow ha.ne', mul_zero] at h1
    exact h1.mono_left nhdsWithin_le_nhds
  obtain ⟨h, ⟨h1, h2⟩, h3⟩ := ((hlim.eventually (gt_mem_nhds hε)).and
    (eventually_nhdsWithin_of_eventually_nhds (eventually_lt_nhds (show (0 : ℝ) < 1 / 16 by
      norm_num))) |>.and self_mem_nhdsWithin).exists
  have h0 : 0 < h := h3
  refine ⟨h, h0, h2, fun q Y p hq hY hp => ?_⟩
  have hY0 : 0 < Y := hq.trans_le hY
  have hr := ready_two (tL := tL) (tR := tR) hq hY hp
  have h4 := hcap _ hr (fun z _ => ?_) p hp (fun z _ => ?_) (fun z _ => ?_) (2 * h)
    ⟨by linarith, by linarith⟩
  · have : IsProbabilityMeasure (chordal k (two q Y p tL tR)) :=
      StageLaw.isProbabilityMeasure_chordal hk.1 hr.1
    refine (measure_mono (t := N9_2.approaches p (2 * h)) ?_).trans ?_
    · rintro c ⟨z, hz, hzp⟩
      refine ⟨z, hz, ?_⟩
      rw [Metric.mem_ball, dist_eq_norm, abs_of_pos hp]
      nlinarith
    · rw [← ENNReal.ofReal_toReal (measure_ne_top (chordal k (two q Y p tL tR)) _)]
      exact ENNReal.ofReal_le_ofReal (h4.trans h1.le)
  · rw [cum_two_left hq hY0]
    by_cases h5 : q ≤ z
    · by_cases h6 : Y ≤ z
      · rw [ite_eq_left h5, ite_eq_left h6]
        linarith [le_max_left 0 tL]
      · rw [ite_eq_left h5, ite_eq_right h6, add_zero]
        exact le_max_right _ _
    · rw [ite_eq_right h5, ite_eq_right fun h => h5 (hY.trans h), add_zero]
      exact le_max_left _ _
  · rw [cum_two_right hp]
    split_ifs
    · exact min_le_right _ _
    · exact min_le_left _ _
  · rw [cum_two_right hp]
    split_ifs
    · exact min_le_right _ _
    · exact min_le_left _ _

theorem near_mirror {c : Curve} {q r : ℝ} (h : c ∈ Near (-q) r) :
    N1_1.cmap N1_1.iso_mirror c ∈ Near q r := by
  obtain ⟨z, ⟨t, ht, hz⟩, hzq⟩ := h
  refine ⟨-(star z), ⟨t, ht, ?_⟩, ?_⟩
  · rw [N1_3.run_cmap, hz]
    exact N1_1.mirror_pt z
  · have e : -(star z) - (q : ℂ) = -star (z - ((-q : ℝ) : ℂ)) := by
      simp only [star_sub, Complex.ofReal_neg, star_neg, RCLike.star_def, Complex.conj_ofReal]
      ring
    rw [e, norm_neg, norm_star]
    exact hzq

theorem cap_left {k tL : ℝ} (tR : ℝ) (hk : ordinary k) (hL : -2 < tL) {ε : ℝ} (hε : 0 < ε) :
    ∃ h : ℝ, 0 < h ∧ h < 1 / 16 ∧ ∀ q Y p : ℝ, 0 < q → 2 * q ≤ Y → 0 < p →
      chordal k (two q Y p tL tR) (Near (-q) (h * q)) ≤ ENNReal.ofReal ε := by
  obtain ⟨a, ha, hC⟩ := N10_1.uniform_cap_estimate k (min 0 tL) (-2) hk
    (lt_min (by norm_num) hL)
  obtain ⟨C, hC0, hcap⟩ := hC (max 0 tR) (le_max_left _ _)
  have hlim : Tendsto (fun h : ℝ => C * (2 * h) ^ a) (𝓝[>] 0) (𝓝 0) := by
    have h1 : Tendsto (fun h : ℝ => C * (2 * h) ^ a) (𝓝 0) (𝓝 (C * (2 * 0) ^ a)) :=
      ((tendsto_id.const_mul 2).rpow_const (Or.inr ha.le)).const_mul C
    rw [mul_zero, Real.zero_rpow ha.ne', mul_zero] at h1
    exact h1.mono_left nhdsWithin_le_nhds
  obtain ⟨h, ⟨h1, h2⟩, h3⟩ := ((hlim.eventually (gt_mem_nhds hε)).and
    (eventually_nhdsWithin_of_eventually_nhds (eventually_lt_nhds (show (0 : ℝ) < 1 / 16 by
      norm_num))) |>.and self_mem_nhdsWithin).exists
  have h0 : 0 < h := h3
  refine ⟨h, h0, h2, fun q Y p hq hY hp => ?_⟩
  have hY0 : 0 < Y := by linarith
  have hr := ready_two (tL := tL) (tR := tR) hq (show q ≤ Y by linarith) hp
  have hrs := N5_4.swap_ready _ hr
  have h4 := hcap _ hrs (fun z _ => ?_) q hq (fun z hz => ?_) (fun z _ => ?_) (2 * h)
    ⟨by linarith, by linarith⟩
  · have : IsProbabilityMeasure (chordal k (two q Y p tL tR).swap) :=
      StageLaw.isProbabilityMeasure_chordal hk.1 hrs.1
    have hme : Measurable (N1_1.cmap N1_1.iso_mirror) := (N1_1.continuous_cmap _).measurable
    calc chordal k (two q Y p tL tR) (Near (-q) (h * q))
        ≤ chordal k (two q Y p tL tR) (N1_1.cmap N1_1.iso_mirror ⁻¹' N9_2.approaches q (2 * h)) := by
          refine measure_mono fun c hc => ?_
          obtain ⟨z, hz, hzp⟩ := near_mirror hc
          refine ⟨z, hz, ?_⟩
          rw [Metric.mem_ball, dist_eq_norm, abs_of_pos hq]
          nlinarith
      _ = chordal k (two q Y p tL tR).swap (N9_2.approaches q (2 * h)) := by
          rw [N15_3.chordal_swap hk.1 hr.1, Measure.map_apply hme (N10_1.measurableSet_approaches _ _)]
      _ ≤ ENNReal.ofReal ε := by
          rw [← ENNReal.ofReal_toReal (measure_ne_top (chordal k (two q Y p tL tR).swap) _)]
          exact ENNReal.ofReal_le_ofReal (h4.trans h1.le)
  · rw [N5_4.cum_swap]
    show (two q Y p tL tR).cum .right z ≤ _
    rw [cum_two_right hp]
    split_ifs
    · exact le_max_right _ _
    · exact le_max_left _ _
  · rw [N5_4.cum_swap]
    show _ ≤ (two q Y p tL tR).cum .left z
    rw [cum_two_left hq hY0, ite_eq_right (not_le.2 (hz.2.trans_le hY)), add_zero]
    split_ifs
    · exact min_le_right _ _
    · exact min_le_left _ _
  · rw [N5_4.cum_swap]
    show _ ≤ (two q Y p tL tR).cum .left z
    rw [cum_two_left hq hY0]
    split_ifs <;> linarith

end IGBlueprint.Lib.N8_3Fin
