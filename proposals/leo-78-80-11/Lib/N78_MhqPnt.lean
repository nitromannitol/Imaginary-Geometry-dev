import IGBlueprint.Lib.N78_MhqMom
import IGBlueprint.Lib.N78_MhqGrn
import IGBlueprint.Lib.N78_KmeEnd
import IGBlueprint.Lib.N78_MopFin
import IGBlueprint.Lib.N29_7TerminalLimit
import IGBlueprint.Lib.N15_3Sole
import IGBlueprint.Lib.N4_1Loc

/-!
# Node 78.1, `flowMean_sq_log`: the bound at one point

For a point `z` of the half plane, the mean of `(flowMean z - mean z)²` is at most `C1 + log 2` plus the mean of the logarithm of
`Im z / dist (z, trace)`.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric MeasureTheory
open scoped Real ENNReal NNReal

namespace IGBlueprint.Lib.N78_Mhq

open IGBlueprint IGBlueprint.E3 IGBlueprint.Lib.N78_Mse IGBlueprint.Lib.N78_Msg

variable {q : ℝ} {w : Word} {S : Set Sph} {z : ℂ} {r : ℝ}

theorem ball_H (hrz : r ≤ z.im) : ball z r ⊆ H := fun w hw => by
  have h1 := (Complex.abs_im_le_norm (w - z)).trans_lt (mem_ball_iff_norm.1 hw)
  rw [Complex.sub_im, abs_lt] at h1
  show 0 < w.im
  linarith [h1.1]

/-- The mean value property over the average. -/
theorem mean_av {A : Set ℂ} (hA : IsOpen A) {g : ℂ → ℝ} (hg : Harmonic A g) (hr : 0 < r) (hB : closedBall z r ⊆ A) (hBH : closedBall z r ⊆ points hWin) :
    ∫ y, g y * tst z r y = g z := by
  rw [tst_eq hr hBH, N21_3.integral_mul_radial hA hg hB av_cont
    (fun x hx => av_zero hr (by rw [mem_closedBall_iff_norm]; exact not_le.2 hx)) av_rad, av_mass hr, mul_one]

/-- The fall of the variance at the scale `r`, at a point off the curve. -/
theorem fall_le {c : Curve} (hz : 0 < z.im) (hzc : z ∉ c.finiteTrace) (hr : 0 < r) (hrz : 2 * r ≤ z.im) :
    greenCov H (tst z r) (tst z r) - greenCov (H \ c.finiteTrace) (tst z r) (tst z r) ≤
      C1 + Real.log 2 + (ENNReal.ofReal (Real.log (z.im / infDist z c.finiteTrace))).toReal := by
  have hF : IsClosed c.finiteTrace := N4_5K.isClosed_finiteTrace c
  have hA : IsOpen (H \ c.finiteTrace) := QuantumZipper.isOpen_H.sdiff hF
  have hC := C1_nonneg
  have hl : 0 ≤ Real.log 2 := Real.log_nonneg one_le_two
  have hp : Real.log (z.im / infDist z c.finiteTrace) ≤ (ENNReal.ofReal (Real.log (z.im / infDist z c.finiteTrace))).toReal := by
    rw [ENNReal.toReal_ofReal']; exact le_max_left _ _
  have hp0 : 0 ≤ (ENNReal.ofReal (Real.log (z.im / infDist z c.finiteTrace))).toReal := ENNReal.toReal_nonneg
  have key : ∀ d, r < d → d ≤ z.im → ball z d ⊆ (c.finiteTrace)ᶜ → greenCov H (tst z r) (tst z r) - greenCov (H \ c.finiteTrace) (tst z r) (tst z r) ≤
      Real.log 2 + Real.log (z.im / d) := fun d h1 h2 h3 => by
    refine (green_fall hA sdiff_subset hr h1 fun x hx => ⟨ball_H h2 hx, h3 hx⟩).trans (le_of_eq ?_)
    have : 0 < d := hr.trans h1
    rw [mul_div_assoc, Real.log_mul two_ne_zero (by positivity)]
  rcases eq_empty_or_nonempty c.finiteTrace with he | hne
  · have := key z.im (by linarith) le_rfl (by rw [he, compl_empty]; exact subset_univ _)
    rw [div_self hz.ne', Real.log_one] at this
    linarith
  · have hd : 0 < infDist z c.finiteTrace := (hF.notMem_iff_infDist_pos hne).1 hzc
    have hdis : ball z (infDist z c.finiteTrace) ⊆ (c.finiteTrace)ᶜ := fun x hx hxc =>
      absurd (infDist_le_dist_of_mem (x := z) hxc) (not_le.2 (by rw [dist_comm]; exact hx))
    by_cases h1 : r < infDist z c.finiteTrace
    · rcases le_total (infDist z c.finiteTrace) z.im with h2 | h2
      · linarith [key _ h1 h2 hdis]
      · have := key z.im (by linarith) le_rfl ((ball_subset_ball h2).trans hdis)
        rw [div_self hz.ne', Real.log_one] at this
        linarith
    · have h2 := green_top hr hrz
      have h3 : 0 ≤ greenCov (H \ c.finiteTrace) (tst z r) (tst z r) := N42_1Fin.cov_nonneg hA sdiff_subset _
      have h4 : Real.log (z.im / r) ≤ Real.log (z.im / infDist z c.finiteTrace) :=
        Real.log_le_log (by positivity) (div_le_div_of_nonneg_left hz.le hd (not_lt.1 h1))
      linarith

/-- The characteristic functions of the field with the stopped mean. -/
theorem char_eq (hq : q ∈ Ioo (0 : ℝ) 4) (hw : w.ready) (hS : IsClosed S) (φ : HTest) (t : ℝ) :
    ∫ x, charGaussian (t * regular hWin (flowMean q w (x.1.through S)) φ)
        (t ^ 2 * greenCov (points hWin \ pt ⁻¹' (x.1.through S).trace) φ φ) ∂paired q w =
      charGaussian (t * ∫ y, w.mean q y * φ y) (t ^ 2 * greenCov H φ φ) := by
  have h := (N78_Kme.flowMean_stopped q hq.1 hq.2 w hw S hS).2.2 (t • φ) univ MeasurableSet.univ
  simp only [preimage_univ, Measure.restrict_univ] at h
  have e1 : ∀ x : Curve × HField, greenCov (points hWin \ pt ⁻¹' (x.1.through S).trace) ⇑(t • φ : HTest) ⇑(t • φ : HTest) =
      t ^ 2 * greenCov (points hWin \ pt ⁻¹' (x.1.through S).trace) φ φ := fun x => N29_7.Limit.zeroGFFTestCov_smul_any _ _ t
  simp only [map_smul, smul_eq_mul, e1] at h
  rw [← h]
  have h2 := N42_1Fin.char_gff (N4_1.locInt_mean' q w) φ t
  have hP : IsProbabilityMeasure (paired q w) := N4_1.isProbabilityMeasure_paired hq.1 hw.1
  have hP' : IsProbabilityMeasure ((paired q w).map Prod.snd) := (Measure.isProbabilityMeasure_map_iff measurable_snd.aemeasurable).2 hP
  have h3 : ∫ x, cis (t * x.2 φ) ∂paired q w = ∫ g : HField, cis (t * g φ) ∂w.field q := by
    rw [← N37_3.paired_snd hq.1 hw.1, integral_map measurable_snd.aemeasurable]
    exact (N42_1Fin.integrable_cis ((LQGMetric.measurable_distOn_apply φ).const_mul t).aestronglyMeasurable).1
  rw [h3]
  exact h2

/-- Almost surely the stopped line does not pass a given point. -/
theorem ae_off (hq : q ∈ Ioo (0 : ℝ) 4) (hw : w.ready) (hz : 0 < z.im) : ∀ᵐ x ∂paired q w, z ∉ (x.1.through S).finiteTrace := by
  have h := N35_4FinCho.ae_notMem_chordal hq.1 (by linarith [hq.2]) hw.1 hz.ne'
  rw [← N15_6.paired_fst hq.1 hw.1] at h
  filter_upwards [ae_of_ae_map measurable_fst.aemeasurable h] with x hx h'
  exact hx (((N15_3G1Cut.trace_through_subset x.1 S).trans
    (image_mono (Icc_subset_Icc_right (N15_3G1Cut.firstTime_mem x.1 S).2))) h')

/-- **The bound at one point.** -/
theorem point_le (hq : q ∈ Ioo (0 : ℝ) 4) (hw : w.ready) (hS : IsClosed S) (hz : 0 < z.im) :
    ∫⁻ x, ENNReal.ofReal ((flowMean q w (x.1.through S) z - w.mean q z) ^ 2) ∂paired q w ≤
      ENNReal.ofReal (C1 + Real.log 2) + ∫⁻ x, ENNReal.ofReal (Real.log (z.im / infDist z (x.1.through S).finiteTrace)) ∂paired q w := by
  have hP : IsProbabilityMeasure (paired q w) := N4_1.isProbabilityMeasure_paired hq.1 hw.1
  have hC : 0 ≤ C1 + Real.log 2 := add_nonneg C1_nonneg (Real.log_nonneg one_le_two)
  obtain ⟨hm, hh, -⟩ := N78_Kme.flowMean_stopped q hq.1 hq.2 w hw S hS
  set ρ : ℕ → ℝ := fun n => z.im / 2 * (1 / ((n : ℝ) + 1)) with hρ
  have hρ0 : ∀ n, 0 < ρ n := fun n => by positivity
  have hρz : ∀ n, 2 * ρ n ≤ z.im := fun n => by
    have : 1 / ((n : ℝ) + 1) ≤ 1 := by rw [div_le_one (by positivity)]; linarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)]
    simp only [hρ]; nlinarith
  have hcb : ∀ n, closedBall z (ρ n) ⊆ points hWin := fun n => (closedBall_subset_ball (by linarith [hρ0 n])).trans (ball_H (hρz n))
  have hmean : Harmonic H (w.mean q) := (N37_3.mean_spec q w).1
  set Y : ℕ → Curve × HField → ℝ := fun n x => regular hWin (flowMean q w (x.1.through S)) (tst z (ρ n)) with hY
  have hYm : ∀ n, Measurable (Y n) := fun n =>
    (LQGMetric.measurable_distOn_apply _).comp (hm.comp ((N37_3.measurable_through hS).comp measurable_fst))
  have hbd : ∀ n, ∫⁻ x, ENNReal.ofReal ((Y n x - w.mean q z) ^ 2) ∂paired q w ≤
      ENNReal.ofReal (C1 + Real.log 2) + ∫⁻ x, ENNReal.ofReal (Real.log (z.im / infDist z (x.1.through S).finiteTrace)) ∂paired q w := fun n => by
    have hop : ∀ x : Curve × HField, IsOpen (H \ (x.1.through S).finiteTrace) := fun x => QuantumZipper.isOpen_H.sdiff (N4_5K.isClosed_finiteTrace _)
    refine (second_le (V := fun x : Curve × HField => greenCov (H \ (x.1.through S).finiteTrace) (tst z (ρ n)) (tst z (ρ n)))
      (G := greenCov H (tst z (ρ n)) (tst z (ρ n))) (hYm n).aemeasurable
      (Eventually.of_forall fun x => N42_1Fin.cov_nonneg (hop x) sdiff_subset _)
      (Eventually.of_forall fun x => N42_1Fin.cov_mono (hop x) QuantumZipper.isOpen_H sdiff_subset subset_rfl _) fun t _ => ?_).trans ?_
    · have := char_eq hq hw hS (tst z (ρ n)) t
      rw [mean_av QuantumZipper.isOpen_H hmean (hρ0 n) (hcb n) (hcb n)] at this
      exact this
    · calc _ ≤ ∫⁻ x, (ENNReal.ofReal (C1 + Real.log 2) + ENNReal.ofReal (Real.log (z.im / infDist z (x.1.through S).finiteTrace))) ∂paired q w := by
            refine lintegral_mono_ae ?_
            filter_upwards [ae_off (S := S) hq hw hz] with x hx
            refine (ENNReal.ofReal_le_ofReal (fall_le hz hx (hρ0 n) (hρz n))).trans (ENNReal.ofReal_add_le.trans ?_)
            rw [ENNReal.ofReal_toReal ENNReal.ofReal_ne_top]
        _ = _ := by rw [lintegral_add_left measurable_const, lintegral_const, measure_univ, mul_one]
  have hlim : ∀ᵐ x ∂paired q w, ENNReal.ofReal ((flowMean q w (x.1.through S) z - w.mean q z) ^ 2) ≤
      liminf (fun n => ENNReal.ofReal ((Y n x - w.mean q z) ^ 2)) atTop := by
    filter_upwards [hh, ae_off (S := S) hq hw hz] with x hx hzx
    have hop : IsOpen (H \ (x.1.through S).finiteTrace) := QuantumZipper.isOpen_H.sdiff (N4_5K.isClosed_finiteTrace _)
    obtain ⟨δ, hδ, hb⟩ := Metric.isOpen_iff.1 hop z ⟨hz, hzx⟩
    have h0 : Tendsto ρ atTop (𝓝 0) := by
      have := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul (z.im / 2)
      rwa [mul_zero] at this
    refine le_liminf_of_le (by isBoundedDefault) ((h0.eventually_lt_const hδ).mono fun n hn => ?_)
    have : Y n x = flowMean q w (x.1.through S) z := by
      simp only [hY]
      rw [N25_2.regular_apply hx.1]
      exact mean_av hop hx.2 (hρ0 n) ((closedBall_subset_ball hn).trans hb) (hcb n)
    rw [this]
  refine (lintegral_mono_ae hlim).trans ((lintegral_liminf_le fun n => ((hYm n).sub_const _ |>.pow_const 2).ennreal_ofReal).trans ?_)
  refine liminf_le_of_le (by isBoundedDefault) fun b hb => ?_
  obtain ⟨n, hn⟩ := hb.exists
  exact hn.trans (hbd n)

end IGBlueprint.Lib.N78_Mhq
