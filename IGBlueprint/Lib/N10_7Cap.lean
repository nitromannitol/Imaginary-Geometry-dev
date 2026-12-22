import IGBlueprint.Lib.N10_1MarkedTail
import IGBlueprint.Lib.N9_3_WeakStrip
import IGBlueprint.Lib.StageLaw
import IGBlueprint.Lib.N15_3Mirror
import IGBlueprint.Lib.N5_4Mirror

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set
open scoped NNReal ENNReal Real Classical

/-! Cap estimates with constants depending only on a finite list of weights. -/

namespace IGBlueprint.Lib.N10_7

open IGBlueprint InteractingSLE LQGMetric

/-- One exponent and one constant serve every word whose cumulative values lie
in a fixed finite list and stay above `-2` through twice the tested distance. -/
theorem labelled_cap {k : ℝ} (hk : ordinary k) {V : Set ℝ} (hV : V.Finite) :
    ∃ a C : ℝ, 0 < a ∧ 0 < C ∧ ∀ w : Word, w.ready →
      (∀ z, 0 ≤ z → w.cum .left z ∈ V) → (∀ z, 0 ≤ z → w.cum .right z ∈ V) →
      ∀ x : ℝ, 0 < x → (∀ z ∈ Ico 0 (2 * x), -2 < w.cum .right z) →
      ∀ h ∈ Ioo (0 : ℝ) (1/8), (chordal k w).real (N9_2.approaches x h) ≤ C * h ^ a := by
  obtain ⟨M, hM⟩ := hV.bddAbove
  obtain ⟨m, hm⟩ := hV.bddBelow
  obtain ⟨r, hr, hrV⟩ : ∃ r : ℝ, -2 < r ∧ ∀ v ∈ V, -2 < v → r ≤ v := by
    have hfin : (insert (0 : ℝ) (V ∩ Ioi (-2))).Finite := (hV.inter_of_left _).insert _
    obtain ⟨r, hr, hmin⟩ := Set.exists_min_image _ id hfin (insert_nonempty _ _)
    refine ⟨r, ?_, fun v hv h2 => hmin v (Or.inr ⟨hv, h2⟩)⟩
    rcases hr with h | h
    · rw [h]; norm_num
    · exact h.2
  obtain ⟨a, C, ha, hC, hcap⟩ := N10_1.cap_estimate k (max M 0) r m hk (le_max_right _ _) hr
  refine ⟨a, C, ha, hC, fun w hw hL hR x hx hfloor h hh => ?_⟩
  exact hcap w hw (fun z hz => (hM (hL z hz)).trans (le_max_left _ _)) x hx
    (fun z hz => hrV _ (hR z hz.1) (hfloor z hz))
    (fun z hz => hm (hR z (le_trans (by positivity) hz))) h hh

/-- A strip ball centred on a bank maps into a cap around the matching
boundary point of the half plane. -/
theorem exp_ball_cap {x z : ℂ} {ρ : ℝ} (hρ : ρ ∈ Ioo (0 : ℝ) (1/16))
    (hz : z ∈ Metric.ball x ρ) :
    Complex.exp z ∈ Metric.ball (Complex.exp x) (2 * ρ * Real.exp x.re) := by
  rw [Metric.mem_ball, dist_eq_norm] at hz ⊢
  have h1 : ‖z - x‖ ≤ 1 := le_of_lt (hz.trans (hρ.2.trans (by norm_num)))
  have h2 := Complex.norm_exp_sub_one_le h1
  have h3 : Complex.exp z - Complex.exp x = Complex.exp x * (Complex.exp (z - x) - 1) := by
    rw [mul_sub, mul_one, ← Complex.exp_add, add_sub_cancel]
  rw [h3, norm_mul, Complex.norm_exp, mul_comm (2 * ρ)]
  exact mul_lt_mul_of_pos_left (h2.trans_lt (by linarith)) (Real.exp_pos _)

/-- The disk bound on the right bank, in strip coordinates. -/
theorem labelled_disk_right {k : ℝ} (hk : ordinary k) {V : Set ℝ} (hV : V.Finite) :
    ∃ a C : ℝ, 0 < a ∧ 0 < C ∧ ∀ w : Word, w.ready →
      (∀ z, 0 ≤ z → w.cum .left z ∈ V) → (∀ z, 0 ≤ z → w.cum .right z ∈ V) →
      ∀ x : ℂ, x.im = 0 → (∀ z ∈ Ico 0 (2 * Real.exp x.re), -2 < w.cum .right z) →
      ∀ ρ ∈ Ioo (0 : ℝ) 1,
        (chordal k w).real {γ | enters γ (Metric.ball x ρ)} ≤ C * ρ ^ a := by
  obtain ⟨a, C, ha, hC, hcap⟩ := labelled_cap hk hV
  refine ⟨a, max (C * 2 ^ a) (16 ^ a), ha, lt_max_of_lt_right (by positivity),
    fun w hw hL hR x hx hfloor ρ hρ => ?_⟩
  haveI : IsProbabilityMeasure (chordal k w) :=
    StageLaw.isProbabilityMeasure_chordal hk.1 hw.1
  rcases lt_or_ge ρ (1/16) with h16 | h16
  swap
  · refine measureReal_le_one.trans ?_
    have h1 : (1 : ℝ) ≤ (16 * ρ) ^ a := Real.one_le_rpow (by linarith) ha.le
    rw [Real.mul_rpow (by norm_num) hρ.1.le] at h1
    exact h1.trans (mul_le_mul_of_nonneg_right (le_max_right _ _)
      (Real.rpow_nonneg hρ.1.le _))
  have hxr : Complex.exp x = ((Real.exp x.re : ℝ) : ℂ) := by
    apply Complex.ext
    · rw [Complex.exp_re, hx, Real.cos_zero, mul_one, Complex.ofReal_re]
    · rw [Complex.exp_im, hx, Real.sin_zero, mul_zero, Complex.ofReal_im]
  have hsub : {γ : Curve | enters γ (Metric.ball x ρ)} ⊆
      N9_2.approaches (Real.exp x.re) (2 * ρ) := by
    rintro γ ⟨z, hzγ, hz⟩
    refine ⟨Complex.exp z, hzγ.2, ?_⟩
    rw [abs_of_pos (Real.exp_pos _), ← hxr]
    exact exp_ball_cap ⟨hρ.1, h16⟩ hz
  refine (measureReal_mono hsub).trans ?_
  have h2 := hcap w hw hL hR (Real.exp x.re) (Real.exp_pos _) hfloor (2 * ρ)
    ⟨mul_pos two_pos hρ.1, by linarith⟩
  refine h2.trans ?_
  rw [Real.mul_rpow two_pos.le hρ.1.le, ← mul_assoc]
  exact mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.rpow_nonneg hρ.1.le _)

/-- The disk bound on either bank, in strip coordinates. -/
theorem labelled_disk {k : ℝ} (hk : ordinary k) {V : Set ℝ} (hV : V.Finite) :
    ∃ a C : ℝ, 0 < a ∧ 0 < C ∧ ∀ w : Word, w.ready →
      (∀ z, 0 ≤ z → w.cum .left z ∈ V) → (∀ z, 0 ≤ z → w.cum .right z ∈ V) →
      ∀ (t : Side) (x : ℂ), x.im = bankCoord t →
      (∀ z ∈ Ico 0 (2 * Real.exp x.re), -2 < w.cum t z) →
      ∀ ρ ∈ Ioo (0 : ℝ) 1,
        (chordal k w).real {γ | enters γ (Metric.ball x ρ)} ≤ C * ρ ^ a := by
  obtain ⟨a, C, ha, hC, H⟩ := labelled_disk_right hk hV
  refine ⟨a, C, ha, hC, fun w hw hL hR t x hx hfloor ρ hρ => ?_⟩
  cases t
  swap
  · exact H w hw hL hR x hx hfloor ρ hρ
  set y : ℂ := star x + (π : ℂ) * Complex.I with hy
  have hyim : y.im = 0 := by
    have : x.im = π := hx
    simp [hy, this]
  have hyre : y.re = x.re := by simp [hy]
  have hsw := N15_3.chordal_swap hk.1 hw.1
  have key := H w.swap (N5_4.swap_ready w hw)
    (fun z hz => by rw [N5_4.cum_swap_left]; exact hR z hz)
    (fun z hz => by rw [N15_3.cum_swap_right]; exact hL z hz)
    y hyim (by
      intro z hz
      rw [N15_3.cum_swap_right]
      exact hfloor z (by rwa [hyre] at hz)) ρ hρ
  refine le_trans ?_ key
  rw [hsw]
  have hmeas := N1_1.measurable_cmap N1_1.iso_mirror
  have hfin : IsProbabilityMeasure (chordal k w) :=
    StageLaw.isProbabilityMeasure_chordal hk.1 hw.1
  refine ENNReal.toReal_mono (measure_ne_top _ _) ?_
  refine le_trans (measure_mono ?_) (Measure.le_map_apply hmeas.aemeasurable _)
  rintro γ ⟨z, ⟨hzS, hzγ⟩, hz⟩
  refine ⟨star z + (π : ℂ) * Complex.I, ⟨?_, ?_⟩, ?_⟩
  · have h1 : (star z + (π : ℂ) * Complex.I).im = π - z.im := by
      simp
      ring
    exact ⟨by rw [h1]; linarith [hzS.2], by rw [h1]; linarith [hzS.1]⟩
  · have h1 : logPoint (star z + (π : ℂ) * Complex.I) = mirror (logPoint z) := by
      unfold logPoint
      rw [N1_1.mirror_pt]
      congr 1
      rw [Complex.exp_add, Complex.exp_pi_mul_I, mul_neg_one]
      congr 1
      exact (Complex.exp_conj z)
    rw [h1]
    obtain ⟨τ, hτ, h2⟩ := hzγ
    exact ⟨τ, hτ, by rw [N1_3.run_cmap, h2]⟩
  · rw [Metric.mem_ball, dist_eq_norm] at hz ⊢
    have h1 : star z + (π : ℂ) * Complex.I - y = star (z - x) := by
      rw [hy, star_sub]
      ring
    rw [h1, norm_star]
    exact hz

end IGBlueprint.Lib.N10_7
