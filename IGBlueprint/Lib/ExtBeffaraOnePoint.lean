import IGBlueprint.Lib.ExtBeffaraRadius
import InteractingSLE.Spec.Dimension.OnePoint

/-!
# Beffara's one-point estimate (`IGBlueprint.External.Beffara.one_point`), proved

* Upper half: the conformal-radius tail `QuantumZipper.RS.prob_logCR_lt_unif` with "approach before
  swallowing" and the Koebe estimate, for `ε ≤ c₁ Im z`; for `c₁ Im z < ε < Im z / 2` a finite cover
  of `B(z, Im z / 2)` by small discs.
* Lower half: `prob_logCR_le_ge` and the Schwarz lemma `dist(z, ∂(ℍ \ K_t)) ≤ 2 Υ_t`.
-/

set_option autoImplicit false

noncomputable section

open Complex Set Metric Filter Topology MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal

namespace IGBlueprint.Lib.ExtBeffara

open InteractingSLE InteractingSLE.Dimension QuantumZipper QuantumZipper.RS QuantumZipper.FwdClock

/-- The upper half for `ε ≤ c₁ Im z`, with the angle factor. -/
theorem prob_infDist_small {κ : ℝ} (hκ : 0 < κ) (hκ8 : κ < 8) :
    ∃ C c₁ : ℝ, 0 ≤ C ∧ 0 < c₁ ∧ c₁ ≤ 1 ∧ ∀ {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω)
      [IsProbabilityMeasure P] (B : ℝ≥0 → Ω → ℝ), IsBrownianReal B P → ∀ z ∈ H, ∀ r : ℝ, 0 < r →
        r ≤ c₁ * z.im → P {ω | infDist z (sleTrace κ B ω '' Ici 0) < r}
          ≤ ENNReal.ofReal (C * (r / z.im) ^ (1 - κ / 8) * (z.im / ‖z‖) ^ (8 / κ - 1)) := by
  obtain ⟨C₀, hC₀⟩ := prob_logCR_lt_unif hκ hκ8
  set c := CA.Koebe.koebeCovConst with hc
  have hc0 : 0 < c := CA.Koebe.koebeCovConst_pos
  have hc1 : c / 2 ≤ 1 := by rw [hc]; unfold CA.Koebe.koebeCovConst; norm_num
  refine ⟨max C₀ 0 * (c ^ (1 - κ / 8))⁻¹, c / 2, by positivity, by positivity, hc1, ?_⟩
  intro Ω _ P _ B hB z hz r hr hsmall
  have hzim : 0 < z.im := hz
  have hrz0 : 0 < r / z.im := div_pos hr hzim
  obtain ⟨δ, hδ, hgood⟩ := ae_sleTrace_good hB hκ hκ8
  have hrc : 0 < r / c := div_pos hr hc0
  have hrcz : r / c ≤ z.im / 2 := by
    rw [div_le_iff₀ hc0]
    calc r ≤ c / 2 * z.im := hsmall
      _ = z.im / 2 * c := by ring
  have h := hC₀ P B hB z hz (r / c) hrc hrcz
  have hsub : {ω | infDist z (sleTrace κ B ω '' Ici 0) < r} ≤ᵐ[P]
      {ω | ∃ t ≥ (0 : ℝ), z ∉ fwdHull (drive κ B ω) t ∧
        Real.exp (FwdClock.fwdLogCR (drive κ B ω) t z) < r / c} := by
    filter_upwards [hgood, hB.cont, hB.toIsPreBrownianReal.eval_zero_ae_eq_zero]
      with ω hω hcontB h0
    intro hω'
    set W := drive κ B ω with hWdef
    have hW : Continuous W := drive_continuous hcontB
    have hW0 : W 0 = 0 := drive_zero h0
    have hne : (sleTrace κ B ω '' Ici 0).Nonempty := ⟨_, mem_image_of_mem _ (mem_Ici.2 le_rfl)⟩
    obtain ⟨q, ⟨s, hs, rfl⟩, hq⟩ := (infDist_lt_iff hne).1 hω'
    have hunif := tendstoUniformlyOn_of_rpow_bound hδ hω.2.2
    have hrz : r ≤ z.im := by nlinarith
    obtain ⟨t, ht0, htK, htd⟩ := exists_notMem_fwdHull_dist_trace_lt hW hW0 hω.2.1
      (fun t _ => hunif t) hz hrz (s := s) hs hq
    have hlim : Tendsto (fun y : ℝ => fwdMapInv W t (y * Complex.I)) (𝓝[>] 0)
        (𝓝 (trace W t)) := (hunif t).tendsto_at ⟨ht0, le_rfl⟩
    have hk := koebe_logCR_le_dist hW hW0 ht0 hlim ⟨hz, htK⟩
    refine ⟨t, ht0, htK, ?_⟩
    rw [lt_div_iff₀ hc0, mul_comm]
    exact lt_of_le_of_lt hk htd
  refine (measure_mono_ae hsub).trans (h.trans (ENNReal.ofReal_le_ofReal ?_))
  have hq0 : 0 ≤ z.im / ‖z‖ := div_nonneg hzim.le (norm_nonneg z)
  have hsplit : (r / c / z.im) ^ (1 - κ / 8) = (c ^ (1 - κ / 8))⁻¹ * (r / z.im) ^ (1 - κ / 8) := by
    rw [show r / c / z.im = (r / z.im) / c by ring, Real.div_rpow hrz0.le hc0.le]
    ring
  rw [hsplit, ← mul_assoc]
  gcongr
  exact le_max_left _ _

/-- The upper half for `ε < Im z / 2`. -/
theorem prob_infDist_le {κ : ℝ} (hκ : 0 < κ) (hκ8 : κ < 8) :
    ∃ C : ℝ, 0 < C ∧ ∀ {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω)
      [IsProbabilityMeasure P] (B : ℝ≥0 → Ω → ℝ), IsBrownianReal B P → ∀ z ∈ H, ∀ ε : ℝ, 0 < ε →
        ε < z.im / 2 → P {ω | infDist z (sleTrace κ B ω '' Ici 0) < ε}
          ≤ ENNReal.ofReal (C * (ε / z.im) ^ (1 - κ / 8) * (z.im / ‖z‖) ^ (8 / κ - 1)) := by
  obtain ⟨C, c₁, hC, hc₁, hc₁1, hsm⟩ := prob_infDist_small hκ hκ8
  have ha : 0 < 1 - κ / 8 := by linarith
  have hβ : 0 < 8 / κ - 1 := by rw [sub_pos, lt_div_iff₀ hκ]; linarith
  obtain ⟨F, hFs, hFfin, hF⟩ := (isCompact_closedBall (0 : ℂ) (1 / 2)).finite_cover_balls
    (show (0 : ℝ) < c₁ / 4 by positivity)
  set N := hFfin.toFinset with hN
  have hca : 0 < c₁ ^ (1 - κ / 8) := Real.rpow_pos_of_pos hc₁ _
  set A := (N.card : ℝ) * (C * 3 ^ (8 / κ - 1)) / c₁ ^ (1 - κ / 8) with hA
  have hA0 : 0 ≤ A := by positivity
  refine ⟨C + A + 1, by positivity, ?_⟩
  intro Ω _ P _ B hB z hz ε hε hεz
  have hy : 0 < z.im := hz
  have hzn : 0 < ‖z‖ := hy.trans_le (Complex.im_le_norm z)
  have hX : 0 ≤ (ε / z.im) ^ (1 - κ / 8) := Real.rpow_nonneg (div_nonneg hε.le hy.le) _
  have hY : 0 ≤ (z.im / ‖z‖) ^ (8 / κ - 1) := Real.rpow_nonneg (div_nonneg hy.le hzn.le) _
  rcases le_or_gt ε (c₁ * z.im) with hs | hl
  · refine (hsm P B hB z hz ε hε hs).trans (ENNReal.ofReal_le_ofReal ?_)
    gcongr
    linarith
  set w : ℂ → ℂ := fun p => z + (z.im : ℂ) * p with hw
  have hp : ∀ p ∈ F, ‖p‖ ≤ 1 / 2 := fun p hp => by simpa using hFs hp
  have hwim : ∀ p, (w p).im = z.im + z.im * p.im := fun p => by simp [hw]
  have hcov : {ω | infDist z (sleTrace κ B ω '' Ici 0) < ε} ⊆
      ⋃ p ∈ N, {ω | infDist (w p) (sleTrace κ B ω '' Ici 0) < c₁ / 4 * z.im} := by
    intro ω hω
    have hne : (sleTrace κ B ω '' Ici 0).Nonempty := ⟨_, mem_image_of_mem _ (mem_Ici.2 le_rfl)⟩
    obtain ⟨q, hqK, hq⟩ := (infDist_lt_iff hne).1 hω
    have hyc : ((z.im : ℝ) : ℂ) ≠ 0 := by exact_mod_cast hy.ne'
    have hq' : (q - z) / z.im ∈ closedBall (0 : ℂ) (1 / 2) := by
      rw [mem_closedBall_zero_iff, norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hy,
        div_le_iff₀ hy, ← dist_eq_norm, dist_comm]
      linarith
    obtain ⟨p, hpF, hpd⟩ := mem_iUnion₂.1 (hF hq')
    refine mem_iUnion₂.2 ⟨p, hFfin.mem_toFinset.2 hpF, ?_⟩
    refine (infDist_le_dist_of_mem hqK).trans_lt ?_
    have e : w p - q = -((z.im : ℂ) * ((q - z) / z.im - p)) := by
      simp only [hw]; field_simp; ring
    rw [dist_eq_norm, e, norm_neg, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hy,
      mul_comm]
    rw [mem_ball, dist_eq_norm] at hpd
    exact mul_lt_mul_of_pos_right hpd hy
  have hpt : ∀ p ∈ N, P {ω | infDist (w p) (sleTrace κ B ω '' Ici 0) < c₁ / 4 * z.im} ≤
      ENNReal.ofReal (C * 3 ^ (8 / κ - 1) * (z.im / ‖z‖) ^ (8 / κ - 1)) := by
    intro p hpN
    have hpn := hp p (hFfin.mem_toFinset.1 hpN)
    have h1 := (Complex.abs_im_le_norm p).trans hpn
    have h2 := abs_le.1 h1
    have hi1 : z.im / 2 ≤ (w p).im := by rw [hwim]; nlinarith
    have hi2 : (w p).im ≤ 3 / 2 * z.im := by rw [hwim]; nlinarith
    have hi0 : 0 < (w p).im := by linarith
    have hn : ‖z‖ / 2 ≤ ‖w p‖ := by
      have h3 : ‖(z.im : ℂ) * p‖ ≤ z.im / 2 := by
        rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hy]; nlinarith
      have h4 := norm_sub_le (w p) ((z.im : ℂ) * p)
      have h5 : w p - (z.im : ℂ) * p = z := by simp [hw]
      rw [h5] at h4
      linarith [Complex.im_le_norm z]
    refine (hsm P B hB (w p) hi0 _ (by positivity) (by nlinarith)).trans
      (ENNReal.ofReal_le_ofReal ?_)
    have hq1 : (c₁ / 4 * z.im / (w p).im) ^ (1 - κ / 8) ≤ 1 := by
      refine Real.rpow_le_one (by positivity) ?_ ha.le
      rw [div_le_one hi0]; nlinarith
    have hq2 : ((w p).im / ‖w p‖) ^ (8 / κ - 1) ≤ 3 ^ (8 / κ - 1) * (z.im / ‖z‖) ^ (8 / κ - 1) := by
      rw [← Real.mul_rpow (by norm_num) (by positivity)]
      refine Real.rpow_le_rpow (by positivity) ?_ hβ.le
      calc (w p).im / ‖w p‖ ≤ (3 / 2 * z.im) / (‖z‖ / 2) := by gcongr
        _ = 3 * (z.im / ‖z‖) := by field_simp
    calc _ ≤ C * 1 * (3 ^ (8 / κ - 1) * (z.im / ‖z‖) ^ (8 / κ - 1)) := by gcongr
      _ = _ := by ring
  refine (measure_mono hcov).trans ((measure_biUnion_finset_le _ _).trans
    ((Finset.sum_le_sum hpt).trans ?_))
  rw [Finset.sum_const, nsmul_eq_mul, ← ENNReal.ofReal_natCast,
    ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
  refine ENNReal.ofReal_le_ofReal ?_
  have hXa : c₁ ^ (1 - κ / 8) ≤ (ε / z.im) ^ (1 - κ / 8) :=
    Real.rpow_le_rpow hc₁.le ((le_div_iff₀ hy).2 hl.le) ha.le
  calc (N.card : ℝ) * (C * 3 ^ (8 / κ - 1) * (z.im / ‖z‖) ^ (8 / κ - 1))
      = A * c₁ ^ (1 - κ / 8) * (z.im / ‖z‖) ^ (8 / κ - 1) := by rw [hA]; field_simp
    _ ≤ (C + A + 1) * (ε / z.im) ^ (1 - κ / 8) * (z.im / ‖z‖) ^ (8 / κ - 1) := by
        gcongr
        linarith

/-- The lower half. -/
theorem le_prob_infDist {κ : ℝ} (hκ : 0 < κ) (hκ8 : κ < 8) {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (B : ℝ≥0 → Ω → ℝ) (hB : IsBrownianReal B P) {z : ℂ} (hz : 0 < z.im) {ε : ℝ}
    (hε : 0 < ε) (hεz : ε < z.im / 2) :
    ENNReal.ofReal ((1 / 4) ^ (1 - κ / 8) * (ε / z.im) ^ (1 - κ / 8) *
        (z.im / ‖z‖) ^ (8 / κ - 1)) ≤ P {ω | infDist z (sleTrace κ B ω '' Ici 0) < ε} := by
  have h := prob_logCR_le_ge hB hκ hκ8 hz (η := ε / 4) (by positivity) (by linarith)
  rw [show ε / 4 / z.im = 1 / 4 * (ε / z.im) by ring,
    Real.mul_rpow (by norm_num) (by positivity)] at h
  refine h.trans (measure_mono_ae ?_)
  obtain ⟨δ, hδ, hgood⟩ := ae_sleTrace_good hB hκ hκ8
  filter_upwards [hgood, hB.cont, hB.toIsPreBrownianReal.eval_zero_ae_eq_zero] with ω hω hcB h0
  rintro ⟨t, ht, hzK, hL⟩
  set W := drive κ B ω with hWdef
  have hW : Continuous W := drive_continuous hcB
  have hW0 : W 0 = 0 := drive_zero h0
  have hunif := tendstoUniformlyOn_of_rpow_bound hδ hω.2.2 t
  have hct : ContinuousOn (trace W) (Icc 0 t) := hω.2.1.mono Icc_subset_Ici_self
  have hcc := compl_fwdHull_eq_connectedComponentIn hW hW0 ht hunif hct (x := z) ⟨hz, hzK⟩
  have hρH : ball z ε ⊆ H := fun w hw => by
    rw [mem_ball, Complex.dist_eq] at hw
    have h1 : |(w - z).im| ≤ ‖w - z‖ := Complex.abs_im_le_norm _
    rw [Complex.sub_im] at h1
    show 0 < w.im
    linarith [neg_abs_le (w.im - z.im)]
  have hnot : ¬ ball z ε ⊆ H \ fwdHull W t := fun hsub => by
    have h1 := le_two_mul_exp_fwdLogCR hW ht hε hsub
    have h2 : Real.exp (fwdLogCR W t z) ≤ ε / 4 := by
      rw [← Real.exp_log (show (0 : ℝ) < ε / 4 by positivity)]
      exact Real.exp_le_exp.2 hL
    linarith
  obtain ⟨s, hs, hsB⟩ := exists_mem_image_ball_of_not_subset hct ⟨z, ⟨hz, hzK⟩, hcc.symm⟩
    hW ht ⟨hz, hzK⟩ hρH hnot
  show infDist z (sleTrace κ B ω '' Ici 0) < ε
  refine (infDist_le_dist_of_mem (mem_image_of_mem _ hs.1)).trans_lt ?_
  rw [dist_comm]; exact hsB

/-- **Beffara, Proposition 4** for `κ ∈ (0,8)`: exactly `IGBlueprint.External.Beffara.one_point`. -/
theorem one_point {κ : ℝ} (hκ : 0 < κ) (hκ8 : κ < 8) : ∃ c C : ℝ, 0 < c ∧ 0 < C ∧
    ∀ {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
      (B : ℝ≥0 → Ω → ℝ), IsBrownianReal B P → ∀ z ∈ H, ∀ ε : ℝ, 0 < ε → ε < z.im / 2 →
      ENNReal.ofReal (c * (ε / z.im) ^ (1 - κ / 8) * Real.sin (Complex.arg z) ^ (8 / κ - 1)) ≤
          P {ω | infDist z (sleTrace κ B ω '' Ici 0) < ε} ∧
        P {ω | infDist z (sleTrace κ B ω '' Ici 0) < ε} ≤
          ENNReal.ofReal (C * (ε / z.im) ^ (1 - κ / 8) *
            Real.sin (Complex.arg z) ^ (8 / κ - 1)) := by
  obtain ⟨C, hC, h⟩ := prob_infDist_le hκ hκ8
  refine ⟨(1 / 4) ^ (1 - κ / 8), C, by positivity, hC, ?_⟩
  intro Ω _ P _ B hB z hz ε hε hεz
  rw [Complex.sin_arg]
  exact ⟨le_prob_infDist hκ hκ8 P B hB hz hε hεz, h P B hB z hz ε hε hεz⟩

end IGBlueprint.Lib.ExtBeffara
