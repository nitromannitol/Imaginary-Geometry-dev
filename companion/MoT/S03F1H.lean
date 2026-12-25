import MoT.S03F1G

/-!
# F1, part H: every pin is a limit of smooth averages

`σ` is moved by `v_n` (upwards in the half-plane) and mollified at scale `2^{-n}`. The potential of the
result is the mollified potential of `σ`, read at `z - v_n`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint Metric
open LQGMetric (logBallFun logBallFun_nonneg integrable_logBallFun bumpTest)
open LQGMetric.CircleAvg (bumpTest_nonneg integral_bumpTest' bumpTest_eq_zero_of_le)
open scoped NNReal ENNReal Real Classical

namespace MoT.S03F1

/-- The mollifier at scale `2^{-n}`. -/
abbrev eta (n : ℕ) : ℂ → ℝ := bumpTest n 0

theorem continuous_eta (n : ℕ) : Continuous (eta n) := (bumpTest n 0).continuous

theorem eta_off {n : ℕ} {t : ℂ} (h : (2 : ℝ)⁻¹ ^ n ≤ ‖t‖) : eta n t = 0 :=
  bumpTest_eq_zero_of_le n (by rwa [dist_zero_right])

theorem scale_le (n : ℕ) : (2 : ℝ)⁻¹ ^ n ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)

/-- The mollified, moved pin. -/
def moll (σ : Measure ℂ) (n : ℕ) (v z : ℂ) : ℝ := ∫ w, eta n (z - v - w) ∂σ

variable {σ : Measure ℂ}

theorem moll_nonneg (n : ℕ) (v z : ℂ) : 0 ≤ moll σ n v z :=
  integral_nonneg fun _ => bumpTest_nonneg _ _ _

theorem moll_off {n : ℕ} {v z : ℂ} (h : ∀ᵐ w ∂σ, (2 : ℝ)⁻¹ ^ n ≤ ‖z - v - w‖) : moll σ n v z = 0 := by
  unfold moll
  rw [integral_congr_ae (g := fun _ => 0) (by filter_upwards [h] with w hw using eta_off hw)]
  simp

theorem contDiff_moll [IsFiniteMeasure σ] (n : ℕ) (v : ℂ) :
    ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (moll σ n v) := by
  have hg : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) fun z : ℂ => eta n (z - v) :=
    (bumpTest n 0).contDiff.comp (contDiff_id.sub contDiff_const)
  have hc : HasCompactSupport fun z : ℂ => eta n (z - v) :=
    (bumpTest n 0).hasCompactSupport.comp_homeomorph (Homeomorph.subRight v)
  have h := hc.contDiff_convolution_right (ContinuousLinearMap.lsmul ℝ ℝ) (n := ⊤) (μ := σ)
    (f := fun _ => (1 : ℝ)) (continuous_const.locallyIntegrable) hg
  have e : moll σ n v = MeasureTheory.convolution (fun _ => (1 : ℝ)) (fun z : ℂ => eta n (z - v))
      (ContinuousLinearMap.lsmul ℝ ℝ) σ := by
    funext z
    unfold moll MeasureTheory.convolution
    refine integral_congr_ae (Eventually.of_forall fun w => ?_)
    simp only [ContinuousLinearMap.lsmul_apply, one_smul]
    congr 1; ring
  rw [e]; exact h

theorem dom_int (z : ℂ) (M R : ℝ) : Integrable fun y : ℂ =>
    M * ((closedBall (0 : ℂ) R).indicator (fun _ => ‖z‖ + |R|) y + logBallFun (z - y)) :=
  (((integrable_indicator_iff measurableSet_closedBall).2
    (integrableOn_const measure_closedBall_lt_top.ne)).add
    (integrable_logBallFun.comp_sub_left z)).const_mul _

theorem dom_le {z y : ℂ} {M R r : ℝ} (hM : |r| ≤ M) (hR : R < ‖y‖ → r = 0) :
    ‖kerC z y * r‖ ≤
      M * ((closedBall (0 : ℂ) R).indicator (fun _ => ‖z‖ + |R|) y + logBallFun (z - y)) := by
  have hM0 : 0 ≤ M := (abs_nonneg _).trans hM
  by_cases hy : ‖y‖ ≤ R
  · rw [indicator_of_mem (by simpa using hy), Real.norm_eq_abs, abs_mul, mul_comm]
    refine mul_le_mul hM ((abs_kerC_le z y).trans ?_) (abs_nonneg _) hM0
    have := norm_sub_le z y
    have := le_abs_self R
    linarith
  · rw [hR (not_le.1 hy), mul_zero, norm_zero]
    exact mul_nonneg hM0 (add_nonneg (indicator_nonneg (fun _ _ => by positivity) _)
      (logBallFun_nonneg _))

theorem measurable_kerC_left (z : ℂ) : Measurable (kerC z) :=
  measurable_kerC.comp (measurable_const.prodMk measurable_id)

theorem integrable_one {U : Window} (z : ℂ) (φ : Test U) : Integrable fun y => kerC z y * φ y := by
  obtain ⟨M, -, hM⟩ := exists_bdd φ
  obtain ⟨R, -, hR⟩ := exists_ball φ
  exact (dom_int z M R).mono' ((measurable_kerC_left z).mul φ.continuous.measurable).aestronglyMeasurable
    (Eventually.of_forall fun y => dom_le (hM y) (hR y))

/-- **Potential of the mollified pin.** -/
theorem potT_moll [IsFiniteMeasure σ] {R : ℝ} (hR : ∀ᵐ w ∂σ, ‖w‖ ≤ R) (n : ℕ) (v z : ℂ) :
    potT kerC (moll σ n v) z = ∫ t, eta n t * pot kerC σ (z - v - t) := by
  obtain ⟨M, hM0, hM⟩ := exists_bdd (bumpTest n 0)
  have hm1 : Measurable fun p : ℂ × ℂ => kerC z p.1 * eta n (p.1 - v - p.2) :=
    ((measurable_kerC_left z).comp measurable_fst).mul ((continuous_eta n).measurable.comp
      ((measurable_fst.sub_const v).sub measurable_snd))
  have i1 : Integrable (fun p : ℂ × ℂ => kerC z p.1 * eta n (p.1 - v - p.2)) (volume.prod σ) := by
    have hd := (dom_int z M (R + ‖v‖ + 1)).mul_prod (integrable_const (μ := σ) (1 : ℝ))
    refine hd.mono' hm1.aestronglyMeasurable ?_
    have h2 : ∀ᵐ p : ℂ × ℂ ∂(volume.prod σ), ‖p.2‖ ≤ R := Measure.quasiMeasurePreserving_snd.ae hR
    filter_upwards [h2] with p hp
    rw [mul_one]
    refine dom_le (hM _) fun h => eta_off ((scale_le n).trans ?_)
    have h3 : ‖p.1‖ ≤ ‖p.1 - v - p.2‖ + ‖v‖ + ‖p.2‖ := by
      calc ‖p.1‖ = ‖(p.1 - v - p.2) + v + p.2‖ := by congr 1; ring
        _ ≤ _ := (norm_add_le _ _).trans (by gcongr; exact norm_add_le _ _)
    linarith
  have i2 : Integrable (fun p : ℂ × ℂ => eta n p.1 * kerC (z - v - p.1) p.2) (volume.prod σ) := by
    have h1 := mix_kerC (σ := σ) ⟨R, hR⟩ (φ := fun x => eta n (z - v - x)) (M := M)
      (R := ‖z - v‖ + 1)
      ((continuous_eta n).comp (continuous_const.sub continuous_id)).measurable (fun x => hM _)
      fun x hx => eta_off ((scale_le n).trans (by
        have := norm_sub_norm_le x (z - v)
        rw [norm_sub_rev x (z - v)] at this
        linarith))
    have h2 := ((Measure.measurePreserving_sub_left (volume : Measure ℂ) (z - v)).prod
      (MeasurePreserving.id σ)).integrable_comp_of_integrable h1
    refine h2.congr (Eventually.of_forall fun p => ?_)
    simp only [Function.comp_apply, Prod.map_fst, Prod.map_snd, id, sub_sub_cancel]
    ring
  have e1 : potT kerC (moll σ n v) z = ∫ y, ∫ w, kerC z y * eta n (y - v - w) ∂σ := by
    unfold potT moll
    refine integral_congr_ae (Eventually.of_forall fun y => ?_)
    simp only
    rw [← integral_const_mul]
  have e2 : ∀ t, eta n t * pot kerC σ (z - v - t) = ∫ w, eta n t * kerC (z - v - t) w ∂σ :=
    fun t => by rw [integral_const_mul]; rfl
  simp only [e2]
  rw [e1, integral_integral_swap (f := fun y w => kerC z y * eta n (y - v - w)) i1,
    integral_integral_swap (f := fun t w => eta n t * kerC (z - v - t) w) i2]
  refine integral_congr_ae (Eventually.of_forall fun w => ?_)
  simp only
  rw [← integral_add_right_eq_self (fun y => kerC z y * eta n (y - v - w)) (v + w)]
  refine integral_congr_ae (Eventually.of_forall fun t => ?_)
  simp only
  rw [show t + (v + w) - v - w = t by ring, mul_comm]
  congr 1
  unfold kerC; congr 3; ring

theorem moll_lim [IsProbabilityMeasure σ] {R : ℝ} (hR : ∀ᵐ w ∂σ, ‖w‖ ≤ R)
    (hc : Continuous (pot kerC σ)) {v : ℕ → ℂ} (hv : ∀ n, ‖v n‖ ≤ 2 * (2 : ℝ)⁻¹ ^ n) (r : ℝ) :
    TendstoUniformlyOn (fun n => potT kerC (moll σ n (v n))) (pot kerC σ) atTop (closedBall 0 r) := by
  rw [Metric.tendstoUniformlyOn_iff]
  intro ε hε
  have hu := (isCompact_closedBall (0 : ℂ) (r + 3)).uniformContinuousOn_of_continuous hc.continuousOn
  obtain ⟨δ, hδ, hu⟩ := Metric.uniformContinuousOn_iff.1 hu (ε / 2) (by positivity)
  have h0 : Tendsto (fun n : ℕ => 3 * (2 : ℝ)⁻¹ ^ n) atTop (𝓝 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0 : ℝ) ≤ 2⁻¹)
      (by norm_num)).const_mul 3
  filter_upwards [h0.eventually (gt_mem_nhds hδ)] with n hn z hz
  have hz' : ‖z‖ ≤ r := by simpa using hz
  have hηi : Integrable (eta n) := integrable_test (bumpTest n 0)
  have i1 : Integrable fun t => eta n t * pot kerC σ (z - v n - t) :=
    integrable_mul_cont (bumpTest n 0) (hc.comp (continuous_const.sub continuous_id))
  rw [dist_comm, Real.dist_eq, potT_moll hR]
  have e : (∫ t, eta n t * pot kerC σ (z - v n - t)) - pot kerC σ z =
      ∫ t, eta n t * (pot kerC σ (z - v n - t) - pot kerC σ z) := by
    simp only [mul_sub]
    rw [integral_sub i1 (hηi.mul_const _), integral_mul_const, integral_bumpTest', one_mul]
  rw [e, ← Real.norm_eq_abs]
  refine (norm_integral_le_of_norm_le (hηi.mul_const (ε / 2)) (Eventually.of_forall fun t => ?_)).trans_lt
    (by rw [integral_mul_const, integral_bumpTest', one_mul]; linarith)
  by_cases ht : (2 : ℝ)⁻¹ ^ n ≤ ‖t‖
  · rw [eta_off ht]; simp
  · have h1 : ‖(z - v n - t) - z‖ ≤ 3 * (2 : ℝ)⁻¹ ^ n := by
      calc ‖(z - v n - t) - z‖ = ‖v n + t‖ := by rw [← norm_neg]; congr 1; ring
        _ ≤ ‖v n‖ + ‖t‖ := norm_add_le _ _
        _ ≤ _ := by linarith [hv n, not_le.1 ht]
    have h2 := scale_le n
    rw [norm_mul, Real.norm_of_nonneg (bumpTest_nonneg n 0 t)]
    refine mul_le_mul_of_nonneg_left ?_ (bumpTest_nonneg n 0 t)
    refine (hu _ ?_ z ?_ ((dist_eq_norm _ _).trans_lt (h1.trans_lt hn))).le
    · rw [mem_closedBall_zero_iff]
      calc ‖z - v n - t‖ = ‖((z - v n - t) - z) + z‖ := by congr 1; ring
        _ ≤ _ := (norm_add_le _ _).trans (by linarith)
    · rw [mem_closedBall_zero_iff]; linarith

theorem mass_moll [IsProbabilityMeasure σ] (n : ℕ) (v : ℂ) : ∫ z, moll σ n v z = 1 := by
  have hm : Measurable fun p : ℂ × ℂ => eta n (p.1 - v - p.2) :=
    (continuous_eta n).measurable.comp ((measurable_fst.sub_const v).sub measurable_snd)
  have hηi : Integrable (eta n) := integrable_test (bumpTest n 0)
  have e : ∀ w, ∫ z, eta n (z - v - w) = 1 := fun w => by
    simp only [sub_sub]
    rw [integral_sub_right_eq_self (fun z => eta n z) (v + w), integral_bumpTest']
  have i : Integrable (fun p : ℂ × ℂ => eta n (p.1 - v - p.2)) (volume.prod σ) := by
    rw [integrable_prod_iff' hm.aestronglyMeasurable]
    refine ⟨Eventually.of_forall fun w => ?_, ?_⟩
    · simp only [sub_sub]; exact hηi.comp_sub_right (v + w)
    · simp only [Real.norm_of_nonneg (bumpTest_nonneg n 0 _), e]
      exact integrable_const _
  unfold moll
  rw [integral_integral_swap (f := fun z w => eta n (z - v - w)) i]
  simp [e]

/-- **Every pin is a limit of smooth averages.** -/
theorem exists_averages {U : Window} {K : ℂ → ℂ → ℝ} (hM : Flat U K) (hσ : IsPin U σ) :
    ∃ ρ : ℕ → Test U, Averages K σ ρ := by
  have := hσ.prob
  obtain ⟨R, hR⟩ := hσ.bdd
  let s : ℕ → ℝ := fun n => (2 : ℝ)⁻¹ ^ n
  have hs : ∀ n, 0 < s n := fun n => by positivity
  -- the shift, and the closed set which contains the support
  obtain ⟨v, C, hv, hC, hCU, hoff⟩ : ∃ (v : ℕ → ℂ) (C : ℕ → Set ℂ), (∀ n, ‖v n‖ ≤ 2 * s n) ∧
      (∀ n, IsClosed (C n)) ∧ (∀ n, C n ⊆ points U) ∧
      ∀ n, ∀ᵐ w ∂σ, ∀ z, z ∉ C n → s n ≤ ‖z - v n - w‖ := by
    cases hM
    · exact ⟨fun _ => 0, fun _ => univ, fun n => by simpa using (hs n).le, fun _ => isClosed_univ,
        fun _ => fun z _ => mem_univ z, fun n => Eventually.of_forall fun w z hz => absurd (mem_univ z) hz⟩
    · refine ⟨fun n => ((2 * s n : ℝ) : ℂ) * Complex.I, fun n => {z | s n ≤ z.im}, fun n => ?_,
        fun n => isClosed_le continuous_const Complex.continuous_im,
        fun n z hz => (hs n).trans_le hz, fun n => ?_⟩
      · rw [norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_of_nonneg
          (by linarith [hs n])]
      · filter_upwards [hσ.mem] with w hw z hz
        have hw' : 0 ≤ w.im := by
          have hcl : IsClosed {w : ℂ | 0 ≤ w.im} := isClosed_le continuous_const Complex.continuous_im
          exact closure_minimal (s := points hWin) (fun x (hx : (0 : ℝ) < Complex.im x) => hx.le) hcl hw
        have hz' : z.im < s n := not_le.1 hz
        have h1 := (neg_le_abs _).trans
          (Complex.abs_im_le_norm (z - ((2 * s n : ℝ) : ℂ) * Complex.I - w))
        simp only [Complex.sub_im, Complex.mul_im, Complex.ofReal_re, Complex.I_im, Complex.ofReal_im,
          Complex.I_re] at h1
        linarith
  have hsupp : ∀ n z, moll σ n (v n) z ≠ 0 → z ∈ C n ∩ closedBall 0 (R + 3) := by
    intro n z hz
    refine ⟨?_, ?_⟩
    · by_contra h
      exact hz (moll_off (by filter_upwards [hoff n] with w hw using hw z h))
    · by_contra h
      refine hz (moll_off ?_)
      filter_upwards [hR] with w hw
      have h1 : R + 3 < ‖z‖ := by simpa using h
      have h2 := hv n
      have h3 : s n ≤ 1 := scale_le n
      have h4 : ‖z‖ ≤ ‖z - v n - w‖ + ‖v n‖ + ‖w‖ := by
        calc ‖z‖ = ‖(z - v n - w) + v n + w‖ := by congr 1; ring
          _ ≤ _ := (norm_add_le _ _).trans (by gcongr; exact norm_add_le _ _)
      show s n ≤ _
      linarith
  have hts : ∀ n, tsupport (moll σ n (v n)) ⊆ C n ∩ closedBall 0 (R + 3) := fun n =>
    closure_minimal (fun z hz => hsupp n z hz) ((hC n).inter isClosed_closedBall)
  let ρ : ℕ → Test U := fun n => ⟨moll σ n (v n), contDiff_moll n (v n),
    HasCompactSupport.of_support_subset_isCompact
      ((isCompact_closedBall (0 : ℂ) (R + 3)).inter_left (hC n)) fun z hz => hsupp n z hz,
    (hts n).trans (inter_subset_left.trans (hCU n))⟩
  have hl := moll_lim hR hσ.cont hv
  refine ⟨ρ, fun n z => moll_nonneg _ _ _, fun n => mass_moll n (v n), ⟨R + 3, fun n z hz => ?_⟩, fun r => ?_⟩
  · by_contra h
    exact absurd (by simpa using (hsupp n z h).2) (not_le.2 hz)
  · cases hM
    · exact hl r
    · have e : ∀ n, potT kerH (ρ n) = fun z => potT kerC (ρ n) z + potT kerC (ρ n) (star z) := by
        intro n; funext z
        unfold potT
        rw [← integral_add (integrable_one z (ρ n)) (integrable_one _ (ρ n))]
        refine integral_congr_ae (Eventually.of_forall fun w => ?_)
        simp only [kerH_eq, kerC_star]; ring
      have e' : pot kerH σ = fun z => pot kerC σ z + pot kerC σ (star z) := funext (pot_kerH hσ.int)
      rw [Metric.tendstoUniformlyOn_iff]
      intro ε hε
      filter_upwards [Metric.tendstoUniformlyOn_iff.1 (hl r) (ε / 2) (by positivity)] with n hn z hz
      have h1 := hn z hz
      have h2 := hn (star z) (by simpa using hz)
      rw [e, e']
      refine (dist_add_add_le _ _ _ _).trans_lt ?_
      have h3 : dist (pot kerC σ z) (potT kerC (ρ n) z) < ε / 2 := h1
      have h4 : dist (pot kerC σ (star z)) (potT kerC (ρ n) (star z)) < ε / 2 := h2
      linarith

end MoT.S03F1
