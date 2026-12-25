import MoT.S15A6I

/-!
# 15.A62, part J: the limit at a fixed label, and the mixture over the labels

* `shift_avg`: the average over the height forgets a constant (the case of a point of 11.U).
* `label_limit`: for a fixed label the records of the chain at the contact tend to those of the thin wedge, on every event of the chord and the field.
* `mix`: such limits may be integrated over the labels.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped NNReal ENNReal Real Classical

namespace MoT.S15A6

open MoT.Anc MoT.Sk15

variable {γ w : ℝ} {ℓ : Stage → ℝ≥0 → ℝ≥0} {L : ℝ}

/-- An average over the height is an integral over `[N, 2N]`. -/
theorem height_int (g : ℝ → ℝ) {N : ℝ} (hN : 0 < N) : ∫ b, g b ∂heightLaw N = N⁻¹ * ∫ b in N..(2 * N), g b := by
  rw [intervalIntegral.integral_of_le (by linarith), ← integral_Icc_eq_integral_Ioc]
  unfold heightLaw ProbabilityTheory.cond
  rw [integral_smul_measure, Real.volume_Icc, smul_eq_mul, ENNReal.toReal_inv, ENNReal.toReal_ofReal (by linarith)]
  congr 2; ring

/-- The average over the height forgets a constant. -/
theorem shift_avg {g : ℝ → ℝ} (hg : Measurable g) {C : ℝ} (hC : ∀ b, |g b| ≤ C) (c : ℝ) :
    Tendsto (fun N => ∫ b, g (b + c) ∂heightLaw N - ∫ b, g b ∂heightLaw N) atTop (𝓝 0) := by
  have hi : ∀ a b : ℝ, IntervalIntegrable g volume a b := fun a b =>
    (intervalIntegrable_const (c := C)).mono_fun hg.aestronglyMeasurable (ae_of_all _ fun x => by
      exact (hC x).trans (le_abs_self C))
  have h0 : Tendsto (fun N : ℝ => N⁻¹ * (2 * (C * |c|))) atTop (𝓝 0) := by
    simpa using tendsto_inv_atTop_zero.mul_const (2 * (C * |c|))
  refine squeeze_zero_norm' ?_ h0
  filter_upwards [eventually_gt_atTop 0] with N hN
  rw [height_int _ hN, height_int _ hN, intervalIntegral.integral_comp_add_right (fun b => g b), ← mul_sub,
    intervalIntegral.integral_interval_sub_interval_comm (hi _ _) (hi _ _) (hi _ _), norm_mul, Real.norm_eq_abs N⁻¹, abs_of_pos (inv_pos.2 hN)]
  refine mul_le_mul_of_nonneg_left ?_ (inv_pos.2 hN).le
  have hb : ∀ x y : ℝ, ‖∫ b in x..y, g b‖ ≤ C * |y - x| := fun x y =>
    intervalIntegral.norm_integral_le_of_norm_le_const fun b _ => hC b
  have h1 := hb (N + c) N
  have h2 := hb (2 * N + c) (2 * N)
  rw [show N - (N + c) = -c by ring, abs_neg] at h1
  rw [show 2 * N - (2 * N + c) = -c by ring, abs_neg] at h2
  exact (norm_sub_le _ _).trans (by linarith)

/-- An average of a bounded function over the height is bounded. -/
theorem height_bound {g : ℝ → ℝ} {C : ℝ} (hC : ∀ b, |g b| ≤ C) {N : ℝ} (hN : 0 < N) : ‖∫ b, g b ∂heightLaw N‖ ≤ C := by
  have := S15A52.height_prob hN
  have h := norm_integral_le_of_norm_le_const (μ := heightLaw N) (f := g) (C := C) (ae_of_all _ fun b => hC b)
  simpa using h

theorem height_ac (N : ℝ) : heightLaw N ≪ volume := cond_absolutelyContinuous

/-- Averages over the height, as functions of the rest. -/
theorem avg_meas {Y : Type} [MeasurableSpace Y] {μ : Measure Y} [SFinite μ] {F : Y × ℝ → ℝ} (hF : AEStronglyMeasurable F (μ.prod volume))
    {N : ℝ} (hN : 0 < N) : AEStronglyMeasurable (fun y => ∫ b, F (y, b) ∂heightLaw N) μ := by
  have := S15A52.height_prob hN
  exact (hF.mono_ac (Measure.AbsolutelyContinuous.rfl.prod (height_ac N))).integral_prod_right'

/-- **The limit at a fixed label**, on an event `S` of the chord and the field. -/
theorem label_limit (hγ : γ ∈ Ioo 0 2) (hw : 0 < w) (hw' : w < γ ^ 2 / 2) (hℓ : ContactClock γ w ℓ) {f : Chain (Bead γ) → ℝ} (hf : Measurable f)
    {C : ℝ} (hC0 : 0 < C) (hC : ∀ x, |f x| ≤ C) {s : ℝ≥0} (hs : 0 < s)
    (hm : AEStronglyMeasurable (fun q : (Stage × HField) × ℝ => f (tall γ ℓ L (((s, q.1.1), q.1.2), q.2)))
      (((fwdLaw γ w).prod (modelH (w / γ))).prod volume)) {S : Set (Stage × HField)} (hS : MeasurableSet S) :
    Tendsto (fun N => ∫ p in S, ∫ b, f (tall γ ℓ L (((s, p.1), p.2), b)) ∂heightLaw N ∂(fwdLaw γ w).prod (modelH (w / γ))) atTop
      (𝓝 (((fwdLaw γ w).prod (modelH (w / γ))).real S * ∫ c, f (record γ L c) ∂wedge γ w)) := by
  have := prob_fwd hγ hw
  obtain ⟨Ω', mΩ', P', q, r', hq, hr', h'⟩ := coupling hγ hw hw' hℓ L hs
  obtain ⟨r, hrm, hre⟩ := hr'.1
  have hr : P'.map r = thinRaw γ w := (Measure.map_congr hre).symm.trans hr'.2
  have h : ∀ᵐ ω' ∂P', ∃ c : ℝ, ∀ᶠ b in atTop, tall γ ℓ L (((s, (q ω').1), (q ω').2), b) = recf γ L (r ω', b + c) := by
    filter_upwards [h', hre] with ω' h1 h2
    rwa [h2] at h1
  have hP : IsProbabilityMeasure P' := ⟨by
    have h1 := hq.measure_preimage MeasurableSet.univ.nullMeasurableSet
    rw [preimage_univ] at h1
    exact h1.trans measure_univ⟩
  set A := q ⁻¹' S with hA
  have hAm : MeasurableSet A := hq.measurable hS
  set Φ : ℝ → Stage × HField → ℝ := fun N p => ∫ b, f (tall γ ℓ L (((s, p.1), p.2), b)) ∂heightLaw N with hΦ
  have hΦm : ∀ N, 0 < N → AEStronglyMeasurable (Φ N) ((fwdLaw γ w).prod (modelH (w / γ))) := fun N hN => avg_meas hm hN
  let H : ℝ → RawChain HField → ℝ := fun N ρ => ∫ b, f (recf γ L (ρ, b)) ∂heightLaw N
  have hHm : ∀ N, 0 < N → StronglyMeasurable (H N) := fun N hN => by
    have := S15A52.height_prob hN
    exact (hf.comp (meas_recf γ L)).stronglyMeasurable.integral_prod_right'
  have hreal : ((fwdLaw γ w).prod (modelH (w / γ))).real S = P'.real A :=
    congrArg ENNReal.toReal (hq.measure_preimage hS.nullMeasurableSet).symm
  have h1 : Tendsto (fun N => ∫ ω in A, (Φ N (q ω) - H N (r ω)) ∂P') atTop (𝓝 0) := by
    have h2 := tendsto_integral_filter_of_dominated_convergence (μ := P'.restrict A) (l := atTop) (F := fun N ω => Φ N (q ω) - H N (r ω))
      (f := fun _ => (0 : ℝ)) (fun _ => C + C) ?_ ?_ (integrable_const _) ?_
    · simpa using h2
    · filter_upwards [eventually_gt_atTop 0] with N hN
      exact (((hΦm N hN).comp_measurePreserving hq).sub ((hHm N hN).comp_measurable hrm).aestronglyMeasurable).restrict
    · filter_upwards [eventually_gt_atTop 0] with N hN
      exact ae_of_all _ fun ω => (norm_sub_le _ _).trans (add_le_add (height_bound (fun _ => hC _) hN) (height_bound (fun _ => hC _) hN))
    · refine ae_restrict_of_ae ?_
      filter_upwards [h] with ω ⟨c, hc⟩
      have h3 := shift_avg (g := fun b => f (recf γ L (r ω, b))) (hf.comp ((meas_recf γ L).comp measurable_prodMk_left)) (fun _ => hC _) c
      refine h3.congr' ?_
      obtain ⟨B, hB⟩ := eventually_atTop.1 hc
      filter_upwards [eventually_ge_atTop B] with N hN
      refine congrArg (· - H N (r ω)) (integral_congr_ae ?_)
      filter_upwards [S15A52.height_ge N] with b hb
      exact congrArg f (hB b (hN.trans hb)).symm
  have h2 : Tendsto (fun N => ∫ ω in A, H N (r ω) ∂P') atTop (𝓝 (P'.real A * ∫ c, f (record γ L c) ∂wedge γ w)) := by
    by_cases h0 : P' A = 0
    · have e1 : P'.real A = 0 := by rw [measureReal_def, h0]; rfl
      rw [e1, zero_mul]
      simp only [Measure.restrict_eq_zero.2 h0, integral_zero_measure]
      exact tendsto_const_nhds
    have hcp : IsProbabilityMeasure (P'[|A]) := cond_isProbabilityMeasure h0
    have hν : IsProbabilityMeasure ((P'[|A]).map r) := ⟨by
      rw [Measure.map_apply hrm MeasurableSet.univ, preimage_univ, measure_univ]⟩
    have hac : (P'[|A]).map r ≪ thinRaw γ w := hr ▸ cond_absolutelyContinuous.map hrm
    refine ((poisson_limit (L := L) hγ hw hw' hf hC0 hC hac).const_mul (P'.real A)).congr' ?_
    filter_upwards [eventually_gt_atTop 0] with N hN
    have := S15A52.height_prob hN
    have hi : Integrable (fun q => f (recf γ L q)) (((P'[|A]).map r).prod (heightLaw N)) :=
      Integrable.of_bound (hf.comp (meas_recf γ L)).aestronglyMeasurable C (ae_of_all _ fun q => hC _)
    rw [integral_prod _ hi]
    have e2 : ∫ ρ, H N ρ ∂(P'[|A]).map r = ∫ ω, H N (r ω) ∂P'[|A] := integral_map hrm.aemeasurable (hHm N hN).aestronglyMeasurable
    refine (congrArg (P'.real A * ·) e2).trans ?_
    show P'.real A * ∫ ω, H N (r ω) ∂((P' A)⁻¹ • P'.restrict A) = _
    rw [integral_smul_measure, smul_eq_mul, ENNReal.toReal_inv, ← mul_assoc]
    have h5 : (P' A).toReal ≠ 0 := ENNReal.toReal_ne_zero.2 ⟨h0, measure_ne_top _ _⟩
    rw [measureReal_def, mul_inv_cancel₀ h5, one_mul]
  have h3 := h1.add h2
  rw [zero_add, ← hreal] at h3
  refine h3.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with N hN
  have i1 : IntegrableOn (fun ω => Φ N (q ω)) A P' :=
    Integrable.of_bound ((hΦm N hN).comp_measurePreserving hq).restrict C (ae_of_all _ fun ω => height_bound (fun _ => hC _) hN)
  have i2 : IntegrableOn (fun ω => H N (r ω)) A P' :=
    Integrable.of_bound ((hHm N hN).comp_measurable hrm).aestronglyMeasurable C (ae_of_all _ fun ω => height_bound (fun _ => hC _) hN)
  rw [integral_sub i1 i2, sub_add_cancel]
  have e3 := setIntegral_map (μ := P') hS (f := Φ N) (by rw [hq.map_eq]; exact hΦm N hN) hq.measurable.aemeasurable
  rw [hq.map_eq] at e3
  exact e3.symm

/-- **Integration over the labels.** If for almost every label the integrals over all events tend to a multiple of the probability of the event, then
so do the integrals over a set of labels and samples of finite measure. -/
theorem mix {X Y : Type} [MeasurableSpace X] [MeasurableSpace Y] {σ : Measure X} [SFinite σ] {μ : Measure Y} [IsProbabilityMeasure μ]
    {Q : Set (X × Y)} (hQ : MeasurableSet Q) (hfin : (σ.prod μ) Q ≠ ⊤) {F : ℝ → X × Y → ℝ} {C W : ℝ}
    (hF : ∀ N, 0 < N → AEStronglyMeasurable (F N) (σ.prod μ)) (hC : ∀ N, 0 < N → ∀ q, ‖F N q‖ ≤ C)
    (hl : ∀ᵐ x ∂σ, ∀ S, MeasurableSet S → Tendsto (fun N => ∫ y in S, F N (x, y) ∂μ) atTop (𝓝 (μ.real S * W))) :
    Tendsto (fun N => ∫ q in Q, F N q ∂σ.prod μ) atTop (𝓝 ((σ.prod μ).real Q * W)) := by
  have hs : ∀ x, MeasurableSet (Prod.mk x ⁻¹' Q) := fun x => measurable_prodMk_left hQ
  have hint : Integrable (fun x => μ.real (Prod.mk x ⁻¹' Q)) σ := Measure.integrable_measure_prodMk_left hQ hfin
  have : IsFiniteMeasure ((σ.prod μ).restrict Q) := ⟨by rw [Measure.restrict_apply_univ]; exact hfin.lt_top⟩
  have hi : ∀ N, 0 < N → Integrable (Q.indicator (F N)) (σ.prod μ) := fun N hN =>
    (integrable_indicator_iff hQ).2 (Integrable.of_bound (hF N hN).restrict C (ae_of_all _ (hC N hN)))
  have e : ∀ N, 0 < N → ∫ q in Q, F N q ∂σ.prod μ = ∫ x, ∫ y in Prod.mk x ⁻¹' Q, F N (x, y) ∂μ ∂σ := fun N hN => by
    rw [← integral_indicator hQ, integral_prod _ (hi N hN)]
    refine integral_congr_ae (ae_of_all _ fun x => ?_)
    show _ = ∫ y in Prod.mk x ⁻¹' Q, F N (x, y) ∂μ
    rw [← integral_indicator (hs x)]; rfl
  have e2 : (σ.prod μ).real Q * W = ∫ x, μ.real (Prod.mk x ⁻¹' Q) * W ∂σ := by
    rw [integral_mul_const, measureReal_def, Measure.prod_apply hQ]
    congr 1
    exact (integral_toReal (measurable_measure_prodMk_left hQ).aemeasurable (ae_of_all _ fun x => measure_lt_top _ _)).symm
  rw [e2]
  refine Tendsto.congr' (f₁ := fun N => ∫ x, ∫ y in Prod.mk x ⁻¹' Q, F N (x, y) ∂μ ∂σ)
    ((eventually_gt_atTop 0).mono fun N hN => (e N hN).symm) ?_
  refine tendsto_integral_filter_of_dominated_convergence (fun x => C * μ.real (Prod.mk x ⁻¹' Q)) ?_ ?_ (hint.const_mul C)
    (hl.mono fun x hx => hx _ (hs x))
  · filter_upwards [eventually_gt_atTop 0] with N hN
    refine (hi N hN).aestronglyMeasurable.integral_prod_right'.congr (ae_of_all _ fun x => ?_)
    show _ = ∫ y in Prod.mk x ⁻¹' Q, F N (x, y) ∂μ
    rw [← integral_indicator (hs x)]; rfl
  · filter_upwards [eventually_gt_atTop 0] with N hN
    exact ae_of_all _ fun x => norm_setIntegral_le_of_norm_le_const (measure_lt_top _ _) fun y _ => hC N hN _

end MoT.S15A6
