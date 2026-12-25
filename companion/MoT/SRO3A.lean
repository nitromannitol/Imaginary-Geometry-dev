import MoT.S06O2V

/-!
# SRO3, lemmas: the maps from paths and lateral field to fields are measurable

The radial part `X(log |z|) - Q log |z|` is almost surely locally integrable, also at `0`, because the
paths have at most cubic growth. Off a null set the pairing with a test is then a parameter integral.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped NNReal ENNReal Real Classical

namespace MoT.SRO3

open MoT.S06O2

theorem firstHit_good {v : ℝ} (hv : 0 ≤ v) (d : ℝ) {b : TwoSided} (hb : GoodTwo b) :
    GoodPath (firstHit v d b) := by
  obtain ⟨hc0, C', hC', hc⟩ := condPos_good (v := v) (d := d) hv hb.2.1
  obtain ⟨h0, C, hC, h⟩ := hb.1
  have hs := Real.sqrt_nonneg v
  have e : firstHit v d b = fun x => if 0 ≤ x then (fun t : ℝ≥0 => √v * b.1 t + d * t) x.toNNReal else
      (fun t => -condPos v d b.2.1 t) (-x).toNNReal := by
    funext x; unfold firstHit
    split_ifs with hx
    · simp only [Real.coe_toNNReal _ hx]
    · rfl
  rw [e]
  refine glue_good (r := fun t : ℝ≥0 => √v * b.1 t + d * t) (l := fun t => -condPos v d b.2.1 t)
    (by fun_prop) (continuous_condPos _ _ _).neg (by simp [h0]) (by simp [hc0])
    ⟨√v * C + |d|, by positivity, fun t => ?_⟩ ⟨C', hC', fun t => by rw [abs_neg]; exact hc t⟩
  have ht : (0 : ℝ) ≤ t := t.2
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul, abs_mul, abs_of_nonneg hs, abs_of_nonneg ht, add_mul, mul_assoc]
  have : (t : ℝ) ≤ (1 + t) ^ 3 := by nlinarith [pow_nonneg ht 3, pow_nonneg ht 2]
  gcongr
  exact h t

theorem hat_good {v : ℝ} (hv : 0 ≤ v) (c : ℝ) {b : TwoSided} (hb : GoodTwo b) :
    GoodPath (hat v c b) := by
  obtain ⟨h0, C, hC, h⟩ := condPos_good (v := v) (d := c) hv hb.2.1
  obtain ⟨h0', C', hC', h'⟩ := condPos_good (v := v) (d := c) hv hb.2.2
  exact glue_good (r := fun t => -condPos v c b.2.2 t) (l := fun t => -condPos v c b.2.1 t)
    (continuous_condPos _ _ _).neg (continuous_condPos _ _ _).neg (by simp [h0']) (by simp [h0])
    ⟨C', hC', fun t => by rw [abs_neg]; exact h' t⟩ ⟨C, hC, fun t => by rw [abs_neg]; exact h t⟩

theorem GoodPath.add_const {X : ℝ → ℝ} (h : GoodPath X) (m : ℝ) : GoodPath fun x => m + X x := by
  obtain ⟨hX, C, hC, hb⟩ := h
  refine ⟨continuous_const.add hX, C + |m|, by positivity, fun x => (abs_add_le _ _).trans ?_⟩
  have h1 : 1 ≤ (1 + |x|) ^ 3 := one_le_pow₀ (by linarith [abs_nonneg x])
  nlinarith [hb x, abs_nonneg m]

/-- The radial part of the field. -/
def rad (γ : ℝ) (X : ℝ → ℝ) (z : ℂ) : ℝ := X (Real.log ‖z‖) - Q γ * Real.log ‖z‖

theorem cube_le_exp {x : ℝ} (hx : 0 ≤ x) : (1 + x) ^ 3 ≤ 27 * Real.exp x := by
  have h : 1 + x ≤ 3 * Real.exp (x / 3) := by linarith [Real.add_one_le_exp (x / 3)]
  have e : Real.exp (x / 3) ^ 3 = Real.exp x := by rw [← Real.exp_nat_mul]; congr 1; push_cast; ring
  calc (1 + x) ^ 3 ≤ (3 * Real.exp (x / 3)) ^ 3 := pow_le_pow_left₀ (by linarith) h 3
    _ = 27 * Real.exp x := by rw [mul_pow, e]; norm_num

theorem exp_abs_log_le {r : ℝ} (hr : 0 < r) : Real.exp |Real.log r| ≤ r + r⁻¹ := by
  have := inv_pos.2 hr
  rcases abs_cases (Real.log r) with ⟨h, -⟩ | ⟨h, -⟩ <;> rw [h]
  · rw [Real.exp_log hr]; linarith
  · rw [Real.exp_neg, Real.exp_log hr]; linarith

theorem locInt_inv : LocallyIntegrable fun z : ℂ => ‖z‖⁻¹ := by
  intro x
  refine ⟨Metric.ball 0 (‖x‖ + 1), Metric.isOpen_ball.mem_nhds (by simp), ?_⟩
  rw [← integrable_indicator_iff Metric.isOpen_ball.measurableSet]
  set R := ‖x‖ + 1
  have e : (Metric.ball (0 : ℂ) R).indicator (fun z : ℂ => ‖z‖⁻¹) =
      fun z : ℂ => (Iio R).indicator (fun r : ℝ => r⁻¹) ‖z‖ := by
    funext z
    simp only [indicator, Metric.mem_ball, dist_zero_right, mem_Iio]
  rw [e, integrable_fun_norm_addHaar volume (f := (Iio R).indicator fun r : ℝ => r⁻¹), Complex.finrank_real_complex]
  have h1 : IntegrableOn ((Iio R).indicator fun _ : ℝ => (1 : ℝ)) (Ioi 0) := by
    rw [integrableOn_indicator_iff measurableSet_Iio, Iio_inter_Ioi]
    exact integrableOn_const (by simp)
  refine h1.congr_fun (fun r hr => ?_) measurableSet_Ioi
  have hr' : r ≠ 0 := (mem_Ioi.1 hr).ne'
  by_cases h : r ∈ Iio R
  · simp only [indicator_of_mem h, smul_eq_mul]; field_simp; try norm_num
  · simp only [indicator_of_notMem h, smul_zero]

theorem measurable_rad (γ : ℝ) {X : ℝ → ℝ} (hX : Measurable X) : Measurable (rad γ X) := by
  unfold rad
  have : Measurable fun z : ℂ => Real.log ‖z‖ := Real.measurable_log.comp measurable_norm
  exact (hX.comp this).sub (this.const_mul _)

theorem locInt_rad (γ : ℝ) {X : ℝ → ℝ} (h : GoodPath X) : LocallyIntegrable (rad γ X) := by
  obtain ⟨hX, C, hC, hb⟩ := h
  have hg : LocallyIntegrable fun z : ℂ => (C + |Q γ|) * 27 * (‖z‖ + ‖z‖⁻¹) := by
    have := (continuous_norm (E := ℂ)).locallyIntegrable (μ := volume) |>.add locInt_inv
    exact this.smul ((C + |Q γ|) * 27)
  refine hg.mono (measurable_rad γ hX.measurable).aestronglyMeasurable ?_
  have h0 : ∀ᵐ z : ℂ, z ≠ 0 := by simp [ae_iff]
  filter_upwards [h0] with z hz
  have hr := norm_pos_iff.2 hz
  set x := Real.log ‖z‖ with hx
  have h1 : (1 + |x|) ^ 3 ≤ 27 * (‖z‖ + ‖z‖⁻¹) :=
    (cube_le_exp (abs_nonneg x)).trans (mul_le_mul_of_nonneg_left (exp_abs_log_le hr) (by norm_num))
  have h2 : |x| ≤ (1 + |x|) ^ 3 := by
    nlinarith [abs_nonneg x, pow_nonneg (abs_nonneg x) 3, pow_nonneg (abs_nonneg x) 2]
  have h3 : |rad γ X z| ≤ (C + |Q γ|) * (1 + |x|) ^ 3 := by
    refine (abs_sub _ _).trans ?_
    rw [abs_mul, add_mul]
    exact add_le_add (hb x) (mul_le_mul_of_nonneg_left h2 (abs_nonneg _))
  rw [Real.norm_eq_abs, Real.norm_eq_abs]
  refine h3.trans (le_trans ?_ (le_abs_self _))
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left h1 (by positivity)

theorem radField_eval {U : Window} (γ : ℝ) {X : ℝ → ℝ} (h : GoodPath X) (Y : Fld U) (φ : Test U) :
    radField γ X Y φ = Y φ + ∫ z, rad γ X z * φ z := by
  show Y φ + regular U (rad γ X) φ = _
  rw [Lib.N25_2.regular_apply ((locInt_rad γ h).locallyIntegrableOn _)]

theorem integrable_rad {U : Window} (γ : ℝ) {X : ℝ → ℝ} (h : GoodPath X) (φ : Test U) :
    Integrable fun z => rad γ X z * φ z := by
  have := (locInt_rad γ h).integrable_smul_right_of_hasCompactSupport φ.continuous φ.hasCompactSupport
  simpa only [smul_eq_mul] using this

/-- The field is a measurable function of a random good path and a random lateral field. -/
theorem aemeasurable_radField {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} {U : Window} (γ : ℝ)
    {X : Ω → ℝ → ℝ} {Y : Ω → Fld U} (hX : Measurable fun p : Ω × ℝ => X p.1 p.2) (hY : Measurable Y)
    (hg : ∀ᵐ ω ∂P, GoodPath (X ω)) : AEMeasurable (fun ω => radField γ (X ω) (Y ω)) P := by
  obtain ⟨G, hG, hGm, hG0⟩ := ae_iff_exists_measurableSet_conull hg
  refine ⟨fun ω => if ω ∈ G then radField γ (X ω) (Y ω) else 0, ?_, ?_⟩
  · refine LQGMetric.measurable_distOn_iff.2 fun φ => ?_
    have e : (fun ω => (if ω ∈ G then radField γ (X ω) (Y ω) else 0 : Fld U) φ) =
        fun ω => if ω ∈ G then Y ω φ + ∫ z, rad γ (X ω) z * φ z else 0 := by
      funext ω
      by_cases h : ω ∈ G
      · simp only [h, ite_true]; exact radField_eval γ (hG ω h) _ _
      · simp only [h, ite_false]; rfl
    rw [e]
    refine Measurable.ite hGm (((LQGMetric.measurable_distOn_apply φ).comp hY).add ?_) measurable_const
    have hl : Measurable fun p : Ω × ℂ => Real.log ‖p.2‖ :=
      Real.measurable_log.comp measurable_snd.norm
    have hr : Measurable fun p : Ω × ℂ => rad γ (X p.1) p.2 * φ p.2 :=
      ((hX.comp (measurable_fst.prodMk hl)).sub (hl.const_mul _)).mul
        (φ.continuous.measurable.comp measurable_snd)
    exact (hr.stronglyMeasurable.integral_prod_right' (ν := volume)).measurable
  · filter_upwards [hG0] with ω h
    rw [ite_eq_left h]

theorem ae_good_sample {U : Window} (G : ℂ → ℂ → ℝ) : ∀ᵐ p ∂fieldSample U G, GoodTwo p.1 :=
  Measure.quasiMeasurePreserving_fst.ae ae_goodTwo

theorem aemeasurable_firstHit {U : Window} (G : ℂ → ℂ → ℝ) (γ : ℝ) {v : ℝ} (hv : 0 ≤ v) (d : ℝ) :
    AEMeasurable (fun p : TwoSided × Fld U => radField γ (firstHit v d p.1) p.2) (fieldSample U G) :=
  aemeasurable_radField (X := fun p : TwoSided × Fld U => firstHit v d p.1) γ
    ((measurable_firstHit v d).comp (measurable_fst.fst.prodMk measurable_snd)) measurable_snd
    ((ae_good_sample G).mono fun _ h => firstHit_good hv d h)

theorem ae_good_bead {U : Window} (G : ℂ → ℂ → ℝ) (v c : ℝ) :
    ∀ᵐ p ∂(fieldSample U G).prod (maxInt v c), GoodTwo p.1.1 :=
  Measure.quasiMeasurePreserving_fst.ae (ae_good_sample G)

theorem aemeasurable_beadOf {U : Window} (G : ℂ → ℂ → ℝ) (γ : ℝ) {v : ℝ} (hv : 0 ≤ v) (c : ℝ) :
    AEMeasurable (beadOf γ c (U := U) v) ((fieldSample U G).prod (maxInt v c)) :=
  aemeasurable_radField (X := fun p : (TwoSided × Fld U) × ℝ => fun x => p.2 + hat v c p.1.1 x) γ
    (measurable_fst.snd.add
      ((measurable_hat v c).comp (measurable_fst.fst.fst.prodMk measurable_snd)))
    measurable_fst.snd ((ae_good_bead G v c).mono fun _ h => GoodPath.add_const (hat_good hv c h) _)

end MoT.SRO3
