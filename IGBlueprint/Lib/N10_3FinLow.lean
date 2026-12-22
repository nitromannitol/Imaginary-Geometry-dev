import IGBlueprint.Lib.N10_3FinAxis

/-!
# Node 10.3: the means do not drop in the limit

`move_unif`: near an interior point the means are close, uniformly over all scales. `low_of_est`: from `Est`
the mean at `y` is at most the limit of the means. `low_scaled`: the same at the corner along points
`ρ n • z n` when `z n` converges to a point for which `Est` holds.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology
open scoped NNReal ENNReal Classical

namespace IGBlueprint.Lib.N10_3Fin

open IGBlueprint
open IGBlueprint.Lib.N8_2Fin

attribute [local instance] CurveBorel.sphMetric CurveBorel.sph_secondCountable
  PathMeasurable.sph_borel
attribute [-instance] curveTopology

variable {k l r : ℝ} {y : ℝ × ℝ} {z : ℕ → ℝ × ℝ} {Φ : Curve → ℝ≥0∞} {M : ℝ≥0∞}

/-- **Uniformity over scales near an interior point.** -/
theorem move_unif (hk : ordinary k) (hl : -2 < l) (hr : -2 < r) (T : Test Φ M) {p : ℝ × ℝ} (hp : p ∈ Quad)
    {ε : ℝ≥0∞} (hε : 0 < ε) : ∀ᶠ q in 𝓝 p, ∀ ρ : ℝ, 0 < ρ →
      V k l r Φ (ρ * p.1, ρ * p.2) ≤ V k l r Φ (ρ * q.1, ρ * q.2) + ε := by
  by_contra hn
  obtain ⟨q, hq, hbad⟩ := exists_seq_forall_of_frequently
    ((not_eventually.1 hn).and_eventually (isOpen_quad.mem_nhds hp))
  simp only [not_forall, not_le] at hbad
  choose hb hQ using hbad
  choose ρ hρ hb using hb
  obtain ⟨δ, hδ, h⟩ := move hk hl hr hp.1 hp.2 (fun n => (hQ n).1) (fun n => (hQ n).2) hq
  have h1 : Tendsto (fun n => M * δ n) atTop (𝓝 0) := by
    simpa using ENNReal.Tendsto.const_mul hδ (.inr T.fin)
  obtain ⟨n, hn⟩ := (h1.eventually (gt_mem_nhds hε)).exists
  have h2 := h n (fun c => Φ (c.map (dilation (ρ n)))) M
    (T.meas.comp (N8_1Fin.measurable_dil (hρ n).ne')) fun c => T.bdd _
  rw [← scaled hk hp.1.le hp.2.le (hρ n) T.meas, ← scaled hk (hQ n).1.le (hQ n).2.le (hρ n) T.meas] at h2
  exact absurd (h2.trans (add_le_add le_rfl hn.le)) (not_le.2 (hb n))

theorem lsc_quad (hk : ordinary k) (hl : -2 < l) (hr : -2 < r) (T : Test Φ M) :
    LowerSemicontinuous (Quad.indicator (V k l r Φ)) := by
  intro p a ha
  by_cases hp : p ∈ Quad
  · rw [indicator_of_mem hp] at ha
    obtain ⟨ε, hε, h1⟩ : ∃ ε : ℝ≥0∞, 0 < ε ∧ a + ε < V k l r Φ p := by
      obtain ⟨b, h1, h2⟩ := exists_between ha
      refine ⟨b - a, tsub_pos_of_lt h1, ?_⟩
      rwa [add_tsub_cancel_of_le h1.le]
    filter_upwards [move_unif hk hl hr T hp hε, isOpen_quad.mem_nhds hp] with q hq hqQ
    rw [indicator_of_mem hqQ]
    have h2 := hq 1 one_pos
    simp only [one_mul] at h2
    have h3 : a + ε < V k l r Φ q + ε := h1.trans_le h2
    exact lt_of_add_lt_add_right h3
  · rw [indicator_of_notMem hp] at ha
    exact absurd ha not_lt_zero

/-- Small constants. -/
theorem small_const (hM : M ≠ ⊤) {ε : ℝ≥0∞} (hε : 0 < ε) :
    ∃ δ : ℝ≥0∞, 0 < δ ∧ 8 * (δ + M * δ) ≤ ε := by
  have h1 : Tendsto (fun η : ℝ≥0∞ => 8 * (η + M * η)) (𝓝 0) (𝓝 (8 * (0 + M * 0))) :=
    ENNReal.Tendsto.const_mul (tendsto_id.add (ENNReal.Tendsto.const_mul tendsto_id (.inr hM)))
      (.inr (by norm_num))
  simp only [mul_zero, add_zero] at h1
  obtain ⟨η, h3, h4⟩ := ((h1.eventually (gt_mem_nhds hε)).filter_mono nhdsWithin_le_nhds |>.and
    (self_mem_nhdsWithin : Ioi (0 : ℝ≥0∞) ∈ 𝓝[>] 0)).exists
  exact ⟨η, h4, h3.le⟩

/-- **The means along `z` from `Est`.** -/
theorem low_of_est (hk : ordinary k) (hl : -2 < l) (hr : -2 < r) (T : Test Φ M) (h1 : 0 ≤ y.1) (h2 : 0 ≤ y.2)
    (hz : ∀ n, 0 ≤ (z n).1 ∧ 0 ≤ (z n).2) (hE : Est k l r y z) {ε : ℝ≥0∞} (hε : 0 < ε) :
    ∀ᶠ n in atTop, V k l r Φ y ≤ V k l r Φ (z n) + ε := by
  obtain ⟨δ, hδ, hδε⟩ := small_const T.fin hε
  obtain ⟨r₀, h0, h0', hR⟩ := restart hk hl hr T hδ
  obtain ⟨t, ht⟩ := hE r₀ h0 h0' M δ T.fin hδ
  have hG : ∀ x, Quad.indicator (V k l r Φ) x ≤ M := fun x => by
    by_cases hx : x ∈ Quad
    · rw [indicator_of_mem hx]; exact V_le hk hx.1.le hx.2.le T.bdd
    · rw [indicator_of_notMem hx]; exact zero_le
  filter_upwards [ht.sms, ht.low _ (lsc_quad hk hl hr T) hG] with n a1 a2
  have b1 := (hR h1 h2 ht.pos ht.sq).1
  have b2 := (hR (hz n).1 (hz n).2 ht.pos ht.sq).2
  have b3 : ∫⁻ a, V k l r Φ (stt t a) ∂stageLaw k (U l r y) =
      ∫⁻ a, Quad.indicator (V k l r Φ) (stt t a) ∂stageLaw k (U l r y) :=
    lintegral_congr_ae (ht.int.mono fun a ha => (indicator_of_mem ha _).symm)
  have b4 : ∫⁻ a, Quad.indicator (V k l r Φ) (stt t a) ∂stageLaw k (U l r (z n)) ≤
      ∫⁻ a, V k l r Φ (stt t a) ∂stageLaw k (U l r (z n)) :=
    lintegral_mono fun a => indicator_le_self _ _ _
  rw [b3] at b1
  have c1 : δ + M * stageLaw k (U l r y) (Sm r₀ t)ᶜ ≤ δ + M * δ := by have := ht.sm; gcongr
  have c2 : δ + M * stageLaw k (U l r (z n)) (Sm r₀ t)ᶜ ≤ δ + M * δ := by gcongr
  calc V k l r Φ y ≤ (V k l r Φ (z n) + (δ + M * δ) + δ) + (δ + M * δ) :=
        b1.trans (add_le_add (a2.trans (add_le_add (b4.trans (b2.trans (add_le_add le_rfl c2))) le_rfl)) c1)
    _ ≤ V k l r Φ (z n) + 8 * (δ + M * δ) := by
        rw [show V k l r Φ (z n) + (δ + M * δ) + δ + (δ + M * δ) =
          V k l r Φ (z n) + (2 * (δ + M * δ) + δ) by ring]
        refine add_le_add le_rfl ((add_le_add le_rfl (le_add_right le_rfl : δ ≤ δ + M * δ)).trans ?_)
        rw [show 2 * (δ + M * δ) + (δ + M * δ) = 3 * (δ + M * δ) by ring]
        exact mul_le_mul_left (by norm_num) _
    _ ≤ _ := add_le_add le_rfl hδε

/-! ### The corner -/

/-- The restart at a small time, seen at the scale `ρ`. -/
theorem restart_scaled (hk : ordinary k) (hl : -2 < l) (hr : -2 < r) (T : Test Φ M) {ε : ℝ≥0∞} (hε : 0 < ε) :
    ∃ r₀ : ℝ, 0 < r₀ ∧ r₀ < 1 ∧ ∀ {p : ℝ × ℝ} {t : ℝ≥0} {ρ : ℝ}, 0 ≤ p.1 → 0 ≤ p.2 → 0 < t →
      √(t : ℝ) ≤ r₀ → 0 < ρ → ρ ≤ 1 →
      ∫⁻ a, V k l r Φ (ρ * (stt t a).1, ρ * (stt t a).2) ∂stageLaw k (U l r p) ≤
        V k l r Φ (ρ * p.1, ρ * p.2) + (ε + M * stageLaw k (U l r p) (Sm r₀ t)ᶜ) := by
  obtain ⟨r₀, h0, h0', hR⟩ := restart hk hl hr T hε
  refine ⟨r₀, h0, h0', fun {p t ρ} h1 h2 ht hst hρ hρ1 => ?_⟩
  set s : ℝ≥0 := (tf ρ)⁻¹ * t with hs
  have hs0 : 0 < s := mul_pos (inv_pos.2 (pos_iff_ne_zero.2 (tf_ne hρ))) ht
  have hts : tf ρ * s = t := by rw [hs, ← mul_assoc, mul_inv_cancel₀ (tf_ne hρ), one_mul]
  have hts1 : t = tf ρ * s := hts.symm
  have h3 : (s : ℝ) = ρ ^ 2 * t := by
    rw [hs, NNReal.coe_mul, NNReal.coe_inv, tf, Real.coe_toNNReal _ (by positivity), inv_pow, inv_inv]
  have hss : √(s : ℝ) ≤ r₀ := by
    refine (Real.sqrt_le_sqrt ?_).trans hst
    rw [h3]
    exact mul_le_of_le_one_left t.2 (pow_le_one₀ hρ.le hρ1)
  have h1' := mul_nonneg hρ.le h1
  have h2' := mul_nonneg hρ.le h2
  have h4 := (hR (y := (ρ * p.1, ρ * p.2)) h1' h2' hs0 hss).2
  have hmeas := (markov_both (y := (ρ * p.1, ρ * p.2)) hk hl hr h1' h2' hs0 T.meas).2
  have hsm := N61_1.measurable_sdil (tf_ne hρ)
  rw [← map_sdil_tf hk.1 h1 h2 hρ] at h4 hmeas
  rw [lintegral_map' hmeas hsm.aemeasurable,
    Measure.map_apply hsm (measurableSet_sm r₀ s).compl] at h4
  simp only [stt_tf hρ, hts] at h4
  refine h4.trans (add_le_add le_rfl (add_le_add le_rfl (mul_le_mul_right ?_ M)))
  refine measure_mono_ae ?_
  filter_upwards [ae_cont hk (legal_U hl hr h1 h2)] with a ha h5 h6
  refine h5 (show oA s 1 (N61_1.sdil (tf ρ) a).W ≤ r₀ from oA_le fun u hu => ?_)
  have h7 : (N61_1.sdil (tf ρ) a).W u = ρ * a.W (tf ρ * u) := by
    show (√(tf ρ : ℝ))⁻¹ * a.W (tf ρ * u) = _
    rw [sqrt_tf hρ]
  have h8 : tf ρ * u ≤ t := by rw [← hts]; exact mul_le_mul_right hu _
  refine (m1_mono ?_).trans ((le_oA (h := 1) ha.1 h8).trans h6)
  rw [h7, one_mul, one_mul, abs_mul, abs_of_pos hρ]
  exact mul_le_of_le_one_left (abs_nonneg _) hρ1

/-- **The corner along `ρ n • z n`.** -/
theorem low_scaled (hk : ordinary k) (hl : -2 < l) (hr : -2 < r) (T : Test Φ M)
    (h1 : 0 ≤ y.1) (h2 : 0 ≤ y.2) (hz : ∀ n, 0 ≤ (z n).1 ∧ 0 ≤ (z n).2) (hE : Est k l r y z)
    {ρ : ℕ → ℝ} (hρ0 : ∀ n, 0 < ρ n) (hρ : Tendsto ρ atTop (𝓝 0)) {ε : ℝ≥0∞} (hε : 0 < ε) :
    ∀ᶠ n in atTop, V k l r Φ (0, 0) ≤ V k l r Φ (ρ n * (z n).1, ρ n * (z n).2) + ε := by
  obtain ⟨δ, hδ, hδε⟩ := small_const T.fin hε
  obtain ⟨r₀, h0, h0', hR⟩ := restart_scaled hk hl hr T hδ
  obtain ⟨t, ht⟩ := hE r₀ h0 h0' M δ T.fin hδ
  have hP := isProb_stage hk.1 (ordered_U (α := l) (β := r) h1 h2)
  set v := V k l r Φ (0, 0) with hv
  have hvM : v ≤ M := V_le hk le_rfl le_rfl T.bdd
  set O : ℕ → Set (ℝ × ℝ) := fun N =>
    interior {p | ∀ n ≥ N, v ≤ V k l r Φ (ρ n * p.1, ρ n * p.2) + 2 * δ} with hO
  have hOmono : Monotone O := fun N N' h => interior_mono fun p hp n hn => hp n (h.trans hn)
  have hcov : ∀ p ∈ Quad, ∃ N, p ∈ O N := fun p hp => by
    have e1 := low_of_est hk hl hr T (y := (0, 0)) le_rfl le_rfl
      (fun n => ⟨(mul_pos (hρ0 n) hp.1).le, (mul_pos (hρ0 n) hp.2).le⟩)
      (est_ray hk hl hr hp.1 hp.2 hρ0 hρ) hδ
    obtain ⟨N, hN⟩ := eventually_atTop.1 e1
    refine ⟨N, mem_interior_iff_mem_nhds.2 ?_⟩
    filter_upwards [move_unif hk hl hr T hp hδ] with q hq n hn
    refine (hN n hn).trans ((add_le_add (hq _ (hρ0 n)) le_rfl).trans (le_of_eq ?_))
    ring
  have hmO : ∀ N, MeasurableSet {a : Stage | stt t a ∈ O N} := fun N =>
    measurable_stt t isOpen_interior.measurableSet
  have hint : ∀ (N : ℕ) (P : Measure Stage), ∫⁻ a, (O N).indicator (fun _ => v) (stt t a) ∂P =
      v * P {a | stt t a ∈ O N} := fun N P => by
    rw [← lintegral_indicator_const (hmO N)]
    rfl
  obtain ⟨N, hN⟩ : ∃ N, v ≤ v * stageLaw k (U l r y) {a | stt t a ∈ O N} + δ := by
    have e1 : Tendsto (fun N => stageLaw k (U l r y) {a | stt t a ∈ O N}) atTop
        (𝓝 (stageLaw k (U l r y) (⋃ N, {a | stt t a ∈ O N}))) :=
      tendsto_measure_iUnion_atTop fun N N' h a ha => hOmono h ha
    have e2 : stageLaw k (U l r y) (⋃ N, {a | stt t a ∈ O N}) = 1 := by
      rw [prob_compl_eq_zero_iff (MeasurableSet.iUnion hmO) |>.symm]
      refine measure_mono_null (fun a ha => ?_) (ae_iff.1 ht.int)
      intro h
      obtain ⟨N, hN⟩ := hcov _ h
      exact ha (mem_iUnion.2 ⟨N, hN⟩)
    rw [e2] at e1
    have e3 := ENNReal.Tendsto.const_mul e1 (a := v) (.inr (ne_top_of_le_ne_top T.fin hvM))
    rw [mul_one] at e3
    obtain ⟨N, hN⟩ := ((ENNReal.tendsto_nhds (ne_top_of_le_ne_top T.fin hvM)).1 e3 δ hδ).exists
    exact ⟨N, tsub_le_iff_right.1 hN.1⟩
  have hlsc : LowerSemicontinuous ((O N).indicator fun _ => v) :=
    isOpen_interior.lowerSemicontinuous_indicator zero_le
  have hb : ∀ x, (O N).indicator (fun _ => v) x ≤ M := fun x =>
    (indicator_le_self' (fun _ _ => zero_le) x).trans hvM
  filter_upwards [ht.sms, ht.low _ hlsc hb, eventually_ge_atTop N,
    hρ.eventually (gt_mem_nhds zero_lt_one)] with n a1 a2 a3 a4
  have hPn := isProb_stage hk.1 (ordered_U (α := l) (β := r) (hz n).1 (hz n).2)
  rw [hint] at a2
  have b1 := hR (hz n).1 (hz n).2 ht.pos ht.sq (hρ0 n) a4.le
  have b2 : ∫⁻ a, (O N).indicator (fun _ => v) (stt t a) ∂stageLaw k (U l r (z n)) ≤
      ∫⁻ a, V k l r Φ (ρ n * (stt t a).1, ρ n * (stt t a).2) ∂stageLaw k (U l r (z n)) + 2 * δ := by
    have e1 : ∫⁻ _, 2 * δ ∂stageLaw k (U l r (z n)) = 2 * δ := by
      rw [lintegral_const, measure_univ, mul_one]
    rw [← e1, ← lintegral_add_right _ measurable_const]
    refine lintegral_mono fun a => ?_
    by_cases ha : stt t a ∈ O N
    · rw [indicator_of_mem ha]
      exact interior_subset ha n a3
    · rw [indicator_of_notMem ha]; exact zero_le
  have c2 : δ + M * stageLaw k (U l r (z n)) (Sm r₀ t)ᶜ ≤ δ + M * δ := by gcongr
  set u := V k l r Φ (ρ n * (z n).1, ρ n * (z n).2) with hu
  calc v ≤ (u + (δ + M * δ) + 2 * δ + δ) + δ := hN.trans (add_le_add (a2.trans (add_le_add
        (b2.trans (add_le_add (b1.trans (add_le_add le_rfl c2)) le_rfl)) le_rfl)) le_rfl)
    _ ≤ u + 8 * (δ + M * δ) := by
        rw [show u + (δ + M * δ) + 2 * δ + δ + δ = u + (δ + M * δ + 4 * δ) by ring]
        refine add_le_add le_rfl ((add_le_add le_rfl
          (mul_le_mul_right (le_add_right le_rfl : δ ≤ δ + M * δ) 4)).trans ?_)
        rw [show (δ + M * δ) + 4 * (δ + M * δ) = 5 * (δ + M * δ) by ring]
        exact mul_le_mul_left (by norm_num) _
    _ ≤ _ := add_le_add le_rfl hδε

end IGBlueprint.Lib.N10_3Fin
