import IGBlueprint.Lib.N21_2FinPush
import IGBlueprint.Lib.N25_6WindowReadMeas
import IGBlueprint.Lib.N76_1FinRefl
import Mathlib

/-!
# 3.A10b, part A: one test read from the area at one scale

`Jt τ e ε m = ∫ τ(w) (γ⁻¹ log m(B_ε(w)) - e(w)) dw`. It is a Borel function of the measure `m` (`meas_Jt`), and if `m` is multiplied by
`e^{γu}` it changes by `∫ τ u` in the limit `ε → 0` (`Jt_add`; text: "the log changes, for a continuous addition, by a value between the
minimum and maximum of the addition on the small ball").
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped NNReal ENNReal Real Classical

namespace MoT.S03A10B

/-- The mass of a ball is jointly Borel in the measure and the centre, for all measures. -/
theorem meas_ball (ε : ℝ) : Measurable fun p : Measure ℂ × ℂ => p.1 (Metric.ball p.2 ε) := by
  let d : ℕ → ℂ := TopologicalSpace.denseSeq ℂ
  let D : ℕ × ℕ → Set ℂ := fun i => Metric.closedBall (d i.1) (1 / ((i.2 : ℝ) + 1))
  let c : ℕ × ℕ → Set ℂ := fun i => {w | dist (d i.1) w + 1 / ((i.2 : ℝ) + 1) < ε}
  have hc : ∀ i, MeasurableSet (c i) := fun i =>
    (isOpen_lt ((continuous_const.dist continuous_id).add continuous_const) continuous_const).measurableSet
  have hb : ∀ w, Metric.ball w ε = ⋃ s : Finset (ℕ × ℕ), ⋃ i ∈ s.filter (fun i => w ∈ c i), D i := fun w => by
    ext z
    simp only [mem_iUnion, Finset.mem_filter, exists_prop]
    constructor
    · intro hz
      have h1 : 0 < ε - dist z w := by have := Metric.mem_ball.1 hz; linarith
      obtain ⟨k, hk⟩ := exists_nat_one_div_lt (half_pos h1)
      obtain ⟨n, hn⟩ := (TopologicalSpace.denseRange_denseSeq ℂ).exists_dist_lt z (Nat.one_div_pos_of_nat (α := ℝ) (n := k))
      refine ⟨{(n, k)}, (n, k), ⟨Finset.mem_singleton_self _, ?_⟩, hn.le⟩
      show dist (d n) w + 1 / ((k : ℝ) + 1) < ε
      have h2 := dist_triangle (d n) z w
      have h3 : dist (d n) z < 1 / ((k : ℝ) + 1) := by rw [dist_comm]; exact hn
      linarith
    · rintro ⟨s, i, ⟨-, hi⟩, hz⟩
      have h1 : dist z (d i.1) ≤ 1 / ((i.2 : ℝ) + 1) := hz
      have h2 : dist (d i.1) w + 1 / ((i.2 : ℝ) + 1) < ε := hi
      have h3 := dist_triangle z (d i.1) w
      exact Metric.mem_ball.2 (by linarith)
  have e : (fun p : Measure ℂ × ℂ => p.1 (Metric.ball p.2 ε)) =
      fun p => ⨆ s : Finset (ℕ × ℕ), p.1 (⋃ i ∈ s.filter (fun i => p.2 ∈ c i), D i) := by
    funext p
    rw [hb p.2]
    refine Directed.measure_iUnion (Monotone.directed_le fun s t hst => ?_)
    exact biUnion_mono (fun i hi => by
      have hi' := Finset.mem_filter.1 hi
      exact Finset.mem_filter.2 ⟨hst hi'.1, hi'.2⟩) fun _ _ => subset_rfl
  rw [e]
  refine Measurable.iSup fun s => ?_
  have h1 : Measurable fun w : ℂ => s.filter fun i => w ∈ c i := by
    refine measurable_to_countable' fun t => ?_
    have e2 : (fun w : ℂ => s.filter fun i => w ∈ c i) ⁻¹' {t} = ⋂ i, {w | (i ∈ s ∧ w ∈ c i) ↔ i ∈ t} := by
      ext w
      simp only [mem_preimage, mem_singleton_iff, Finset.ext_iff, Finset.mem_filter, mem_iInter, mem_ofPred_eq]
    rw [e2]
    refine MeasurableSet.iInter fun i => ?_
    by_cases h1 : i ∈ s <;> by_cases h2 : i ∈ t <;> simp only [h1, h2, true_and, false_and, iff_true, iff_false, iff_self]
    · exact hc i
    · exact (hc i).compl
    · exact MeasurableSet.const _
    · exact MeasurableSet.const _
  have h2 : Measurable fun q : Measure ℂ × Finset (ℕ × ℕ) => q.1 (⋃ i ∈ q.2, D i) :=
    measurable_from_prod_countable_left fun t =>
      Measure.measurable_coe (Finset.measurableSet_biUnion _ fun i _ => Metric.isClosed_closedBall.measurableSet)
  exact h2.comp (measurable_fst.prodMk (h1.comp measurable_snd))

/-- One test read from the measure `m` at the scale `ε`, with the deterministic normalization `e`. -/
def Jt (γ : ℝ) (τ e : ℂ → ℝ) (ε : ℝ) (m : Measure ℂ) : ℝ :=
  ∫ w, τ w * (γ⁻¹ * Real.log (m (Metric.ball w ε)).toReal - e w)

theorem meas_Jt (γ : ℝ) {τ e : ℂ → ℝ} (hτ : Measurable τ) (he : Measurable e) (ε : ℝ) : Measurable (Jt γ τ e ε) := by
  have h1 : Measurable fun p : Measure ℂ × ℂ => τ p.2 * (γ⁻¹ * Real.log (p.1 (Metric.ball p.2 ε)).toReal - e p.2) :=
    (hτ.comp measurable_snd).mul
      ((measurable_const.mul (Real.measurable_log.comp (meas_ball ε).ennreal_toReal)).sub (he.comp measurable_snd))
  exact (h1.stronglyMeasurable.integral_prod_right').measurable

/-- `m` is finite on compact sets of `U` and positive on its open sets. -/
def Pos (U : Set ℂ) (m : Measure ℂ) : Prop :=
  (∀ K, IsCompact K → K ⊆ U → m K < ⊤) ∧ ∀ B ⊆ U, IsOpen B → B.Nonempty → 0 < m B

/-- The integrand is bounded on the support of the test. -/
theorem int_Jt {γ : ℝ} {U : Set ℂ} {m : Measure ℂ} (hm : Pos U m) {τ e : ℂ → ℝ} (hτ : Continuous τ) (hc : HasCompactSupport τ)
    (he : Measurable e) {C : ℝ} (heC : ∀ w, |e w| ≤ C) {ε : ℝ} (hε : 0 < ε) (hU : Metric.cthickening ε (tsupport τ) ⊆ U) :
    Integrable fun w => τ w * (γ⁻¹ * Real.log (m (Metric.ball w ε)).toReal - e w) := by
  have hKc : IsCompact (tsupport τ) := hc
  have hK' := hKc.cthickening (r := ε)
  have hle : ∀ w ∈ tsupport τ, Metric.ball w ε ⊆ Metric.cthickening ε (tsupport τ) := fun w hw z hz =>
    Metric.mem_cthickening_of_dist_le z w ε _ hw (Metric.mem_ball.1 hz).le
  obtain ⟨t, ht, hcov⟩ := hKc.elim_nhds_subcover (fun w => Metric.ball w (ε / 2)) fun w _ => Metric.ball_mem_nhds w (half_pos hε)
  obtain ⟨b, hb0, hb⟩ : ∃ b : ℝ, 0 < b ∧ ∀ w ∈ tsupport τ, b ≤ (m (Metric.ball w ε)).toReal := by
    have hfin : ∀ x ∈ tsupport τ, ∀ r ≤ ε, m (Metric.ball x r) < ⊤ := fun x hx r hr =>
      (measure_mono ((Metric.ball_subset_ball hr).trans (hle x hx))).trans_lt (hm.1 _ hK' hU)
    have hpos : ∀ x ∈ t, 0 < (m (Metric.ball x (ε / 2))).toReal := fun x hx =>
      ENNReal.toReal_pos (hm.2 _ ((Metric.ball_subset_ball (by linarith)).trans ((hle x (ht x hx)).trans hU)) Metric.isOpen_ball
        ⟨x, Metric.mem_ball_self (half_pos hε)⟩).ne' (hfin x (ht x hx) _ (by linarith)).ne
    have h1 : ∃ b : ℝ, 0 < b ∧ ∀ x ∈ t, b ≤ (m (Metric.ball x (ε / 2))).toReal := by
      rcases t.eq_empty_or_nonempty with h0 | h0
      · exact ⟨1, one_pos, by simp [h0]⟩
      · obtain ⟨x, hx, hmin⟩ := t.exists_min_image (fun x => (m (Metric.ball x (ε / 2))).toReal) h0
        exact ⟨_, hpos x hx, hmin⟩
    obtain ⟨b, hb0, hb⟩ := h1
    refine ⟨b, hb0, fun w hw => ?_⟩
    obtain ⟨x, hx, hwx⟩ := mem_iUnion₂.1 (hcov hw)
    refine (hb x hx).trans (ENNReal.toReal_mono (hfin w hw ε le_rfl).ne (measure_mono fun z hz => ?_))
    have h2 := dist_triangle z x w
    have h3 := Metric.mem_ball.1 hz
    have h4 := Metric.mem_ball'.1 hwx
    exact Metric.mem_ball.2 (by linarith)
  set M := (m (Metric.cthickening ε (tsupport τ))).toReal with hM
  have hbM : ∀ w ∈ tsupport τ, (m (Metric.ball w ε)).toReal ≤ M := fun w hw =>
    ENNReal.toReal_mono (hm.1 _ hK' hU).ne (measure_mono (hle w hw))
  obtain ⟨A, hA⟩ := hc.exists_bound_of_continuous hτ
  have hmeas : Measurable fun w => τ w * (γ⁻¹ * Real.log (m (Metric.ball w ε)).toReal - e w) :=
    hτ.measurable.mul ((measurable_const.mul (Real.measurable_log.comp
      ((meas_ball ε).comp (measurable_const.prodMk measurable_id)).ennreal_toReal)).sub he)
  have hon : IntegrableOn (fun w => τ w * (γ⁻¹ * Real.log (m (Metric.ball w ε)).toReal - e w)) (tsupport τ) := by
    refine Measure.integrableOn_of_bounded (M := A * (|γ⁻¹| * (|Real.log b| + |Real.log M|) + C)) hKc.measure_lt_top.ne
      hmeas.aestronglyMeasurable ((ae_restrict_iff' hKc.measurableSet).2 (ae_of_all _ fun w hw => ?_))
    have h1 : Real.log b ≤ Real.log (m (Metric.ball w ε)).toReal := Real.log_le_log hb0 (hb w hw)
    have h2 : Real.log (m (Metric.ball w ε)).toReal ≤ Real.log M := Real.log_le_log (hb0.trans_le (hb w hw)) (hbM w hw)
    have h3 : |Real.log (m (Metric.ball w ε)).toReal| ≤ |Real.log b| + |Real.log M| := by
      rw [abs_le]
      exact ⟨by linarith [neg_abs_le (Real.log b), abs_nonneg (Real.log M)], by linarith [le_abs_self (Real.log M), abs_nonneg (Real.log b)]⟩
    rw [norm_mul]
    refine mul_le_mul (hA w) ?_ (norm_nonneg _) ((norm_nonneg _).trans (hA w))
    refine (norm_sub_le _ _).trans (add_le_add ?_ (heC w))
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_left h3 (norm_nonneg _)
  refine hon.integrable_of_forall_notMem_eq_zero fun z hz => ?_
  rw [image_eq_zero_of_notMem_tsupport hz, zero_mul]

/-- **A continuous addition.** The measure is multiplied by `e^{γu}`; the reading changes by `∫ τ u` in the limit. -/
theorem Jt_add {γ : ℝ} (hγ : 0 < γ) {U : Set ℂ} (hU : IsOpen U) {m : Measure ℂ} (hm : Pos U m) {u : ℂ → ℝ} (hu : ContinuousOn u U)
    (hm' : Pos U (m.withDensity fun z => ENNReal.ofReal (Real.exp (γ * u z)))) {τ : ℂ → ℝ} (hτ : Continuous τ)
    (hc : HasCompactSupport τ) (hs : tsupport τ ⊆ U) {e : ℕ → ℂ → ℝ} {ε : ℕ → ℝ} (he : ∀ j, Measurable (e j))
    (heC : ∀ j, ∃ C, ∀ w, |e j w| ≤ C) (hε0 : ∀ j, 0 < ε j) (hε : Tendsto ε atTop (𝓝 0)) {a : ℝ}
    (h : Tendsto (fun j => Jt γ τ (e j) (ε j) m) atTop (𝓝 a)) :
    Tendsto (fun j => Jt γ τ (e j) (ε j) (m.withDensity fun z => ENNReal.ofReal (Real.exp (γ * u z)))) atTop
      (𝓝 (a + ∫ w, u w * τ w)) := by
  have hKc : IsCompact (tsupport τ) := hc
  set m' := m.withDensity fun z => ENNReal.ofReal (Real.exp (γ * u z)) with hm'd
  obtain ⟨δ, hδ, hδU⟩ := hKc.exists_cthickening_subset_open hU hs
  have hK' := hKc.cthickening (r := δ)
  have hui : Integrable fun w => τ w * u w := by
    have h1 : IntegrableOn (fun w => τ w * u w) (tsupport τ) := (hτ.continuousOn.mul (hu.mono hs)).integrableOn_compact hKc
    exact h1.integrable_of_forall_notMem_eq_zero fun z hz => by rw [image_eq_zero_of_notMem_tsupport hz, zero_mul]
  have key : Tendsto (fun j => Jt γ τ (e j) (ε j) m' - Jt γ τ (e j) (ε j) m) atTop (𝓝 (∫ w, u w * τ w)) := by
    rw [Metric.tendsto_atTop']
    intro η hη
    set I := ∫ w, |τ w| with hI
    have hI0 : 0 ≤ I := integral_nonneg fun _ => abs_nonneg _
    have hη' : 0 < η / (2 * (I + 1)) := by positivity
    set η₁ := η / (2 * (I + 1)) with hη₁
    obtain ⟨ρ, hρ, hunif⟩ := Metric.uniformContinuousOn_iff_le.1 (hK'.uniformContinuousOn_of_continuous (hu.mono hδU)) η₁ hη'
    obtain ⟨N, hN⟩ := eventually_atTop.1 (hε.eventually (gt_mem_nhds (lt_min hρ hδ)))
    refine ⟨N, fun j hj => ?_⟩
    have hj1 := hN j hj.le
    have h1 : ε j ≤ ρ := (hj1.trans_le (min_le_left _ _)).le
    have h2 : ε j ≤ δ := (hj1.trans_le (min_le_right _ _)).le
    have hUj : Metric.cthickening (ε j) (tsupport τ) ⊆ U := (Metric.cthickening_mono h2 _).trans hδU
    obtain ⟨C, hC⟩ := heC j
    have hi := int_Jt (γ := γ) hm hτ hc (he j) hC (hε0 j) hUj
    have hi' := int_Jt (γ := γ) hm' hτ hc (he j) hC (hε0 j) hUj
    have hpt : ∀ w ∈ tsupport τ,
        |γ⁻¹ * Real.log (m' (Metric.ball w (ε j))).toReal - γ⁻¹ * Real.log (m (Metric.ball w (ε j))).toReal - u w| ≤ η₁ := by
      intro w hw
      have hsub : Metric.ball w (ε j) ⊆ Metric.cthickening δ (tsupport τ) := fun z hz =>
        Metric.mem_cthickening_of_dist_le z w δ _ hw ((Metric.mem_ball.1 hz).le.trans h2)
      have hw' : w ∈ Metric.cthickening δ (tsupport τ) := hsub (Metric.mem_ball_self (hε0 j))
      have hub : ∀ z ∈ Metric.ball w (ε j), |u z - u w| ≤ η₁ := fun z hz =>
        hunif z (hsub hz) w hw' ((Metric.mem_ball.1 hz).le.trans h1)
      set b := m (Metric.ball w (ε j)) with hb
      have hb0 : 0 < b := hm.2 _ (hsub.trans hδU) Metric.isOpen_ball ⟨w, Metric.mem_ball_self (hε0 j)⟩
      have hbt : b < ⊤ := (measure_mono hsub).trans_lt (hm.1 _ hK' hδU)
      have hbr : 0 < b.toReal := ENNReal.toReal_pos hb0.ne' hbt.ne
      have hval : m' (Metric.ball w (ε j)) = ∫⁻ z in Metric.ball w (ε j), ENNReal.ofReal (Real.exp (γ * u z)) ∂m :=
        withDensity_apply _ Metric.isOpen_ball.measurableSet
      have hup : m' (Metric.ball w (ε j)) ≤ ENNReal.ofReal (Real.exp (γ * (u w + η₁))) * b := by
        rw [hval, ← setLIntegral_const]
        refine setLIntegral_mono' Metric.isOpen_ball.measurableSet fun z hz => ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2 ?_)
        exact mul_le_mul_of_nonneg_left (by linarith [(abs_le.1 (hub z hz)).2]) hγ.le
      have hlo : ENNReal.ofReal (Real.exp (γ * (u w - η₁))) * b ≤ m' (Metric.ball w (ε j)) := by
        rw [hval, ← setLIntegral_const]
        refine setLIntegral_mono' Metric.isOpen_ball.measurableSet fun z hz => ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2 ?_)
        exact mul_le_mul_of_nonneg_left (by linarith [(abs_le.1 (hub z hz)).1]) hγ.le
      have hbt' : m' (Metric.ball w (ε j)) ≠ ⊤ := (hup.trans_lt (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hbt)).ne
      have hlog : ∀ s, Real.log (ENNReal.ofReal (Real.exp (γ * s)) * b).toReal = γ * s + Real.log b.toReal := fun s => by
        rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (Real.exp_pos _).le, Real.log_mul (Real.exp_pos _).ne' hbr.ne', Real.log_exp]
      have hlo0 : 0 < (ENNReal.ofReal (Real.exp (γ * (u w - η₁))) * b).toReal := by
        rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (Real.exp_pos _).le]; positivity
      have h3 := Real.log_le_log hlo0 (ENNReal.toReal_mono hbt' hlo)
      have h4 := Real.log_le_log (hlo0.trans_le (ENNReal.toReal_mono hbt' hlo))
        (ENNReal.toReal_mono (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hbt).ne hup)
      rw [hlog] at h3 h4
      rw [← mul_sub, abs_le]
      have h5 : γ * (u w - η₁) ≤ Real.log (m' (Metric.ball w (ε j))).toReal - Real.log b.toReal := by linarith
      have h6 : Real.log (m' (Metric.ball w (ε j))).toReal - Real.log b.toReal ≤ γ * (u w + η₁) := by linarith
      have h7 := mul_le_mul_of_nonneg_left h5 (inv_nonneg.2 hγ.le)
      have h8 := mul_le_mul_of_nonneg_left h6 (inv_nonneg.2 hγ.le)
      rw [inv_mul_cancel_left₀ hγ.ne'] at h7 h8
      exact ⟨by linarith, by linarith⟩
    have hdiff : Jt γ τ (e j) (ε j) m' - Jt γ τ (e j) (ε j) m - ∫ w, u w * τ w =
        ∫ w, τ w * (γ⁻¹ * Real.log (m' (Metric.ball w (ε j))).toReal - γ⁻¹ * Real.log (m (Metric.ball w (ε j))).toReal - u w) := by
      have e1 : ∫ w, u w * τ w = ∫ w, τ w * u w := integral_congr_ae (ae_of_all _ fun w => mul_comm _ _)
      unfold Jt
      have e2 := integral_sub (hi'.sub hi) hui
      have e3 := integral_sub hi' hi
      simp only [Pi.sub_apply] at e2
      rw [e1, ← e3, ← e2]
      exact integral_congr_ae (ae_of_all _ fun w => by ring)
    rw [Real.dist_eq, hdiff]
    calc _ ≤ ∫ w, |τ w| * η₁ := by
          rw [← Real.norm_eq_abs]
          refine norm_integral_le_of_norm_le ((hτ.integrable_of_hasCompactSupport hc).abs.mul_const _) (ae_of_all _ fun w => ?_)
          by_cases hw : w ∈ tsupport τ
          · rw [Real.norm_eq_abs, abs_mul]; exact mul_le_mul_of_nonneg_left (hpt w hw) (abs_nonneg _)
          · rw [image_eq_zero_of_notMem_tsupport hw]; simp
      _ = I * η₁ := integral_mul_const _ _
      _ < η := by
          rw [hη₁, mul_div_assoc', div_lt_iff₀ (by positivity)]
          nlinarith
  have := h.add key
  refine this.congr fun j => by ring

end MoT.S03A10B
