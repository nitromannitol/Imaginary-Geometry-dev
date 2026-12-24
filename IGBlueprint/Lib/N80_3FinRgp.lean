import IGBlueprint.Lib.N80_3FinRad
import IGBlueprint.Lib.N80_3FinCot
import IGBlueprint.Lib.N20_0Kernel

/-!
# Node 80.3: the part `RadialGapStep`

The one-force radial law is the law of the gap path of one fixed Brownian motion, for all starting gaps. With probability at least one half the
noise is small up to a fixed time `τ`; then `mid_time`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N80_3Fin

open IGBlueprint OneRad OneLaw

/-- A process with continuous paths from 0 is small up to a fixed time with probability at least one half. -/
theorem small_time {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {B : ℝ≥0 → Ω → ℝ}
    (hc : ∀ ω, Continuous (B · ω)) (h0 : ∀ ω, B 0 ω = 0) {η : ℝ} (hη : 0 < η) :
    ∃ τ : ℝ, 0 < τ ∧ τ ≤ 1 ∧ ENNReal.ofReal (1 / 2) ≤ P {ω | ∀ t : ℝ≥0, (t : ℝ) ≤ τ → |B t ω| ≤ η} := by
  set S : ℕ → Set Ω := fun n => {ω | ∀ t : ℝ≥0, (t : ℝ) ≤ 1 / ((n : ℝ) + 1) → |B t ω| ≤ η}
  have hm : Monotone S := fun n k hnk ω h t ht => h t (ht.trans (by gcongr))
  have hU : ⋃ n, S n = univ := eq_univ_of_forall fun ω => by
    have h1 : ∀ᶠ t in 𝓝 (0 : ℝ≥0), |B t ω| < η := (hc ω).abs.continuousAt.eventually_lt continuousAt_const (by simp [h0, hη])
    obtain ⟨ε, hε, h2⟩ := Metric.eventually_nhds_iff.1 h1
    obtain ⟨n, hn⟩ := exists_nat_one_div_lt hε
    refine mem_iUnion.2 ⟨n, fun t ht => (h2 ?_).le⟩
    rw [NNReal.dist_eq, NNReal.coe_zero, sub_zero, abs_of_nonneg t.coe_nonneg]
    exact ht.trans_lt hn
  have h3 := tendsto_measure_iUnion_atTop (μ := P) hm
  rw [hU, measure_univ] at h3
  have h4 : ENNReal.ofReal (1 / 2) < 1 := by rw [ENNReal.ofReal_lt_one]; norm_num
  obtain ⟨n, hn⟩ := (h3.eventually (lt_mem_nhds h4)).exists
  exact ⟨1 / ((n : ℝ) + 1), by positivity, by rw [div_le_one (by positivity)]; linarith [n.cast_nonneg (α := ℝ)], hn.le⟩

/-- A gap path with small noise is a path of `mid_time`. -/
theorem cotPath_of_goodGap {q ρ x τ : ℝ} {b G : Angle} (h : GoodGap q ρ 0 x b G) (hb : ∀ t : ℝ≥0, (t : ℝ) ≤ τ → |Real.sqrt q * b t| ≤ 1 / 2) :
    CotPath ((ρ + 2) / 2) τ (fun t => G t.toNNReal) ∧ (∀ᵐ u ∂(volume.restrict (Icc 0 τ)), G u.toNNReal ∈ Ioo 0 (2 * π)) := by
  have hi : ∀ t ∈ Icc 0 τ, IntervalIntegrable (fun u : ℝ => Real.cot (G u.toNNReal / 2)) volume 0 t := fun t ht => by
    have := GapContraction.intervalIntegrable_cot h.1 (h.2.2.1 t.toNNReal)
    rwa [Real.coe_toNNReal _ ht.1] at this
  have he : ∀ t ∈ Icc 0 τ, G t.toNNReal = x - Real.sqrt q * b t.toNNReal + (ρ + 2) / 2 * ∫ u in (0 : ℝ)..t, Real.cot (G u.toNNReal / 2) := fun t ht => by
    have := h.2.2.2 t.toNNReal
    unfold cotInt at this
    rw [Real.coe_toNNReal _ ht.1] at this
    linarith
  refine ⟨⟨h.1.comp continuous_real_toNNReal, fun t => h.2.1 _, fun s hs t ht => (hi s hs).symm.trans (hi t ht), fun s hs t ht => ?_⟩, ?_⟩
  · rw [← intervalIntegral.integral_interval_sub_left (hi t ht) (hi s hs), he t ht, he s hs]
    have h1 := hb t.toNNReal (by rw [Real.coe_toNNReal _ ht.1]; exact ht.2)
    have h2 := hb s.toNNReal (by rw [Real.coe_toNNReal _ hs.1]; exact hs.2)
    rw [abs_le] at h1 h2 ⊢
    constructor <;> linarith [h1.1, h1.2, h2.1, h2.2]
  · rcases le_total 0 τ with h0 | h0
    · have := (h.2.2.1 τ.toNNReal).1
      rwa [Real.coe_toNNReal _ h0] at this
    · have e : volume.restrict (Icc 0 τ) = 0 := by
        rw [Measure.restrict_eq_zero, Real.volume_Icc, ENNReal.ofReal_eq_zero]; linarith
      rw [e, ae_zero]; exact Filter.eventually_bot

/-- **The part `RadialGapStep`.** -/
theorem radialGap : RadialGapStep := by
  intro q ρ hq hρ
  have hα : 0 < (ρ + 2) / 2 := by linarith
  have hs : 0 < Real.sqrt q := Real.sqrt_pos.2 hq
  obtain ⟨Ω, mΩ, P, hP, B, hB, hBm, hBc, hB0⟩ := OneUnique.exists_goodBM
  obtain ⟨τ, hτ, hτ1, h1⟩ := small_time (P := P) hBc hB0 (η := 1 / (2 * Real.sqrt q)) (by positivity)
  obtain ⟨δ, κ, hδ, hκ, h2⟩ := mid_time hα hτ
  refine ⟨δ, κ * (1 / 2), hδ, by positivity, fun w x hx => ?_⟩
  have hx' : w - x + 2 * π - w ∈ Icc 0 (2 * π) := ⟨by have := hx.2; unfold fullTurn at this; linarith, by linarith [hx.1]⟩
  have h3 : ∫⁻ r, volume {t : ℝ | t ∈ Ioo 0 1 ∧ -r.oneGap t.toNNReal ∈ Icc δ (fullTurn - δ)} ∂radial q 0 (.reciprocal w (w - x) ρ) =
      ∫⁻ r, volume (gapSet δ r) ∂radial q 0 (.reciprocal w (w - x) ρ) := by
    refine lintegral_congr_ae ?_
    filter_upwards [N24_2.ae_radial_cont (μ := 0) hq (reciprocal_legal (w := w) hx hρ)] with r hr
    congr 1
    ext t
    refine and_congr_right fun _ => ?_
    rw [gapRead_eq hr.1 (hr.2 0)]
  set y := w - x + 2 * π - w
  have hX : Measurable (radProc q ρ 0 w y B) := measurable_radProc hBm hBc hρ
  rw [h3, N20_0.reciprocal_radial_eq_map q ρ 0 w (w - x) hρ hx', lintegral_map (measurable_vol δ) (N20_1R.measurable_Sh _)]
  unfold OneRadial
  rw [OneUnique.radial_eq_map hρ hx' hB hBm hBc hB0, lintegral_map (f := fun a => volume (gapSet δ (N20_1R.Sh (-(2 * π)) a))) ((measurable_vol δ).comp (N20_1R.measurable_Sh _)) hX]
  set F : Ω → ℝ≥0∞ := fun ω => volume (gapSet δ (N20_1R.Sh (-(2 * π)) (radProc q ρ 0 w y B ω)))
  have hF : Measurable F := ((measurable_vol δ).comp (N20_1R.measurable_Sh _)).comp hX
  have h4 : P {ω | ∀ t : ℝ≥0, (t : ℝ) ≤ τ → |B t ω| ≤ 1 / (2 * Real.sqrt q)} ≤ P {ω | ENNReal.ofReal κ ≤ F ω} := by
    refine measure_mono_ae ?_
    filter_upwards [ae_fin_eq (q := q) (μ := 0) hB hBm hBc hρ hx'] with ω hω h5
    have hg := goodGap_gapPath hBc hρ hω.1 hω.2
    obtain ⟨h6, h7⟩ := cotPath_of_goodGap (τ := τ) hg fun t ht => by
      rw [abs_mul, abs_of_pos hs]
      refine (mul_le_mul_of_nonneg_left (h5 t ht) hs.le).trans (le_of_eq ?_)
      field_simp
    refine (h2 _ h6 h7).trans (measure_mono fun t ht => ⟨⟨ht.1.1, ht.1.2.trans_le hτ1⟩, ?_⟩)
    have hr := continuous_radProc (q := q) (μ := 0) (w := w) (x := y) hBc hρ ω
    have hV : Continuous ((N20_1R.Sh (-(2 * π)) (radProc q ρ 0 w y B ω)).V 0) := (hr.2 0).add continuous_const
    rw [gapRead_eq (r := N20_1R.Sh (-(2 * π)) (radProc q ρ 0 w y B ω)) hr.1 hV]
    have e : (N20_1R.Sh (-(2 * π)) (radProc q ρ 0 w y B ω)).oneGap t.toNNReal = gapPath q ρ 0 y B ω t.toNNReal - 2 * π := by
      have e1 : radProc q ρ 0 w y B ω = build w y (gapPath q ρ 0 y B ω) := if_pos hω.1
      rw [e1]
      simp only [Radial.oneGap, N20_1R.Sh, build, if_true]
      ring
    rw [e]
    have h8 := ht.2
    unfold fullTurn
    exact ⟨by linarith [h8.2], by linarith [h8.1]⟩
  calc ENNReal.ofReal (κ * (1 / 2)) = ENNReal.ofReal κ * ENNReal.ofReal (1 / 2) := ENNReal.ofReal_mul hκ.le
    _ ≤ ENNReal.ofReal κ * P {ω | ENNReal.ofReal κ ≤ F ω} := by gcongr; exact h1.trans h4
    _ ≤ ∫⁻ ω, F ω ∂P := mul_meas_ge_le_lintegral hF _

end IGBlueprint.Lib.N80_3Fin
