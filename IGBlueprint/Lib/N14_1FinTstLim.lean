import IGBlueprint.Lib.N14_1FinTstCfg
import IGBlueprint.Lib.N10_9FinMd
import IGBlueprint.Lib.N4_5I

/-!
# Node 14.1, uniqueness: from bounds for a fixed curve to bounds for the pair

`limit_bound`: bounds of the conditional laws that hold from a level depending on the condition give bounds for the pair.
`law_occ`: patterns of a curve of a shore law are patterns of the chord in the chart.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric MeasureTheory ProbabilityTheory
open scoped Real ENNReal NNReal

namespace IGBlueprint.Lib.N14_1FinTst

open IGBlueprint IGBlueprint.Lib.N10_9Fin

attribute [local instance] CurveBorel.sphMetric CurveBorel.sph_secondCountable PathMeasurable.sph_borel
attribute [-instance] curveTopology

/-- **Bounds from a level depending on the condition.** -/
theorem limit_bound {Ω X Y : Type} [MeasurableSpace Ω] [MeasurableSpace X] [MeasurableSpace Y] {P : Measure Ω}
    [IsProbabilityMeasure P] {F : Ω → X} {G : Ω → Y} {K : X → Measure Y} (h : Given P F G K) (hF : Measurable F)
    {A : ℕ → Set X} {B : ℕ → Set Y} (hA : ∀ n, MeasurableSet (A n)) (hB : ∀ n, MeasurableSet (B n)) {p : ℝ≥0∞}
    (hb : ∀ᵐ ω ∂P, ∃ N : ℕ, ∀ n, N ≤ n → F ω ∈ A n → K (F ω) (B n) ≤ p) {η : ℝ≥0∞} (hη : 0 < η) :
    ∃ N : ℕ, ∀ n, N ≤ n → P {ω | F ω ∈ A n ∧ G ω ∈ B n} ≤ p + η := by
  obtain ⟨-, -, h1, h2, h3⟩ := h
  have hpr := ae_of_ae_map hF.aemeasurable h2
  set f : ℕ → Ω → ℝ≥0∞ := fun n => (F ⁻¹' A n).indicator fun ω => K (F ω) (B n) with hf
  have hfm : ∀ n, AEMeasurable (f n) P := fun n =>
    (((Measure.measurable_coe (hB n)).comp_aemeasurable h1).comp_measurable hF).indicator (hF (hA n))
  have hlim : Tendsto (fun n => ∫⁻ ω, (f n ω - p) ∂P) atTop (𝓝 (∫⁻ _, 0 ∂P)) := by
    refine tendsto_lintegral_of_dominated_convergence' (fun _ => 1) (fun n => (hfm n).sub_const p) (fun n => ?_) (by simp) ?_
    · filter_upwards [hpr] with ω hω
      refine tsub_le_self.trans (indicator_apply_le' (fun _ => prob_le_one) fun _ => zero_le_one)
    · filter_upwards [hb] with ω hω
      obtain ⟨N, hN⟩ := hω
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [eventually_ge_atTop N] with n hn
      refine (tsub_eq_zero_of_le ?_).symm
      by_cases hm : F ω ∈ A n
      · exact (indicator_of_mem (show ω ∈ F ⁻¹' A n from hm) _).trans_le (hN n hn hm)
      · exact (indicator_of_notMem (show ω ∉ F ⁻¹' A n from hm) _).trans_le zero_le
  rw [lintegral_zero] at hlim
  obtain ⟨N, hN⟩ := eventually_atTop.1 (hlim.eventually (gt_mem_nhds hη))
  refine ⟨N, fun n hn => ?_⟩
  rw [h3 _ _ (hA n) (hB n), ← lintegral_indicator (hF (hA n))]
  calc ∫⁻ ω, f n ω ∂P ≤ ∫⁻ ω, (p + (f n ω - p)) ∂P := lintegral_mono fun ω => le_add_tsub
    _ = p + ∫⁻ ω, (f n ω - p) ∂P := by
        rw [lintegral_add_left measurable_const, lintegral_const, measure_univ, mul_one]
    _ ≤ p + η := add_le_add le_rfl (hN n hn).le

variable {k : ℝ}

/-- **Patterns of a shore law.** -/
theorem law_occ (hk : ordinary k) {w : Word} (hw : w.legal) {s : Side} {z : Curve} {Φ : SphereMap} (hC : Cfg s z Φ)
    {O : Set Tr} (hO : IsOpen O) :
    inChart Φ (chordal k (sw s w Φ)) {c | Occ c.rep O} ≤ chordal k (sw s w Φ) {c | Occ (Φ ∘ c.rep) O} := by
  obtain ⟨U, hU⟩ := hC.strip
  have hl := (sw_spec hU hC.wall hw).1
  have hs : ∀ᵐ c ∂chordal k (sw s w Φ), c.trace ⊆ closure half :=
    (N4_5I.C3a k _ hk (N5_2.ready_of_legal hl) hl).mono fun _ hc => hc.2.2.2.1
  unfold inChart
  rw [Measure.map_apply_of_aemeasurable (N17_2Chart.aemeasurable_map isClosed_closure.isCompact hC.cont hs)
    (measurableSet_occ_rep hO)]
  refine measure_mono_ae ?_
  filter_upwards [hs] with c hc h
  exact (occ_map hc hC.cont O).1 h

end IGBlueprint.Lib.N14_1FinTst
