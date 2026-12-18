import IGBlueprint.Lib.N14_1RecordLimit
import IGBlueprint.Lib.N4_5I

set_option autoImplicit false
noncomputable section
open Set Filter Topology MeasureTheory

namespace IGBlueprint.Lib.N14_1
open IGBlueprint

attribute [local instance] CurveBorel.sphMetric CurveBorel.sph_secondCountable CurveMeas.sph_borel

/-- All finite points in a physical strip band have the corresponding
lower and upper exponential radius bounds. -/
theorem norm_value_band {z : Sph} {h r : ℝ} (hz : z ∈ band h r) :
    z ≠ pole ∧ Real.exp (h-r) ≤ ‖value z‖ ∧ ‖value z‖ ≤ Real.exp (h+r) := by
  have hp : z ≠ pole := fun he => hz.1 (Or.inl he)
  have h0 : z ≠ pt 0 := fun he => hz.2 (Or.inl he)
  have hv : value z ≠ 0 := by
    intro he
    exact h0 (by rw [← N17_2Chart.pt_value hp,he])
  have hlow : h-r ≤ level z := le_of_not_gt fun he => hz.2 (Or.inr ⟨hp,he⟩)
  have hhigh : level z ≤ h+r := le_of_not_gt fun he => hz.1 (Or.inr ⟨h0,he⟩)
  have he : Real.exp (level z) = ‖value z‖ := Real.exp_log (norm_pos_iff.2 hv)
  exact ⟨hp,he ▸ Real.exp_le_exp.2 hlow,he ▸ Real.exp_le_exp.2 hhigh⟩

/-- Gate points may vary inside a band, including the finite model-dependent
locations within the observed band. As the entire band moves to the lower
end their physical positions still tend to that end. -/
theorem tendsto_lower_band {z : ℕ → Sph} {h r : ℕ → ℝ}
    (hz : ∀ n, z n ∈ band (h n) (r n)) (hh : Tendsto (fun n => h n+r n) atTop atBot) :
    Tendsto z atTop (𝓝 (pt 0)) := by
  have hb := Real.tendsto_exp_atBot.comp hh
  have hn : Tendsto (fun n => ‖value (z n)‖) atTop (𝓝 0) :=
    squeeze_zero (fun _ => norm_nonneg _) (fun n => (norm_value_band (hz n)).2.2) hb
  have hv : Tendsto (fun n => value (z n)) atTop (𝓝 0) := tendsto_zero_iff_norm_tendsto_zero.2 hn
  exact (OnePoint.continuous_coe.continuousAt.tendsto.comp hv).congr
    fun n => N17_2Chart.pt_value (norm_value_band (hz n)).1

theorem tendsto_upper_band {z : ℕ → Sph} {h r : ℕ → ℝ}
    (hz : ∀ n, z n ∈ band (h n) (r n)) (hh : Tendsto (fun n => h n-r n) atTop atTop) :
    Tendsto z atTop (𝓝 pole) := by
  have hb := Real.tendsto_exp_atTop.comp hh
  have hn : Tendsto (fun n => ‖value (z n)‖) atTop atTop := by
    refine tendsto_atTop.2 fun b => ?_
    exact (tendsto_atTop.1 hb b).mono fun n hn => hn.trans (norm_value_band (hz n)).2.1
  have hv : Tendsto (fun n => value (z n)) atTop (Bornology.cobounded ℂ) :=
    tendsto_norm_atTop_iff_cobounded.1 hn
  have h := OnePoint.tendsto_coe_infty (X := ℂ)
  rw [coclosedCompact_eq_cocompact,← Metric.cobounded_eq_cocompact] at h
  exact (h.comp hv).congr fun n => N17_2Chart.pt_value (norm_value_band (hz n)).1

/-- Truncations at gates that stay in bands tending to the two respective
ends converge in the directed metric even when the gate choice varies with
the curve and with the label. -/
theorem tendsto_between_bands {c : Curve} (hc : c.Simple) (h0 : c.start = pt 0)
    (h1 : c.finish = pole) {a b : ℕ → Sph} {h₀ h₁ r₀ r₁ : ℕ → ℝ}
    (ha : ∀ n, a n ∈ c.trace ∩ band (h₀ n) (r₀ n))
    (hb : ∀ n, b n ∈ c.trace ∩ band (h₁ n) (r₁ n))
    (hl : Tendsto (fun n => h₀ n+r₀ n) atTop atBot)
    (hu : Tendsto (fun n => h₁ n-r₁ n) atTop atTop) :
    Tendsto (fun n => c.between (a n) (b n)) atTop (𝓝 c) := by
  apply tendsto_between_points hc (fun n => (ha n).1) (fun n => (hb n).1)
  · rw [h0]
    exact tendsto_lower_band (fun n => (ha n).2) hl
  · rw [h1]
    exact tendsto_upper_band (fun n => (hb n).2) hu

/-- Every candidate bichord law, without a prior marginal identification,
has almost surely simple left and right chords with the required endpoints. -/
theorem bichord_ae_simple_chords {k : ℝ} {w : Word} {P : Measure (Curve × Curve)}
    (hP : Bichord k w P) :
    (∀ᵐ c ∂P.map Prod.fst, c.Simple ∧ halfChord c) ∧
    (∀ᵐ c ∂P.map Prod.snd, c.Simple ∧ halfChord c) := by
  have hstart : MeasurableSet {c : Curve | c.start = pt 0} := N4_3Start.measurableSet_start _
  have hfinish : MeasurableSet {c : Curve | c.finish = pole} :=
    N1_1.measurable_run 1 (measurableSet_singleton _)
  have htrace : MeasurableSet {c : Curve | c.trace ⊆ closure half} :=
    (N17_2Chart.isClosed_traceIn (K := closure half) isClosed_closure).measurableSet
  have hS : MeasurableSet {c : Curve | c.Simple ∧ halfChord c} :=
    N4_5I.measurableSet_simple.inter (hstart.inter (hfinish.inter htrace))
  refine ⟨(ae_map_iff measurable_fst.aemeasurable hS).2 ?_,
    (ae_map_iff measurable_snd.aemeasurable hS).2 ?_⟩
  · exact hP.2.1.mono fun z hz => ⟨hz.1.2.2.1,hz.1.1⟩
  · exact hP.2.1.mono fun z hz => ⟨hz.1.2.2.2.1,hz.1.2.1⟩

/-- Central record convergence holds under both marginals of every candidate
bichord law, without invoking the sought marginal formula. -/
theorem bichord_ae_centralRecord_levels {k : ℝ} {w : Word} {P : Measure (Curve × Curve)}
    (hP : Bichord k w P) :
    (∀ᵐ c ∂P.map Prod.fst,
      Tendsto (fun n : ℕ => centralRecordRead (fun e => atLevel (e.sign*n)) c) atTop (𝓝 c)) ∧
    (∀ᵐ c ∂P.map Prod.snd,
      Tendsto (fun n : ℕ => centralRecordRead (fun e => atLevel (e.sign*n)) c) atTop (𝓝 c)) := by
  obtain ⟨hL,hR⟩ := bichord_ae_simple_chords hP
  exact ⟨hL.mono fun c hc => tendsto_centralRecord_levels hc.1 hc.2.1 hc.2.2.1,
    hR.mono fun c hc => tendsto_centralRecord_levels hc.1 hc.2.1 hc.2.2.1⟩

end IGBlueprint.Lib.N14_1
