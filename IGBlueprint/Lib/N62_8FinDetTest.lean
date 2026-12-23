import IGBlueprint.Lib.N62_8FinDefs
import IGBlueprint.Lib.N27_4FinRecover
import IGBlueprint.Lib.N6_5FinSame
import IGBlueprint.Lib.CurveBorel

/-!
# Node 62.8: the test for the boundary graphs

`testStep`: `testOf S` is a graph test. The local pairs of `S` are an analytic set, so they have full measure for the image law.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology Metric
open scoped NNReal ENNReal Real

namespace IGBlueprint.Lib.N62_8Fin

/-- An almost sure property passes to an image law on a standard Borel space, measurable or not. -/
theorem ae_map_std {X Y : Type*} [MeasurableSpace X] [StandardBorelSpace X] [MeasurableSpace Y]
    [StandardBorelSpace Y] {μ : Measure X} [IsFiniteMeasure μ] {Φ : X → Y} (hΦ : Measurable Φ)
    {p : Y → Prop} (h : ∀ᵐ x ∂μ, p (Φ x)) : ∀ᵐ y ∂μ.map Φ, p y := by
  let _ := upgradeStandardBorel Y
  set N := toMeasurable μ {x | ¬ p (Φ x)}
  have hN : μ N = 0 := by rw [measure_toMeasurable]; exact ae_iff.1 h
  have hNm : MeasurableSet N := measurableSet_toMeasurable _ _
  have hA : AnalyticSet (Φ '' Nᶜ) := hNm.compl.analyticSet_image hΦ
  have hAn : NullMeasurableSet (Φ '' Nᶜ)ᶜ (μ.map Φ) :=
    (QuantumZipper.Thm18Asm.G4Core.analyticSet_nullMeasurableSet hA (μ.map Φ)).compl
  have h0 : (μ.map Φ) (Φ '' Nᶜ)ᶜ = 0 := by
    rw [Measure.map_apply₀ hΦ.aemeasurable hAn]
    refine measure_mono_null (fun x hx => ?_) hN
    by_contra hx'
    exact hx ⟨x, hx', rfl⟩
  filter_upwards [measure_eq_zero_iff_ae_notMem.1 h0] with y hy
  have hy' : y ∈ Φ '' Nᶜ := by simpa using hy
  obtain ⟨x, hx, rfl⟩ := hy'
  by_contra hp
  exact hx (subset_toMeasurable _ _ hp)

/-- **Step 4.** -/
theorem testStep {k : ℝ} (hk : flowing k) : TestStep k := by
  intro S hS w hw
  have hr := N5_2.ready_of_legal hw
  have : IsProbabilityMeasure (paired k w) := N4_1.isProbabilityMeasure_paired hk.1 hw.1
  have : StandardBorelSpace HField := LQGMetric.standardBorelSpace_distOn hWin
  have : StandardBorelSpace (Fld (hCap 2)) := LQGMetric.standardBorelSpace_distOn _
  have hm : Measurable fun x : Curve × HField =>
      (x.1.through (outerCircle 1), restrictField (hCap 2) x.2) :=
    ((N37_3.measurable_through (N24_1Fin.isClosed_outer 1)).comp measurable_fst).prodMk
      ((N2_3R.measurable_restrictField (N24_1Fin.hCap_le_hWin _)).comp measurable_snd)
  refine ae_map_std hm ?_
  filter_upwards [hS.2.2 w hr] with x hx
  exact ⟨x.1, x.2, hx, rfl⟩

end IGBlueprint.Lib.N62_8Fin
