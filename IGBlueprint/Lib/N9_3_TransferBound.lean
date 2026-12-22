import IGBlueprint.Lib.N7_3
import IGBlueprint.Lib.N3_2FreeLaw
import IGBlueprint.Lib.N9_2
import IGBlueprint.Lib.N17_2Chart
import IGBlueprint.Lib.N10_1Tail
import IGBlueprint.Lib.N9_3_GivenBound

set_option autoImplicit false

/-! 9.3/61. Transfer a section bound to the joint law. -/

noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N9_3
open IGBlueprint IGBlueprint.Lib InteractingSLE LQGMetric
open IGBlueprint.Lib.N7_3Geometry IGBlueprint.Lib.N7_3Base

theorem TransferBound {Ω X Y : Type} [MeasurableSpace Ω] [MeasurableSpace X] [MeasurableSpace Y]
    {P : Measure Ω} [IsProbabilityMeasure P] {F : Ω → X} {G : Ω → Y} {K : X → Measure Y}
    (hg : Given P F G K) {r : X × Y → ℝ≥0∞}
    (hm : AEMeasurable r (P.map fun ω => (F ω,G ω)))
    {b : ℝ≥0∞} (hs : ∀ᵐ ω ∂P, ∀ᵐ y ∂K (F ω), r (F ω,y) ≤ b) :
    ∀ᵐ ω ∂P, r (F ω,G ω) ≤ b := by
  have hH : AEMeasurable (fun ω => (F ω, G ω)) P := hg.1.prodMk hg.2.1
  set ν := P.map (fun ω => (F ω, G ω)) with hν
  set g := hm.mk r with hgdef
  have hgm : Measurable g := hm.measurable_mk
  set N := toMeasurable ν {z | ¬ r z = g z} with hN
  have hNm : MeasurableSet N := measurableSet_toMeasurable _ _
  have hN0 : ν N = 0 := by
    rw [hN, measure_toMeasurable]
    exact ae_iff.1 hm.ae_eq_mk
  have hNe : ∀ z, z ∉ N → r z = g z := by
    intro z hz
    by_contra h
    exact hz (subset_toMeasurable _ _ h)
  set A : Set (X × Y) := {z | b < g z} \ N with hA
  have hAm : MeasurableSet A := (measurableSet_lt measurable_const hgm).diff hNm
  have h0 : ∀ᵐ ω ∂P, K (F ω) {y | (F ω, y) ∈ A} ≤ 0 := by
    filter_upwards [hs] with ω hω
    refine le_of_eq (measure_mono_null ?_ (ae_iff.1 hω))
    intro y hy
    show ¬ r (F ω, y) ≤ b
    rw [hNe _ hy.2]
    exact not_le.2 hy.1
  have hb := GivenBound hg hAm h0
  rw [zero_mul, nonpos_iff_eq_zero] at hb
  have hA' : ∀ᵐ ω ∂P, (F ω, G ω) ∉ A := measure_eq_zero_iff_ae_notMem.1 hb
  have hN' : P {ω | (F ω, G ω) ∈ N} = 0 := by
    have h := Measure.map_apply_of_aemeasurable hH hNm
    rw [← hν, hN0] at h
    exact h.symm
  have hN'' : ∀ᵐ ω ∂P, (F ω, G ω) ∉ N := measure_eq_zero_iff_ae_notMem.1 hN'
  filter_upwards [hA', hN''] with ω h1 h2
  rw [hNe _ h2]
  by_contra h
  exact h1 ⟨not_le.1 h, h2⟩

end IGBlueprint.Lib.N9_3
