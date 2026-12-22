import IGBlueprint.Lib.N8_2ArcDefs

/-! Passage to the limit for a function continuous on an open set of full measure (node 8.2). -/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal

namespace IGBlueprint.Lib.N8_2Arc
open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N7_3Geometry (CodedCursor stepCode idCode remCode CursorGeom)
open IGBlueprint.Lib.N8_2PassPrem (codedArc PassCont)
open IGBlueprint.Lib.N8_2TV (TVLe)
open IGBlueprint.Lib.N8_2Prox (Near)
open IGBlueprint.Lib.N42_1ChartRead (K)
open IGBlueprint.Lib.N42_1RecordOperations (mapCurve compCode)

theorem tendsto_integral_of_open {X : Type*} [TopologicalSpace X] [PolishSpace X] [MeasurableSpace X]
    [BorelSpace X] {M : ℕ → ProbabilityMeasure X} {m : ProbabilityMeasure X}
    (hM : Tendsto M atTop (𝓝 m)) {G : Set X} (hG : IsOpen G) (hm : (m : Measure X) Gᶜ = 0)
    {Φ : X → ℝ} (hΦm : Measurable Φ) {C : ℝ} (hΦb : ∀ x, |Φ x| ≤ C) (hΦc : ContinuousOn Φ G) :
    Tendsto (fun n => ∫ x, Φ x ∂(M n : Measure X)) atTop (𝓝 (∫ x, Φ x ∂(m : Measure X))) := by
  have hlim : Tendsto (fun n => (M n).map Φ) atTop (𝓝 (m.map Φ)) := by
    refine tendsto_of_forall_isOpen_le_liminf_nat' fun U hU => ?_
    have hpre : IsOpen (G ∩ Φ ⁻¹' U) := hΦc.isOpen_inter_preimage hG hU
    have hmU : (m : Measure X) (Φ ⁻¹' U) = (m : Measure X) (G ∩ Φ ⁻¹' U) := by
      refine le_antisymm ?_ (measure_mono inter_subset_right)
      calc (m : Measure X) (Φ ⁻¹' U) ≤ (m : Measure X) ((G ∩ Φ ⁻¹' U) ∪ Gᶜ) := by
            refine measure_mono fun x hx => ?_
            by_cases h : x ∈ G
            exacts [Or.inl ⟨h, hx⟩, Or.inr h]
        _ ≤ (m : Measure X) (G ∩ Φ ⁻¹' U) + (m : Measure X) Gᶜ := measure_union_le _ _
        _ = _ := by rw [hm, add_zero]
    simp only [ProbabilityMeasure.toMeasure_map, Measure.map_apply hΦm hU.measurableSet]
    rw [hmU]
    refine (ProbabilityMeasure.le_liminf_measure_open_of_tendsto hM hpre).trans ?_
    exact liminf_le_liminf (Eventually.of_forall fun n => measure_mono inter_subset_right)
  have hC : 0 ≤ C ∨ IsEmpty X := by
    rcases isEmpty_or_nonempty X with h | ⟨⟨x⟩⟩
    exacts [Or.inr h, Or.inl ((abs_nonneg _).trans (hΦb x))]
  let f : BoundedContinuousFunction ℝ ℝ :=
    BoundedContinuousFunction.ofNormedAddCommGroup (fun y => max (-|C|) (min |C| y))
      (by fun_prop) |C| (fun y => by
        rw [Real.norm_eq_abs, abs_le]
        exact ⟨le_max_left _ _, max_le (by have := abs_nonneg C; linarith) (min_le_left _ _)⟩)
  have hf : ∀ x, f (Φ x) = Φ x := by
    intro x
    have h := abs_le.1 ((hΦb x).trans (le_abs_self C))
    show max (-|C|) (min |C| (Φ x)) = Φ x
    rw [min_eq_right h.2, max_eq_right h.1]
  have hint : ∀ μ : ProbabilityMeasure X,
      ∫ y, f y ∂((μ.map Φ : ProbabilityMeasure ℝ) : Measure ℝ) = ∫ x, Φ x ∂(μ : Measure X) := by
    intro μ
    rw [ProbabilityMeasure.toMeasure_map, integral_map hΦm.aemeasurable
      f.continuous.aestronglyMeasurable]
    exact integral_congr_ae (Eventually.of_forall hf)
  have h := (ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.1 hlim) f
  simpa only [hint] using h

end IGBlueprint.Lib.N8_2Arc
