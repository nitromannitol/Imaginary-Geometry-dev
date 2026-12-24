import IGBlueprint.Lib.N78_MscSde

/-! Node 78.1, the Markov step: **`sideChartStep`**. For almost every pair the chosen lifts are ordered, whichever path is
held (`SeedM.ae_good` for the first path, `ae_good_swap` for the second); the rest is `Msc.side_chart` for one pair. -/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

attribute [-instance] IGBlueprint.curveTopology

namespace IGBlueprint.E3.Msc
open IGBlueprint IGBlueprint.Lib IGBlueprint.SeedM

/-- `SeedM.ae_good` with the second path held. -/
theorem ae_good_swap (p : PairParameters) (P : Measure DirectedPair) (h : OrderedResampling p P) :
    ∀ᵐ x ∂ P, SeedM.Good (x.2, x.1) := by
  have : IsProbabilityMeasure P := h.1
  have hs : Measurable (fun x : DirectedPair => ((x.2, x.1) : DirectedPair)) := measurable_snd.prodMk measurable_fst
  obtain ⟨K, hG, hR⟩ := h.2.2.2
  have hQ : NullMeasurableSet {x : DirectedPair | SeedM.Good x} (P.map fun x : DirectedPair => ((x.2, x.1) : DirectedPair)) :=
    InteractingSLE.analyticSet_nullMeasurableSet analytic_good _
  obtain ⟨E, hE, hEm, hEe⟩ := hQ.compl.exists_measurable_subset_ae_eq
  have h1 : ∀ᵐ ω ∂ P, ((ω.2, ω.1) : DirectedPair) ∈ Eᶜ := by
    refine N1_1.ae_of_given hG hEm.compl ?_
    filter_upwards [hR] with A hA
    filter_upwards [hA.2.2.2] with B hB
    exact fun hmem => hE hmem hB.1
  have h2 : (P.map fun x : DirectedPair => ((x.2, x.1) : DirectedPair)) E = 0 := by
    rw [Measure.map_apply hs hEm]
    exact measure_eq_zero_iff_ae_notMem.2 h1
  have h3 : (P.map fun x : DirectedPair => ((x.2, x.1) : DirectedPair)) {x : DirectedPair | SeedM.Good x}ᶜ = 0 := by
    rw [← measure_congr hEe]; exact h2
  exact ae_of_ae_map hs.aemeasurable h3

end IGBlueprint.E3.Msc

namespace IGBlueprint.E3
open IGBlueprint.Lib

theorem sideChartStep : SideChartStep := by
  intro p P _ hP j near s
  have hae : ∀ᵐ x ∂P, orderedLifts (heldLift (pr x j)) (relativeLift (heldLift (pr x j)) (pr x (!j))) (pr x j, pr x (!j)) := by
    cases j
    · exact SeedM.ae_good p P hP
    · exact Msc.ae_good_swap p P hP
  filter_upwards [hae] with x hx
  intro a b Ls X z hex
  have h : N77_2Fin.Core a.pos b.pos := N77_2Fin.core_of_ordered hx
  have hl : gapLensProp a s (gapLens a s) := Classical.epsilon_spec hex
  have hz : z ∈ H ∧ (gapLens a s).liftMap z = s :=
    Classical.epsilon_spec (p := fun u => u ∈ H ∧ (gapLens a s).liftMap u = s) hl.2.2.2
  obtain ⟨χ, T⟩ := Msc.exists_tra h hl.1
  exact Msc.side_chart h hl.1 T hz.1 hz.2 near

end IGBlueprint.E3
end
