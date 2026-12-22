import IGBlueprint.Lib.N27_1HalfData
import IGBlueprint.Lib.N4_1Mk
import IGBlueprint.Lib.N4_1StopFacts
import IGBlueprint.Lib.N4_5ZT
import IGBlueprint.Lib.N5_4GraphLaw
import IGBlueprint.Lib.N15_1
import IGBlueprint.Lib.N15_1GrowAe
import IGBlueprint.Lib.N5_2FiniteSimple
import IGBlueprint.Lib.N17_2Chart
import IGBlueprint.Lib.N2_3Phys

/-! Piece 4.09 of the first half of node 27.1: interior simplicity of the field graph of a ready
word. -/

noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N27_1.Q025.Half

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N27_1 IGBlueprint.Lib.N27_1.Q025 N25_6

theorem graphInterior {k : ℝ} (hk : flowing k) {w : Word} (hw : w.ready) :
    ∀ᵐ H ∂w.field k,
      let c := graphPath k w H
      c.start = pt 0 ∧ c.trace ⊆ closure half ∧
      (c.start ≠ c.finish ∨ ¬ c.trace.Subsingleton → InjOn c.run (Ioo 0 1)) := by
  have hG := N5_4.fieldGraph_graphPath hk.1 hw.1
  have hmap : (w.field k).map (graphPath k w) = chordal k w := by
    rw [← N4_1.paired_snd' hk.1 hw.1,
      AEMeasurable.map_map_of_aemeasurable hG.1.aemeasurable measurable_snd.aemeasurable,
      ← N4_5ZT.paired_fst hk.1 hw.1]
    exact Measure.map_congr hG.2
  have htr : MeasurableSet {c : Curve | c.trace ⊆ closure half} := by
    have e : {c : Curve | c.trace ⊆ closure half} = {c : Curve | N2_3.InHalf c} := by
      ext c
      constructor
      · intro h u
        have h1 := h ⟨u.1, u.2, rfl⟩
        rwa [Curve.run, dif_pos u.2] at h1
      · rintro h _ ⟨t, ht, rfl⟩
        rw [Curve.run, dif_pos ht]
        exact h _
    rw [e]
    exact N2_3.measurableSet_inHalf
  have h : ∀ᵐ c ∂chordal k w, c.start = pt 0 ∧ c.trace ⊆ closure half ∧ c.Simple := by
    have h2 : ∀ᵐ c ∂chordal k w, c.trace ⊆ closure half :=
      N15_1.ae_chordal_of_runs hk.1 hw.1 htr fun E X hX =>
        hX.2.2.mono fun ω h => N4_1.trace_path_subset h.2
    filter_upwards [N15_1.ae_start_ready hk.1 hw, h2, N5_2.ae_chordal_simple_ready hk hw]
      with c h1 h2 h3
    exact ⟨h1, h2, h3⟩
  rw [← hmap] at h
  filter_upwards [ae_of_ae_map hG.1.aemeasurable h] with H hH
  exact ⟨hH.1, hH.2.1, fun _ => hH.2.2.mono Ioo_subset_Icc_self⟩

end IGBlueprint.Lib.N27_1.Q025.Half
