import IGBlueprint.Rectangles
import IGBlueprint.Lib.N11_1FinFin
import IGBlueprint.Lib.N11_3FinMar
import IGBlueprint.Lib.N17_2Chart
import IGBlueprint.Lib.N17_1FinTrav

/-!
# Node 11.4: the chord in the coordinates of a box

The stroke is drawn in the coordinates of the first box and the slit chord of the middle comparison is
read in the strip; the two laws differ by the dilation of the chart.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N11_4

open IGBlueprint

theorem zoom_law {k : ℝ} (hk : ordinary k) {d : ChordData} (hd : d.good) {t : ℝ} (ht : 0 < t) :
    ChordData.law ⟨d.w, dilation t ∘ d.f⟩ k = (d.law k).map (fun c => c.map (dilation t)) := by
  have hf : ContinuousOn d.f (closure half) := hd.2.1.2
  have hg : Continuous (dilation t) := N17_1Fin.dil_cont ht
  have hae := N11_3Fin.ae_trace_half hk hd.1
  have m1 : AEMeasurable (fun c : Curve => c.map d.f) (chordal k d.w) :=
    N17_2Chart.aemeasurable_map N11_1FinFin.half_compact hf hae
  have m2 : AEMeasurable (fun c : Curve => c.map (dilation t))
      ((chordal k d.w).map fun c => c.map d.f) :=
    N17_2Chart.aemeasurable_map isCompact_univ hg.continuousOn
      (Eventually.of_forall fun c => subset_univ _)
  unfold ChordData.law chordIn inChart
  rw [AEMeasurable.map_map_of_aemeasurable m2 m1]
  refine Measure.map_congr ?_
  filter_upwards [hae] with c hc
  exact (N17_2Chart.map_map N11_1FinFin.half_compact isCompact_univ hc hf (mapsTo_univ _ _)
    hg.continuousOn).symm

end IGBlueprint.Lib.N11_4
