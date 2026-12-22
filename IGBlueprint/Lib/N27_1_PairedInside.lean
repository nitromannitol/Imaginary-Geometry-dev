import IGBlueprint.Lib.N27_1CorridorFit
import IGBlueprint.Lib.N5_4ActualCorridor
import IGBlueprint.Lib.N25_6CorridorArc
import IGBlueprint.Lib.N17_2Far
import IGBlueprint.Lib.N5_4CorridorLaw
import IGBlueprint.Lib.N4_1ExperimentEquivActual
import IGBlueprint.Lib.N4_5ZT
import IGBlueprint.Lib.N27_1_TubeOpen
import IGBlueprint.Lib.N27_1_WallReady
import IGBlueprint.Lib.N27_1_WallInterval
import IGBlueprint.Lib.N27_1_DirectInside
open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped NNReal ENNReal Real Classical
namespace IGBlueprint.Lib.N27_1
open IGBlueprint IGBlueprint.Lib LQGMetric

/-- IG 27.1 piece 3.06: the paired law puts positive mass on landing inside the observation. -/
theorem pairedInside {k y b : ℝ} {e : Side} {obs : Window} {c : Curve} (hk : flowing k)
    (hy : y ∈ e.ray) (hb : 0 < b) (hle : b ≤ |y|/2) (hc : Crosscut half c)
    (h0 : c.start = pt 0) (h1 : c.finish = realPt y) (ht : c.trace ⊆ tubeOf obs) :
    Positive (paired k (Word.one e (y/2) (k-4))) {z | landsIn obs (Ioo (y-b) (y+b)) z.1} := by
  obtain ⟨hyJ, hOpen, hDisj, hr⟩ := WallInterval hy hk hb hle
  obtain ⟨hw, hcum⟩ := WallReady (k := k) hy
  have hP := N5_4.n5_4_of_launch41 k (wallWord k e y) hk hw
    (fun q hq N A B hN hA hB hAB => by
      have hE := N4_1.experiment_equiv_actual_record hq.1 hN hA hB hAB
      exact ⟨hE, N4_1.agreement_common hq.1 hN hA hB hE⟩)
    e (Ioo (y-b) (y+b)) (k-4) hOpen hDisj hr c hc h0
    ⟨y, hyJ, h1.symm⟩ (tubeOf obs) univ (TubeOpen obs).1 ht univ_mem
  obtain ⟨B, hB, hBs, hpos⟩ := hP
  refine ⟨Prod.fst ⁻¹' B, measurable_fst hB, fun z hz => DirectInside (d := ∀ s, (wallWord k e y).cum s 0 = 0) hcum (hBs hz), ?_⟩
  rw [← N4_5ZT.paired_fst hk.1 hw.1, Measure.map_apply measurable_fst hB] at hpos
  exact hpos

end IGBlueprint.Lib.N27_1
