import IGBlueprint.Lib.N8_1_ReadCuts
import IGBlueprint.Lib.N8_1_CoMoving
import IGBlueprint.Lib.N8_1_RealInverse
import IGBlueprint.Lib.N8_1_FullChart
import IGBlueprint.Lib.N8_1_LocalChange
import IGBlueprint.Lib.N8_1_RemRead
import IGBlueprint.Lib.N7_4CurveTools

/-! 8.1/103: the remaining walls move together -/

set_option autoImplicit false

noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N8_1StageAlign
open IGBlueprint IGBlueprint.Lib N7_3Base N7_3Geometry N8_2PassPrem
open InteractingSLE LQGMetric N42_1RecordOperations N8_2CodeCont

attribute [local instance] CurveBorel.sphMetric CurveBorel.sph_secondCountable

theorem RemMoving {s : Side} {u : Wall} {v : ℕ → Wall} {C : Curve} {D : ℕ → Curve}
    (hg : ArcGood8 s u C) (hd : ∀ n, ArcGood8 s (v n) (D n))
    (hs : Sync8 s u v C D) (hu : Uniform8 (inc8 s C) (fun n => inc8 s (D n))) :
    WallMoving (rem8 s u C) (fun n => rem8 s (v n) (D n)) := by
  have hfree : Free8 s C := by
    obtain ⟨P, rfl, rfl, hp, rfl⟩ := hg
    exact ⟨hp.2.2.1, hp.2.1, hp.2.2.2.1⟩
  rcases hs with ⟨hC, -⟩ | ⟨m, L, Z, W, hc, hcn, hW⟩
  · have hfin : C.finish = pole := hfree.2.1.2.1
    rw [hC, N7_4.curve_finish_const] at hfin
    exact absurd hfin (OnePoint.coe_ne_infty 0)
  · obtain ⟨b, hb, hbp, hbZ, hrem⟩ := ReadCuts hg hc
    have h' := fun n => ReadCuts (hd n) (hcn n)
    choose a ha hap haW harem using h'
    rw [hrem, funext harem]
    refine CoMoving L hb hbp ha hap fun j => ?_
    obtain ⟨hcont, hinj, -⟩ := FullChart hfree
    have ht : Tendsto (fun n => inc8 s (D n) (realPt (s.sign * a n j))) atTop
        (𝓝 (inc8 s C (realPt (s.sign * b j)))) := by
      rw [hbZ j]
      exact (hW j).congr fun n => (haW n j).symm
    have h := (RealInverse hcont hinj hu ht).const_mul s.sign
    have hss : s.sign * s.sign = 1 := by cases s <;> norm_num [Side.sign]
    simpa only [← mul_assoc, hss, one_mul] using h

end IGBlueprint.Lib.N8_1StageAlign
