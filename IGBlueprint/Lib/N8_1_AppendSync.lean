import IGBlueprint.Lib.N8_1_ConnectMoving
import IGBlueprint.Lib.StrongMarkovJoint
import IGBlueprint.Lib.N2_3Code
import IGBlueprint.Lib.N7_3OnePass
import IGBlueprint.Lib.N8_2FoldRead
import IGBlueprint.Lib.N6_2Assembly
import IGBlueprint.Lib.N7_4PassDilLaw
import IGBlueprint.Lib.N8_1_AppendCuts
import IGBlueprint.Lib.N17_2Ends
import IGBlueprint.Lib.N7_3Base

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical
namespace IGBlueprint.Lib.N8_1StageAlign
open IGBlueprint IGBlueprint.Lib N7_3Base N7_3Geometry N8_2PassPrem
open InteractingSLE LQGMetric N42_1RecordOperations N8_2CodeCont

attribute [local instance] CurveBorel.sphMetric CurveBorel.sph_secondCountable

theorem AppendSync {s : Side} {u : Wall} {v : ℕ → Wall} {A B : Curve} {C D : ℕ → Curve}
    {x : ℝ} (hs : Sync8 s u v A C) (ht : Tendsto C atTop (𝓝 A))
    (hb : Piece8 s u A B x) (hd : ∀ n, Piece8 s (v n) (C n) (D n) x) :
    Sync8 s u v (A.join B) (fun n => (C n).join (D n)) := by
  rcases hs with ⟨hA, hC⟩ | ⟨m, L, Z, W, hZ, hW, hlim⟩
  · have key : ∀ (w : Wall) (A' B' : Curve), A' = Curve.const (pt 0) → Piece8 s w A' B' x →
        Cuts8 s w (A'.join B') (m := 0) (fun _ => x) Fin.elim0 := by
      intro w A' B' hA' h
      have hB0 : B'.start = pt 0 := by
        rw [← h.2.1, hA']
        exact curve_const_run _ _
      rw [hA', N7_3Geometry.const_join_eq hB0]
      exact ⟨h.1, Fin.elim0, fun i => i.elim0, fun i => i.elim0, fun i => i.elim0,
        fun t htt _ _ => h.2.2.2 t htt⟩
    exact Or.inr ⟨0, fun _ => x, Fin.elim0, fun _ => Fin.elim0, key u A B hA hb,
      fun n => key (v n) (C n) (D n) (hC n) (hd n), fun j => j.elim0⟩
  · refine Or.inr ⟨m + 1, Fin.snoc L x, Fin.snoc Z A.finish,
      fun n => Fin.snoc (W n) (C n).finish, AppendCuts hZ hb,
      fun n => AppendCuts (hW n) (hd n), fun j => ?_⟩
    induction j using Fin.lastCases with
    | last =>
        simp only [Fin.snoc_last]
        exact (N17_2Ends.continuous_finish.tendsto A).comp ht
    | cast j =>
        simp only [Fin.snoc_castSucc]
        exact hlim j

end IGBlueprint.Lib.N8_1StageAlign
