import IGBlueprint.Lib.N8_1_ConnectMoving
import IGBlueprint.Lib.StrongMarkovJoint
import IGBlueprint.Lib.N2_3Code
import IGBlueprint.Lib.N7_3OnePass
import IGBlueprint.Lib.N8_2FoldRead
import IGBlueprint.Lib.N6_2Assembly
import IGBlueprint.Lib.N7_4PassDilLaw
import IGBlueprint.Lib.N8_2From73
import IGBlueprint.Lib.N8_1_JourneySub
import IGBlueprint.Lib.N8_1_ScaleSequence
import IGBlueprint.Lib.N8_1_FiniteTravel
import IGBlueprint.Lib.N8_1_FireSync

/-! 8.1/121: a stage of finite lifetime lowers the separated site count. -/
set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical
namespace IGBlueprint.Lib.N8_1StageAlign
open IGBlueprint IGBlueprint.Lib N7_3Base N7_3Geometry N8_2PassPrem
open InteractingSLE LQGMetric N42_1RecordOperations N8_2CodeCont

theorem ContinueFire {k : ℝ} {s : Side} {u : Wall} {v : ℕ → Wall} {p : CodedCursor} {q : ℕ → CodedCursor}
    (h : Journey8 k s u v p q) (hk : ordinary k) (hr : p.2.1.ready) {a : Stage} {b : ℕ → Stage}
    (ha : FireOK k s p.2.1 a) (hb : ∀ n, FireOK k s (q n).2.1 (b n))
    (hs : Source8 k s u p a) (hd : ∀ n, Source8 k s (v n) (q n) (b n))
    {ε : ℕ → ℝ} (he : Tendsto ε atTop (𝓝 0)) (hm : ∀ n, AlignAt p.2.1 (q n).2.1 (ε n) a (b n))
    (hp : 0 < a.life) (ht : a.life ≠ ⊤)
    (hx : Realized k s u (afterFire p a))
    (hy : ∀ n, (b n).life ≠ ⊤ → Realized k s (v n) (afterFire (q n) (b n))) :
    sepSiteCount s (afterFire p a).2.1 < sepSiteCount s p.2.1 ∧
    ∃ M : ℕ, Journey8 k s u (fun n => v (n+M)) (afterFire p a)
      (fun n => afterFire (q (n+M)) (b (n+M))) := by
  have hfin := ha.2.2.2.2.2.2.1 a.life.toNNReal (ENNReal.coe_toNNReal ht)
  have hfr : a.toDrive.frozen p.2.1 := ha.2.2.2.2.2.2.2.2
  refine ⟨?_, ?_⟩
  · have hw : (afterFire p a).2.1 = a.reword p.2.1 a.life.toNNReal := by
      unfold afterFire
      rw [if_neg ht]
      exact N42_1WordReads.rewordC_eq hfr _
    rw [hw]
    exact hfin.2.1
  obtain ⟨M, hM⟩ := FiniteTravel hk h.travel ha hb hp ht he hm
  have hM' : Tendsto (fun n : ℕ => n + M) atTop atTop := tendsto_add_atTop_nat M
  obtain ⟨-, -, -, hlife, -⟩ := ScaleSequence ha hb he hm
  exact ⟨M, hM, WallSub h.walls hM', SyncSub (FireSync h.travel h.past ha hb hs hd) hM', hx,
    fun n => hy _ (fun e => ht ((hlife _).1 e))⟩

end IGBlueprint.Lib.N8_1StageAlign
