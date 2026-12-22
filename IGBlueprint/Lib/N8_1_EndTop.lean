import IGBlueprint.Lib.N8_1_ConnectMoving
import IGBlueprint.Lib.StrongMarkovJoint
import IGBlueprint.Lib.N2_3Code
import IGBlueprint.Lib.N7_3OnePass
import IGBlueprint.Lib.N8_2FoldRead
import IGBlueprint.Lib.N6_2Assembly
import IGBlueprint.Lib.N7_4PassDilLaw
import IGBlueprint.Lib.N8_2From73
import IGBlueprint.Lib.N8_1_JourneySub
import IGBlueprint.Lib.N8_1_PassCases
import IGBlueprint.Lib.N8_1_ScaleSequence
import IGBlueprint.Lib.N8_1_ScalePath
import IGBlueprint.Lib.N8_1_TopAffine
import IGBlueprint.Lib.N8_1_ScaleAffine
import IGBlueprint.Lib.N8_1_NormalLimit
import IGBlueprint.Lib.N8_1_ScaledUniform
import IGBlueprint.Lib.N8_1_FireSync

/-! 8.1/120: a stage of infinite lifetime ends every journey. -/
set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical
namespace IGBlueprint.Lib.N8_1StageAlign
open IGBlueprint IGBlueprint.Lib N7_3Base N7_3Geometry N8_2PassPrem
open InteractingSLE LQGMetric N42_1RecordOperations N8_2CodeCont

theorem EndTop {k : ℝ} {s : Side} {u : Wall} {v : ℕ → Wall} {p : CodedCursor} {q : ℕ → CodedCursor}
    (h : Journey8 k s u v p q) (hk : ordinary k) (hr : p.2.1.ready) {a : Stage} {b : ℕ → Stage}
    (ha : FireOK k s p.2.1 a) (hb : ∀ n, FireOK k s (q n).2.1 (b n))
    (hs : Source8 k s u p a) (hd : ∀ n, Source8 k s (v n) (q n) (b n))
    {ε : ℕ → ℝ} (he : Tendsto ε atTop (𝓝 0)) (hm : ∀ n, AlignAt p.2.1 (q n).2.1 (ε n) a (b n)) (ht : a.life = ⊤) :
    End8 s u v (afterFire p a) (fun n => afterFire (q n) (b n)) := by
  obtain ⟨d, hd1, hsc, hlife, -⟩ := ScaleSequence ha hb he hm
  have htb : ∀ n, (b n).life = ⊤ := fun n => (hlife n).2 ht
  have hc := pass_cases h.travel.good h.travel.goods h.travel.moving
  have hA := TopAffine hk h.walls.1 hs hr ha ht
  have hAq := fun n =>
    TopAffine hk (h.walls.2.1 n).1 (hd n) ((hc.1 n).2 hr) (hb n) (htb n)
  have free : ∀ (w : Wall) (C : Curve), ArcGood8 s w C → Free8 s C := by
    rintro w C ⟨P, rfl, -, hP, rfl⟩
    exact ⟨hP.2.2.1, hP.2.1, hP.2.2.2.1⟩
  have hsa := fun n => ScaleAffine (continuous_foldChart (q n).1) hA.1 (hAq n).1
    (NNReal.coe_pos.2 (hsc n).pos) (ScalePath (hsc n) ha.1).2.2.1 (hAq n).2.2
  have hU := ScaledUniform hA.1 h.travel.charts hd1 (fun n => NNReal.coe_pos.2 (hsc n).pos)
  refine ⟨hA.2.1, fun n => (hAq n).2.1, FireSync h.travel h.past ha hb hs hd,
    NormalLimit (free _ _ hA.2.1) (fun n => free _ _ (hAq n).2.1) hA.2.2 hsa hU, ?_,
    fun n => ?_⟩
  · unfold afterFire; rw [if_pos ht]
  · show (afterFire (q n) (b n)).2.2.1 = true
    unfold afterFire; rw [if_pos (htb n)]

end IGBlueprint.Lib.N8_1StageAlign
