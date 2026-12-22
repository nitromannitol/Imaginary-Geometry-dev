import IGBlueprint.Lib.N8_1_ConnectMoving
import IGBlueprint.Lib.StrongMarkovJoint
import IGBlueprint.Lib.N2_3Code
import IGBlueprint.Lib.N7_3OnePass
import IGBlueprint.Lib.N8_2FoldRead
import IGBlueprint.Lib.N6_2Assembly
import IGBlueprint.Lib.N7_4PassDilLaw

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical
namespace IGBlueprint.Lib.N8_1StageAlign
open IGBlueprint IGBlueprint.Lib N7_3Base N7_3Geometry N8_2PassPrem
open InteractingSLE LQGMetric N42_1RecordOperations N8_2CodeCont

attribute [local instance] CurveBorel.sphMetric CurveBorel.sph_secondCountable

theorem BankOrdered {θ : ℝ → ℝ} (hb : BijOn θ (Ioi 0) (Ioo 0 1))
    (hc : ContinuousOn θ (Ici 0)) (he : θ 0 = 0) : StrictMonoOn θ (Ioi 0) := by
  intro x hx y hy hxy
  have hx0 : (0 : ℝ) < x := hx
  have hy0 : (0 : ℝ) < y := hy
  have hinj : InjOn θ (Icc 0 y) := by
    intro a ha b hb' hab
    rcases eq_or_lt_of_le ha.1 with h1 | h1
    · rcases eq_or_lt_of_le hb'.1 with h2 | h2
      · rw [← h1, ← h2]
      · rw [← h1, he] at hab
        exact ((hb.mapsTo h2).1.ne hab).elim
    · rcases eq_or_lt_of_le hb'.1 with h2 | h2
      · rw [← h2, he] at hab
        exact ((hb.mapsTo h1).1.ne' hab).elim
      · exact hb.injOn h1 h2 hab
  have h := ContinuousOn.strictMonoOn_of_injOn_Icc hy0.le
    (by rw [he]; exact (hb.mapsTo hy).1.le) (hc.mono fun z hz => hz.1) hinj
  exact h ⟨hx0.le, hxy.le⟩ ⟨hy0.le, le_rfl⟩ hxy

end IGBlueprint.Lib.N8_1StageAlign
