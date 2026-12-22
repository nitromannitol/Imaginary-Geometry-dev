import IGBlueprint.Lib.N27_1_CutProper
import IGBlueprint.Lib.N27_1_CutPlane
import IGBlueprint.Lib.N27_1_EarlyStop
import IGBlueprint.Lib.N27_1_AllPatches

/-! Node 27.1, item 8: the atlas of recorded means at the early and final cuts. -/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N27_1.Q025
open IGBlueprint IGBlueprint.Lib LQGMetric
open IGBlueprint.Lib.N27_1 N25_6
open N22_1 InteractingSLE.GFF
open N25_2

namespace Items

theorem atlas {k : ℝ} (hk : flowing k) : I8 k := by
  constructor
  · intro U V m J τ hu hv hj ht
    obtain ⟨M,h⟩ := cutProper hk hu hv hj ht
    refine ⟨M,h.1,h.2.1,?_⟩
    intro q
    obtain ⟨M₁,h₁⟩ := cutProper hk hu hv hj (earlyStop (q:=q) ht)
    refine ⟨M₁,h₁.1,?_⟩
    filter_upwards [h₁.2.1,allPatches h q h₁] with x hmu ha
    refine ⟨hmu,?_⟩
    intro c r hr hr' f _ hsub hcomp
    exact ha c r hr hr' ⟨hsub,hcomp⟩
  · intro V S τ hv hj hp ht
    obtain ⟨M,h⟩ := cutPlane hk hv hj hp ht
    refine ⟨M,h.1,h.2.1,?_⟩
    intro q
    obtain ⟨M₁,h₁⟩ := cutPlane hk hv hj hp (earlyStop (q:=q) ht)
    refine ⟨M₁,h₁.1,?_⟩
    filter_upwards [h₁.2.1,allPatches h q h₁] with x hmu ha
    refine ⟨hmu,?_⟩
    intro c r hr hr' f _ hsub hcomp
    exact ha c r hr hr' ⟨hsub,hcomp⟩

end Items
end IGBlueprint.Lib.N27_1.Q025
