import IGBlueprint.Lib.N79_1DkfFollowMerge
import IGBlueprint.Lib.N79_1DkfFollowDisk

/-! Taken over from the other group: `IGBlueprint/Lib/N79_1FollowAll.lean`, branch `group-a/open-pieces`, commit a7d34a9e, text and names unchanged. -/


/-!
# The plane flow line is followed by short disk rays

`partFollow_all`: at every time the plane line is followed near that time by a short ray of the disk field from a
seed of any dense sequence.
-/

set_option autoImplicit false

open Set Filter Topology MeasureTheory ProbabilityTheory Metric

namespace IGBlueprint.QLines

open scoped NNReal ENNReal Real Classical
open LQGMetric InteractingSLE.GFF
open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N79_1RadialRay IGBlueprint.Lib.N28_2Fin IGBlueprint.Lib.N28_4Fin

/-- The clause of following, for good parameters, a dense sequence of seeds and the plane graph property. -/
theorem partFollow_all (p : PairParameters) (w : ℕ → ℂ) (hp : p.good) (hG : PlaneGraph (sd p.q)) (hw : DenseRange w) :
    PartFollow p w :=
  partFollow_of p w hp hG (partMerge_all p w hp hG hw) (partDisk_all p w hp hG)

end IGBlueprint.QLines
