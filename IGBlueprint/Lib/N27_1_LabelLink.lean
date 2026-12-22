import IGBlueprint.Lib.N27_1_LabelLinkPlane
import IGBlueprint.Lib.N27_1_LabelProper
import IGBlueprint.Lib.N27_1_SliceLabels

/-! One kernel over the whole physical slice of one label, on either domain, and
the countably many slices under the law given the record (Node 27.1, pieces 12c
and 12d). -/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N27_1.Q025

open IGBlueprint IGBlueprint.Lib LQGMetric
open IGBlueprint.Lib.N27_1 N25_6

namespace Items
namespace Transfer

variable {k : ℝ} {Ω : Type} [MeasurableSpace Ω] {d : Exp Ω} {j : ℕ} {p : d.Plan}

-- 12c.
theorem labelLink (hk : flowing k) (ten : I10) (hv : d.valid k)
    (hp : d.prepared k j p) (l : ℕ) {B O : Window} (hB : exitWindow B O)
    (hO : insideCompactly O (around d.b.U (d.z l))) :
    ∃ K : Kernel (Fld O) PlaneRay, seam k B O K ∧
      ∀ᵐ H ∂d.P.map d.h, linked d.b.U (d.z l) ((p.K H).map (fun v => v l)) B
        (K (moveField O (d.z l) (d.θ * (Seed.flow k 0 0).σ) H)) := by
  by_cases hu : d.b.U = ⊤
  · exact labelLink_plane hk ten hv hp hu l hB hO
  · exact labelLink_proper hk ten hv hp hu l hB hO

-- 12d.
theorem sliceLabels (hk : flowing k) (ten : I10) (hv : d.valid k)
    (hp : d.prepared k j p) : ∀ᵐ r ∂d.P.map d.rc, allLabels d p k r :=
  sliceLabels_of_link hv hp fun l _ _ hB hO => labelLink hk ten hv hp l hB hO

end Transfer
end Items

end IGBlueprint.Lib.N27_1.Q025
