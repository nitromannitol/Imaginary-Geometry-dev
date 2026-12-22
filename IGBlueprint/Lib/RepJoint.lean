import IGBlueprint.S25Germ
import IGBlueprint.S19Data
import IGBlueprint.Lib.RepJointKer
import IGBlueprint.Lib.CurveBorel
import IGBlueprint.Lib.N2_3KK
import IGBlueprint.Lib.N2_3Phys
import IGBlueprint.Lib.N15_6

/-!
# The law of a path and its field as a kernel

The law of (path, field) is a Borel probability kernel in the variance and the word (`probKernelOn_paired`, from
`N2_3KK.exists_coupled_kernel`).
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter

namespace IGBlueprint.Lib.RepJoint

open IGBlueprint

/-- The coupled law is a Borel probability kernel in the variance and the word. -/
theorem probKernelOn_coupled :
    ProbKernelOn {p : ℝ × Word | 0 < p.1 ∧ p.2.ordered} fun p => coupled p.1 p.2 := by
  obtain ⟨L, hL, hLe⟩ := N2_3KK.exists_coupled_kernel
  exact ⟨⟨L, hL, fun p hp => hLe p.1 p.2 hp.1 hp.2⟩,
    fun p hp => N2_3KK.isProbabilityMeasure_coupled hp.1 hp.2⟩

/-- **The law of (path, field) is a Borel probability kernel** in the variance and the word. -/
theorem probKernelOn_paired :
    ProbKernelOn {p : ℝ × Word | 0 < p.1 ∧ p.2.ordered} fun p => paired p.1 p.2 := by
  refine N2_3Graph.probKernelOn_map_ae (F := fun _ (a : Stage × HField) => (a.1.path, a.2))
    (Φ := fun q => (Curve.ofRaw (PathMeasurable.raw q.2.1), q.2.2)) probKernelOn_coupled
    measurable_id (fun p hp => hp) ?_ fun p hp => ?_
  · exact (PathMeasurable.measurable_path'.comp (measurable_fst.comp measurable_snd)).prodMk
      (measurable_snd.comp measurable_snd)
  · filter_upwards [N2_3.ae_path_coupled hp.1 hp.2] with a ha
    simp only [ha]

end IGBlueprint.Lib.RepJoint
