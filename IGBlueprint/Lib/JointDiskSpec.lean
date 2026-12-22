import IGBlueprint.Lib.N40_2CorDict

/-!
# The joint choice `jointDisk` is a version of the radial path
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib

/-- `jointDisk` is measurable, and for a legal word it gives the path of the coupling. -/
theorem jointDisk_spec {K b : ℝ} (hK : 0 < K) : Measurable (jointDisk K b) ∧
    ∀ (C : ℝ) (a : CircleWord), a.legal → DiskVersion K b C a (fun h => jointDisk K b ((C,a),h)) := by
  refine Classical.epsilon_spec (p := fun G : (ℝ × CircleWord) × DiskField → Radial =>
    Measurable G ∧ ∀ (C : ℝ) (a : CircleWord), a.legal →
      DiskVersion K b C a (fun h => G ((C,a),h)))
    ⟨fun x => RepDisk.diskVersion' K b x.1.1 x.1.2 x.2, ?_, fun C a ha => N40_2Cor.version_legal hK ha⟩
  exact RepDisk.measurable_diskVersion'.comp
    ((measurable_const.prodMk (measurable_const.prodMk measurable_fst.fst)).prodMk
      (measurable_fst.snd.prodMk measurable_snd))

end IGBlueprint.Lib
