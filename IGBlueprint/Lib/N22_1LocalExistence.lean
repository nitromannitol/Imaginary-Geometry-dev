import IGBlueprint.Lib.N22_1ForwardAbsoluteExit
import IGBlueprint.Lib.N22_1AbsoluteExitExistence

set_option autoImplicit false
noncomputable section
open Set Topology MeasureTheory ProbabilityTheory
open LQGMetric InteractingSLE.GFF
namespace IGBlueprint.Lib.N22_1
open IGBlueprint IGBlueprint.Lib

/-- Every admissible exit window has an actual proper marked coupling. -/
theorem exists_proper_exit (p : Seed) (hp : p.good) {U V : Window}
    {m : ℂ→ℝ} (hU : properData U m) (hV : exitWindow V U) :
    ∃ J : Measure (ExitPair U),ExitPrescription p m V J := by
  obtain ⟨Ω,mΩ,P,hP,h,hh⟩ := GFFExist.exists_normalizedWPGFF
  letI := mΩ
  letI := hP
  obtain ⟨S,hS,hField⟩ := exists_absolute_exit p hp hV hh.1
  obtain ⟨G⟩ := exists_exit_seam_setup hV.2.2.1 ⟨0,subset_closure hV.1⟩ hV.2.2.2 (le_rfl : U≤U)
  exact forward_absolute_exit hh hU hV G hS hField

end IGBlueprint.Lib.N22_1
