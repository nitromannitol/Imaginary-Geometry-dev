import IGBlueprint.Lib.N22_1LocalExistence
import IGBlueprint.Lib.N24_3StrictForwardAbsoluteExit
import IGBlueprint.Lib.N24_3StrictAbsoluteExitExistence

set_option autoImplicit false
noncomputable section
open Set Topology MeasureTheory ProbabilityTheory
open LQGMetric InteractingSLE.GFF
namespace IGBlueprint.Lib.N24_3
open IGBlueprint IGBlueprint.Lib N22_1

/-- Every admissible exit window has an actual proper marked coupling. -/
theorem exists_strict_proper_exit (p : Seed) (hp : p.good) {U V : Window}
    {m : ℂ→ℝ} (hU : properData U m) (hV : exitWindow V U) :
    ∃ J : Measure (ExitPair U),StrictExitPrescription p m V J := by
  obtain ⟨Ω,mΩ,P,hP,h,hh⟩ := GFFExist.exists_normalizedWPGFF
  letI := mΩ
  letI := hP
  obtain ⟨S,hS,hField⟩ := exists_strict_absolute_exit p hp hV hh.1
  obtain ⟨G⟩ := exists_exit_seam_setup hV.2.2.1 ⟨0,subset_closure hV.1⟩ hV.2.2.2 (le_rfl : U≤U)
  exact strict_forward_absolute_exit hh hU hV G hS hField

/-- Under the exact unique-exit clause of 22.1, the frozen choice of
exit law inherits the stronger strict-stopping prescription. -/
theorem strict_prescription_of_unique {p : Seed} (hp : p.good) {U V : Window}
    {m : ℂ→ℝ} (hU : properData U m) (hV : exitWindow V U)
    (hUnique : ∃! J : Measure (ExitPair U),ExitPrescription p m V J) :
    StrictExitPrescription p m V (exitJoint p m V U) := by
  obtain ⟨J,hJ⟩ := exists_strict_proper_exit p hp hU hV
  have hE : ExitPrescription p m V (exitJoint p m V U) :=
    Classical.epsilon_spec hUnique.exists
  obtain ⟨K,hK,hOnly⟩ := hUnique
  have hEq := (hOnly _ (strictExitPrescription_original hJ)).trans (hOnly _ hE).symm
  rwa [←hEq]

end IGBlueprint.Lib.N24_3
