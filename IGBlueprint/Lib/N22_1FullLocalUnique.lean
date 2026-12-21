import IGBlueprint.Lib.N22_1AbsoluteExitUnique
import IGBlueprint.Lib.N22_1LocalUniquenessTransfer

set_option autoImplicit false
noncomputable section
open MeasureTheory
open LQGMetric InteractingSLE.GFF
namespace IGBlueprint.Lib.N22_1
open IGBlueprint

theorem local_exit_unique (p : Seed) (hp : p.good) {U V : Window} {m : ℂ→ℝ}
    (hU : properData U m) (hV : exitWindow V U) :
    ∃! J : Measure (ExitPair U),ExitPrescription p m V J := by
  obtain ⟨Ω,mΩ,P,hP,h,hh⟩ := GFFExist.exists_normalizedWPGFF
  letI := mΩ
  letI := hP
  exact proper_exit_unique_of_absolute hh hp hU hV
    (fun S₁ S₂ hS₁ hS₂ hF₁ hF₂=>absolute_exit_unique hh.1 hp hV hS₁ hS₂ hF₁ hF₂)

end IGBlueprint.Lib.N22_1
