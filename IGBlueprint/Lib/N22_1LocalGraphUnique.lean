import IGBlueprint.Lib.N22_1LocalGraph
import IGBlueprint.S22Data

set_option autoImplicit false
noncomputable section
open MeasureTheory
namespace IGBlueprint.Lib.N22_1
open IGBlueprint

/-- The actual local graph prescription supplies the frozen graph
statement whenever local uniqueness identifies the chosen exit joint. -/
theorem local_graph_of_unique (p : Seed) (hp : p.good) {U V O : Window}
    {m : ℂ→ℝ} (hU : properData U m) (hV : exitWindow V U)
    (hO : exitWindow O U) (hVO : insideCompactly V O)
    (hUnique : ∃! J : Measure (ExitPair U),ExitPrescription p m V J)
    (hGraph : PlaneGraph p) : ExitGraph p m V O U := by
  obtain ⟨J,hJ,hRec⟩ := exists_proper_exit_graph p hp hU hV hO hVO hGraph
  have hSpec : ExitPrescription p m V (exitJoint p m V U) :=
    Classical.epsilon_spec hUnique.exists
  obtain ⟨L,hL,hUni⟩ := hUnique
  have hEq : exitJoint p m V U=J := (hUni _ hSpec).trans (hUni _ hJ).symm
  unfold ExitGraph
  rw [hEq]
  exact hRec

end IGBlueprint.Lib.N22_1
