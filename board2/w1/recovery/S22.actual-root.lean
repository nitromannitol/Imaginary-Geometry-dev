import IGBlueprint.S22Data
import IGBlueprint.Lib.N22_1FullLocalUnique
import IGBlueprint.Lib.N22_1RootAssembly
import IGBlueprint.Lib.N22_1LocalGraphUnique

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint
/-- 22.1. Through every compact exit. The regular field is absolute,
with fixed insertions restored by Seed.total. The graph conclusion
uses geometric observation, without the integer. -/
theorem n22_1 (p : Seed) (U : Window) (m : ℂ → ℝ) (hp : p.good) (hU : properData U m) :
    (∀ V, exitWindow V U →
      let J := exitJoint p m V U
      (∃! J' : Measure (ExitPair U), ExitPrescription p m V J') ∧
      (∀ τ, exitStop V J τ → posterior J τ) ∧
      ∀ O, exitWindow O U → insideCompactly V O →
        HasLawOn (exitJoint p m O U) (exitRestrict V) J ∧ (PlaneGraph p → ExitGraph p m V O U)) ∧
    (∃ V, Exhausts U V) ∧
    (∀ V, Exhausts U V → ∃! J, Maximal p U m V J) ∧
    (PlaneGraph p → ProperGraph p U m) := by
  have hLocal (V : Window) (hV : exitWindow V U) :
      ∃! J : Measure (ExitPair U),ExitPrescription p m V J :=
    IGBlueprint.Lib.N22_1.local_exit_unique p hp hU hV
  exact IGBlueprint.Lib.N22_1.n22_1_assemble p U m hp hU hLocal
    (fun V O hV hO hVO hGraph=>
      IGBlueprint.Lib.N22_1.local_graph_of_unique p hp hU hV hO hVO (hLocal V hV) hGraph)

end IGBlueprint
