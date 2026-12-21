import IGBlueprint.Lib.N22_1BufferedCollar
import IGBlueprint.Lib.N22_1ExitSeamWindows

set_option autoImplicit false
noncomputable section
open Set Filter Topology Metric TopologicalSpace
namespace IGBlueprint.Lib.N22_1
open IGBlueprint

/-- A strictly buffered exterior support meets the retained field only
in the collar, also at the closed inner boundary of the collar. -/
theorem retained_inter_closed_buffered_side {K : Set ℂ} {a b d : ℝ}
    (ha : 0<a) (hab : a<b)
    {C : Window} (hC : Disjoint (thickening b K) (points C)) :
    thickening d K∩closure (points C)⊆points (collarWindow K a d) := by
  intro z hz
  refine ⟨hz.1,?_⟩
  intro hz'
  have hzB : z∈thickening b K := cthickening_subset_thickening' ha.le hab K hz'
  have hCL : closure (points C)⊆(thickening b K)ᶜ :=
    closure_minimal (fun x hx hx' => Set.disjoint_left.1 hC hx' hx) isOpen_thickening.isClosed_compl
  exact hCL hz.2 hzB

end IGBlueprint.Lib.N22_1
