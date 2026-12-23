import IGBlueprint.Lib.JointDiskSpec
import IGBlueprint.Lib.N66_2FinDefs
import IGBlueprint.Lib.N62_1FinNul
import IGBlueprint.Lib.N62_1FinDsk
import IGBlueprint.Lib.N47_2FinSpa

/-!
# Node 66.2: the radial path of the fusion

`radStep`: almost surely the radial path to `u` is generated at all its restarts, and every mark of its word is a force of its driver. The
law of the path comes from the law of the disk field (`N62_1Fin.Dk.diskLaw`), so no open input is used.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N66_2Fin

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N23_1Fin (AllGen ForceEq)
open IGBlueprint.Lib.N35_2Fin IGBlueprint.Lib.N47_2Fin

/-- **The marks of the word are forces of the global driver.** -/
theorem radStep : RadStep := by
  intro K w u hK hw hu
  have hK0 : 0 < K := by linarith [hK.1]
  have hleg := circ_legal' hK.1 hw hu
  obtain ⟨ε, hε, hcl⟩ := exists_cls hleg
  have h1 : ∀ᵐ r ∂radial K 0 (w.circular K u), AllGen r.W ∧ ∀ i : (w.circular K u).Idx, ForceEq r.W (r.gap (w.circular K u) i) := by
    filter_upwards [ae_good (μ := 0) hK0 hε hcl, N21_1Pair.ae_radialValidityEvent (μ := 0) hK0 hleg.1] with r hr hv
    have hA : AllGen r.W := N40_2Cor.allGen_of_event hr.1.life ⟨hr.1.contW, hr.1.contV⟩ hv
    obtain ⟨B, -, -, hrun, hWB⟩ := hr.1.run
    exact ⟨hA, run_force hrun hWB⟩
  exact N62_1Fin.field_of_radial N62_1Fin.Dk.diskLaw hK hw hu ((IGBlueprint.Lib.jointDisk_spec (b := 0) hK0).2 (w.diskConstant K u) _ hleg) h1

end IGBlueprint.Lib.N66_2Fin
