import IGBlueprint.S04Local
import IGBlueprint.Lib.N5_2L
import IGBlueprint.Lib.N1_3Bare
import IGBlueprint.Lib.N27_5SignalsDefs

/-!
# Opening tests are equivalent to the bare experiment
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N27_5

open IGBlueprint IGBlueprint.Lib

theorem openLight {k : ℝ} (hk : flowing k) {R : Test} (hb : PlainLight k R) : OpenLight k R := by
  intro N o hN ho hm J hJ
  have hbare : (Launch.mk Word.bare id (fun _ => 0)).valid N :=
    N5_2L.launch_valid_id hN N1_3.bare_ready
  have h := ((IGBlueprint.n4_1 k hk.1).1 N _ o.model hN hbare ho hm).1
  have hac : J ≪ (Launch.mk Word.bare id (fun _ => 0)).experiment N k := hJ.1.1.trans h.2
  exact hac.ae_le (hb N hN)

end IGBlueprint.Lib.N27_5
