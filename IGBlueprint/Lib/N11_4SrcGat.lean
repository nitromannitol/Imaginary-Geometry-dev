import IGBlueprint.Lib.N11_4SrcSet
import IGBlueprint.Lib.N11_4SrmTop
import IGBlueprint.Lib.N11_4SqgTop
import IGBlueprint.Lib.N11_4SqiFin
import IGBlueprint.Lib.N11_4Sqj
import IGBlueprint.Lib.N11_4SqkTop
import IGBlueprint.Lib.N11_4SqlRoot
import IGBlueprint.Lib.N11_4SqpTop
import IGBlueprint.Lib.N11_4SqpWin
import IGBlueprint.Lib.N11_4SqnRed
import IGBlueprint.Lib.N11_4Sqo
import IGBlueprint.Lib.N11_4SqqSea

/-! # Node 11.4, the middle of a walk: `GateStep`, the three gates of a stroke

The join of the eleven parts of `N11_4SqgDefs` (`gateStep_parts`). -/

set_option autoImplicit false

namespace IGBlueprint.Lib.N11_4Src
open IGBlueprint IGBlueprint.Lib

/-- The records know the wall in the windows of the boxed ends: `N11_4Scw.wallNear` and `N11_4Sqg.rayNear` are the same set. -/
theorem rayKnown : N11_4Sqg.RayKnown := fun _ _ => Set.Subset.rfl

/-- **`GateStep`** for every kind of labels which are valid. -/
theorem gateStep_valid {Adm : Profile → ℝ → Scheme → Prop} (hv : ∀ p L A, Adm p L A → ∀ e, (A e).valid p e L) (i : Bool) (k : ℝ) (p : Profile) :
    N11_4Scw.GateStep Adm i k p :=
  N11_4Sqg.gateStep_parts rayKnown N11_4Sqi.chartStep N11_4Sqj.coverStep N11_4Sqk.roomStep N11_4Sql.pickStep setStepA (N11_4Srm.setStepB hv i k p)
    N11_4Sqp.windowStep N11_4Sqn.crossStep N11_4Sqo.fitStep N11_4Sqp.apartStep N11_4Sqq.sealStep

/-- **`GateStep`** for the labels which are used. -/
theorem gateStep (i : Bool) (k : ℝ) (p : Profile) : N11_4Scw.GateStep N11_4Gek.AdmUsedK i k p :=
  gateStep_valid (fun _ _ _ h => h.used.1.redraw.1) i k p

end IGBlueprint.Lib.N11_4Src
