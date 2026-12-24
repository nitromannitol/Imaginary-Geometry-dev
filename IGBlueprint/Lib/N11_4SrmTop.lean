import IGBlueprint.Lib.N11_4SrmY
import IGBlueprint.Lib.N11_4SrlTop
import IGBlueprint.Lib.N11_4SrlAsm
import IGBlueprint.Lib.N11_4Srn

/-! # Node 11.4, the middle of a walk: `SetStepB`, the sets and the arcs at the second end

The join of the four parts: `N11_4Srl.nestStep`, `readXStep`, `readYStep`, `N11_4Srn.lineStep`. -/

set_option autoImplicit false

namespace IGBlueprint.Lib.N11_4Srm
open IGBlueprint IGBlueprint.Lib

/-- **`SetStepB`.** -/
theorem setStepB {Adm : Profile → ℝ → Scheme → Prop} (hv : ∀ p L A, Adm p L A → ∀ e, (A e).valid p e L)
    (i : Bool) (k : ℝ) (p : Profile) : N11_4Sqg.SetStepB Adm i k p :=
  N11_4Srl.setStepB_of hv N11_4Srl.nestStep readXStep readYStep N11_4Srn.lineStep i k p

end IGBlueprint.Lib.N11_4Srm
