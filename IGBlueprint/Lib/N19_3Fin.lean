import IGBlueprint.Lib.N19_3FinAsm
import IGBlueprint.Lib.N19_3FinMove
import IGBlueprint.Lib.N19_3FinKid
import IGBlueprint.Lib.N19_3FinComp

/-!
# Node 19.3: reversal by complementing the profiles

The steps `ArcStep`, `LawStep`, `KidStep`, `CutStep`, `MoveStep` and `CompStep` of `N19_3FinDefs`, put together.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory

namespace IGBlueprint.Lib.N19_3Fin

open IGBlueprint IGBlueprint.Lib

theorem cut_step : CutStep := cut_of kidStep

theorem move_step : MoveStep := move_of cut_step

/-- **Node 19.3.** -/
theorem n19_3 (K : ℝ) (hK : 8 ≤ K) (w : Word) (hw : w.filling K) (hn : w.nonneg)
    (U : Region) (x y : Sph) (f : SphereMap) (hf : StripChart f U x y) :
    backwards (chordIn f K w) = chordIn (f ∘ exchange) K (w.complement K) :=
  n19_3_of move_step compStep K hK w hw hn U x y f hf

end IGBlueprint.Lib.N19_3Fin
