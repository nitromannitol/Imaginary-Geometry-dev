import IGBlueprint.Lib.PrintedP1StopValuesStmt
import IGBlueprint.Lib.PrintedP1UpTo
import IGBlueprint.Lib.PrintedP1TailFinal

/-!
# The values at a stopping time which may or may not be the end

The lifts, the grounded means and the limit are those of the law of the field given the path up to the
stopping time. On the event that the stopping time is past every exit time they are the lifts at
the exits of the windows, and there the values follow as for the whole path.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set
open scoped Classical

namespace IGBlueprint.PrintedIV.Tail

/-- **The values at a stopping time on the event that it is past every exit time**, on the
Caccioppoli inequality. -/
theorem printedStopValues (hC : CaccioppoliStmt) : PrintedStopValuesStmt := by
  intro p hp hq U m hU W hW J hJ σ hσ
  obtain ⟨F, Mi, M, ⟨h1, h2, h3, h4, h5, h6⟩, hlift⟩ :=
    IGBlueprint.PrintedIV.UpTo.printed_upTo_lifted_end p hp hq U m hU W hW J hJ σ hσ
  have hlaw : LawUpToClosure p m W J σ F Mi M := by
    refine ⟨h1, h2, h3, h4, h5, fun φ => (h6 φ).trans (Filter.Eventually.of_forall fun x => ?_)⟩
    dsimp only
    rw [IGBlueprint.PrintedIV.Holes.greenCov_closure _ _ φ.continuous φ.continuous]
  refine ⟨F, Mi, M, hlaw, ?_⟩
  filter_upwards [IGBlueprint.PrintedIV.Whole.printed_stop_closure_harmonic σ p hp hq U m hU W hW J
      hJ F Mi M hlaw,
    printedTailValuesEnd hC p hp hq U m hU W hW J hJ σ F Mi M hlaw hlift] with x hh ht hσx
  exact ⟨hh hσx, ht hσx⟩

end IGBlueprint.PrintedIV.Tail
