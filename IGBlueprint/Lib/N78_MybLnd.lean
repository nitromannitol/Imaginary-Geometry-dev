import IGBlueprint.Lib.N78_MxaSym
import IGBlueprint.Lib.N78_MokLnd

/-!
# Node 78.1, the means: `LandedMeas`

The pairs whose first path lands in its receiver form a projection of a Borel set among the marked cuts (`N78_Mok.lands_ana`).
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter

namespace IGBlueprint.Lib.N78_Myb

open IGBlueprint
open IGBlueprint.Lib.N77_1Fin (Ana)

attribute [-instance] IGBlueprint.curveTopology

/-- **The pairs whose first path lands form a null measurable set.** -/
theorem landedMeas : N78_Mxa.LandedMeas := by
  intro M _ h
  have i1 : StandardBorelSpace Curve := N56_3Fin.borel_curve
  have i5 : StandardBorelSpace (AnnularCut × DirectedPair) := inferInstanceAs (StandardBorelSpace (AnnularCut × Curve × Curve))
  have h1 : Ana fun w : AnnularCut × DirectedPair => w.1.marked ∧ w.2.1.finish ∈ w.1.receive false :=
    (N78_Mok.lands_ana false).comp (f := fun w : AnnularCut × DirectedPair => (w.1, w.2.1)) (measurable_fst.prodMk measurable_snd.fst)
  have h2 : NullMeasurableSet {w : AnnularCut × DirectedPair | w.1.marked ∧ w.2.1.finish ∈ w.1.receive false} M :=
    (h1.null M.toFinite).mono_ac (absolutelyContinuous_toFinite M)
  refine h2.congr (Filter.eventuallyEqSet_iff.2 ?_)
  filter_upwards [h] with w hw
  exact ⟨fun k => k.2, fun k => ⟨hw.1, k⟩⟩

end IGBlueprint.Lib.N78_Myb
