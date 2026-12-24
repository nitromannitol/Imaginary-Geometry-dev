import IGBlueprint.Lib.N78_MyeWrd
import IGBlueprint.Lib.N78_MhgAna
import IGBlueprint.Lib.N78_MucAsm

/-!
# Node 78.1, the root of `means_exist`: `goodPairs_nullMeasurable`

The marked cuts with an ordered pair form a projection of a Borel set (`N78_Muc.marked_an`, `N78_Mhg.ord_ana`), and an ordered pair misses the pole
(`Root782.ordered_no_pole`).
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter

namespace IGBlueprint.Lib.N78_Mye

open IGBlueprint IGBlueprint.E3
open IGBlueprint.Lib.N77_1Fin (Ana)

attribute [-instance] IGBlueprint.curveTopology

/-- **The words of `goodPairs_nullMeasurable`.** -/
theorem goodPairsMeas : GoodPairsMeas := by
  intro M _
  have i1 : StandardBorelSpace Curve := N56_3Fin.borel_curve
  have i5 : StandardBorelSpace (AnnularCut × DirectedPair) := inferInstanceAs (StandardBorelSpace (AnnularCut × Curve × Curve))
  have h0 : Ana fun w : AnnularCut × DirectedPair => w.1.marked ∧ w.1.ordered w.2 := by
    have h1 := (N78_Mhg.ord_ana true).comp (f := fun w : AnnularCut × DirectedPair => ((w.1, w.2.1), w.2.2))
      ((measurable_fst.prodMk measurable_snd.fst).prodMk measurable_snd.snd)
    refine ((N78_Muc.marked_an.comp (f := fun w : AnnularCut × DirectedPair => w.1) measurable_fst).and h1).congr fun w => ?_
    exact ⟨fun k => ⟨k.1, k.2.2⟩, fun k => ⟨k.1, k.1.2.2.2.1, k.2⟩⟩
  have h2 : NullMeasurableSet {w : AnnularCut × DirectedPair | w.1.marked ∧ w.1.ordered w.2} M :=
    (h0.null M.toFinite).mono_ac (absolutelyContinuous_toFinite M)
  convert h2 using 2
  ext w
  exact ⟨fun k => ⟨k.1, k.2.1⟩, fun k => ⟨k.1, k.2, (Root782.ordered_no_pole _ _ k.2).1, (Root782.ordered_no_pole _ _ k.2).2⟩⟩

end IGBlueprint.Lib.N78_Mye
