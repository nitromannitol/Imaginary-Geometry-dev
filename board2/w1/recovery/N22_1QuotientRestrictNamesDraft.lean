import IGBlueprint.Lib.N21_2AnchorRestrict
import IGBlueprint.Lib.N22_1CutCore

set_option autoImplicit false
noncomputable section
open Set Filter Topology MeasureTheory
namespace IGBlueprint.Lib.N22_1
open IGBlueprint N21_2 N25_2 LQGMetric InteractingSLE.GFF

/-- A Borel restriction of a height-quotient field to any open
subwindow. The representative's integer height disappears again
after restriction. -/
theorem quotient_restriction_reader {A O : Window} (hAO : A≤O)
    {r : ℝ} (hr : 0<r) {α : Test O} (hα : mass α=1) :
    ∃ F : ModField O r→ModField A r,Measurable F ∧
      ∀ T : Fld O,F (reduceField r T)=reduceField r (restrictDist A T) := by
  let F (T : ModField O r) := reduceField r (restrictDist A T.rep)
  have hm : Measurable F :=
    (show Measurable (reduceField (U:=A) r) from fun _ h=>h).comp
      ((measurable_restrictDist A).comp (measurable_rep_window hr hα))
  refine ⟨F,hm,fun T=>?_⟩
  change reduceField r (restrictDist A (reduceField r T).rep)=_
  rw [rep_reduce_window hr hα,←restrictField_eq hAO,restrict_shift hAO,restrictField_eq hAO]
  symm
  exact reduce_eq_iff_window.2 ⟨-⌊T (unitTest O)/r⌋,rfl⟩

end IGBlueprint.Lib.N22_1
