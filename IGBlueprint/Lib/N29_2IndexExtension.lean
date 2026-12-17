import IGBlueprint.Lib.N29_2FieldIndex
import Mathlib.MeasureTheory.Function.FactorsThrough

set_option autoImplicit false
noncomputable section

open MeasureTheory

namespace IGBlueprint.Lib.N29_2

open IGBlueprint

/-- The integer selector is Borel on the ambient product and reads any existing alignment on
generated rays. The extension does not require the set of generated rays to be Borel. -/
theorem exists_measurable_alignedIndex {p : Seed} (hp : p.good) :
    ∃ I : PlaneRay × PlaneField → ℤ, Measurable I ∧
      ∀ e H, e.generated → ∀ j : ℤ, (e.addIndex j).aligned p H → I (e, H) = j := by
  obtain ⟨J, hJ, hj⟩ := exists_measurable_alignedIndex_on_generated hp
  let S := {y : PlaneRay × PlaneField // y.1.generated}
  let g := fun y : S => J (⟨y.1.1, y.2⟩, y.1.2)
  have hgm : Measurable g := hJ.comp (((measurable_fst.comp measurable_subtype_coe).subtype_mk).prodMk
    (measurable_snd.comp measurable_subtype_coe))
  obtain ⟨I, hI, he⟩ := hgm.exists_eq_measurable_comp (f := (Subtype.val : S → PlaneRay × PlaneField))
  refine ⟨I, hI, fun e H hg j hj' => ?_⟩
  have hi := congrFun he (⟨(e, H), hg⟩ : S)
  change J (⟨e, hg⟩, H) = I (e, H) at hi
  rw [← hi]
  exact hj (⟨e, hg⟩, H) j hj'

end IGBlueprint.Lib.N29_2
