import IGBlueprint.Lib.N29_2FieldIndex

set_option autoImplicit false
noncomputable section
open Set Filter Topology MeasureTheory

namespace IGBlueprint.Lib.N29_1
open IGBlueprint N29_2

/-- The bank sequence extends to a Borel real observation of the actual field
and normalized ray, wherever that ray is generated. -/
theorem exists_measurable_bankRead (p : Seed) :
    ∃ B : ℕ → PlaneRay × PlaneField → ℝ, (∀ n, Measurable (B n)) ∧
      ∀ n e (he : e.generated) H, B n (e,H) = selectedBankRead p n (⟨e,he⟩,H) := by
  let S := {y : PlaneRay × PlaneField // y.1.generated}
  let g := fun n (y : S) => selectedBankRead p n (⟨y.1.1,y.2⟩,y.1.2)
  have hg (n : ℕ) : Measurable (g n) :=
    (measurable_selectedBankRead p n).comp (((measurable_fst.comp measurable_subtype_coe).subtype_mk).prodMk
      (measurable_snd.comp measurable_subtype_coe))
  choose B hB he using fun n => (hg n).exists_eq_measurable_comp (f := (Subtype.val : S → PlaneRay × PlaneField))
  exact ⟨B,hB,fun n e hg H => (congrFun (he n) (⟨(e,H),hg⟩ : S)).symm⟩


end IGBlueprint.Lib.N29_1
