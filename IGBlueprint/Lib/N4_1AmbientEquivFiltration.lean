import IGBlueprint.Lib.N4_1AmbientSamplingUsual

/-! Equivalent probabilities have identical usual augmented filtrations,
including the initial null events in the inverse-capacity filtration. -/
set_option autoImplicit false
noncomputable section
open Set MeasureTheory ProbabilityTheory InteractingSLE InteractingSLE.Ito InteractingSLE.Ito.GenCont
open scoped NNReal
namespace IGBlueprint.Lib.N4_1
variable {Ω : Type} {mΩ : MeasurableSpace Ω} {P Q : Measure Ω}
    {F : Filtration ℝ≥0 mΩ}

theorem ambient_nullSets_equiv (hQP : Q ≪ P) (hPQ : P ≪ Q) :
    nullSets P=nullSets Q := by
  unfold nullSets
  congr 1
  ext A
  exact and_congr_right fun _ => ⟨fun h => hQP h, fun h => hPQ h⟩

theorem ambient_usual_equiv (hQP : Q ≪ P) (hPQ : P ≪ Q) :
    usualAugmentation F P=usualAugmentation F Q := by
  rw [usualAugmentation_eq_rightCont,usualAugmentation_eq_rightCont]
  congr 1
  ext t
  rw [nullAugmented_apply,nullAugmented_apply,ambient_nullSets_equiv hQP hPQ]

theorem ambient_usual_of_null [F.IsRightContinuous] (hnull : nullSets P≤F 0) :
    usualAugmentation F P=F := by
  have he : nullAugmented F P=F := by
    ext t
    rw [nullAugmented_apply,sup_eq_left.2 (hnull.trans (F.mono bot_le))]
  rw [usualAugmentation_eq_rightCont,he,Filtration.IsRightContinuous.eq]

end IGBlueprint.Lib.N4_1
