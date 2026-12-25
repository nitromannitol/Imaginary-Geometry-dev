import IGBlueprint.Lib.N76_4Defs

/-! Node 76.4: a Borel set of full measure all of whose curves have a removable trace, for a
measure under which the trace is almost surely removable. It need not be the set of all such
curves. -/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set

namespace IGBlueprint.Lib.N76_4

theorem removable_set (P : Measure Curve) (h : ∀ᵐ A ∂P, SeamRemovable A.trace) :
    ∃ S : Set Curve, MeasurableSet S ∧ (∀ᵐ A ∂P, A ∈ S) ∧ ∀ A ∈ S, SeamRemovable A.trace := by
  set B : Set Curve := {A | ¬SeamRemovable A.trace} with hB
  have h0 : P (toMeasurable P B) = 0 := by
    rw [measure_toMeasurable]
    exact ae_iff.1 h
  refine ⟨(toMeasurable P B)ᶜ, (measurableSet_toMeasurable P B).compl,
    measure_eq_zero_iff_ae_notMem.1 h0, fun A hA => ?_⟩
  by_contra hn
  exact hA (subset_toMeasurable P B hn)

end IGBlueprint.Lib.N76_4
