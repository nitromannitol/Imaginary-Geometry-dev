import IGBlueprint.Lib.N2_3Obs
import LQGMetric.Field.StandardBorelDist

/-! Containment of the random relatively closed wall in a fixed open
neighborhood is measurable in the actual window observation, including
unbounded original domains. -/

set_option autoImplicit false
noncomputable section

open Set Filter Topology MeasureTheory
open IGBlueprint LQGMetric

namespace IGBlueprint.Lib.N30_2ContainmentEvent

/-- The window coding sees whether the wall lies in an arbitrary fixed
open set, via compact exhaustion of the original domain. -/
theorem measurableSet_wall_subset_open (U : Window) {O : Set ℂ} (hO : IsOpen O) :
    MeasurableSet {A : Window | points U \ points A ⊆ O} := by
  have he : {A : Window | points U \ points A ⊆ O} =
      ⋂ n : ℕ, {A : Window | ((exhaustK U n : Set ℂ) \ O) ⊆ points A} := by
    ext A
    simp only [mem_setOf_eq,mem_iInter]
    constructor
    · intro h n z hz
      by_contra hn
      exact hz.2 (h ⟨exhaustK_subset U n hz.1,hn⟩)
    · intro h z hz
      by_contra hzo
      obtain ⟨n,hn⟩ := exists_exhaustK_superset U isCompact_singleton (singleton_subset_iff.2 hz.1)
      exact hz.2 (h n ⟨hn (mem_singleton z),hzo⟩)
  rw [he]
  exact MeasurableSet.iInter fun n => N2_3.measurableSet_subset_window ((exhaustK U n).isCompact.diff hO)

/-- If the complement window is recovered from a record, then the
wall-containment event is known modulo the original measure from it. -/
theorem known_wall_subset_open_of_recovers {Ω X : Type} [MeasurableSpace Ω] [MeasurableSpace X]
    {P : Measure Ω} {R : Ω → X} {A : Ω → Window} (hR : Recovers P R A)
    (U : Window) {O : Set ℂ} (hO : IsOpen O) : Known P (observed R) {ω | points U \ points (A ω) ⊆ O} := by
  obtain ⟨hR,f,hf,ha⟩ := hR
  refine ⟨R ⁻¹' (f ⁻¹' {W : Window | points U \ points W ⊆ O}),?_,?_⟩
  · exact ⟨_,hf (measurableSet_wall_subset_open U hO),rfl⟩
  · filter_upwards [ha] with ω hw
    change points U \ points (A ω) ⊆ O ↔ points U \ points (f (R ω)) ⊆ O
    rw [hw]

end IGBlueprint.Lib.N30_2ContainmentEvent
