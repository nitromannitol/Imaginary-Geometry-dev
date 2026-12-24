import IGBlueprint.Lib.N77_1FinMix

/-!
# The held lifts of an ordered pair are ordered, almost surely under the joint law

`lifts_ordered`: `pairComponents'` gives the order of the lifts for almost every second path under the conditional law. The event
"some lifts are ordered" is a projection of a Borel set (`ana_ordered`), so it is measurable up to null sets and passes to the joint
law (`ordered_ae`); on this event the held lift and the relative lift are ordered (`held_core`).
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory

namespace IGBlueprint.Lib.N77_1Fin
open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N77_2Fin

/-- The held lift and the relative lift are ordered, almost surely under the joint law. -/
theorem lifts_ordered (p : PairParameters) (P : Measure DirectedPair) (hP : OrderedResampling' p P) :
    ∀ᵐ x ∂P, orderedLifts (heldLift' x.1) (relativeLift (heldLift' x.1) x.2) x := by
  have := hP.1
  exact (ordered_ae hP.2.2.1).mono fun x hx => held_core hx

end IGBlueprint.Lib.N77_1Fin
