import IGBlueprint.S62Terminal
import IGBlueprint.Lib.N1_1Cond

/-! Every measurable full-law test of a held stage transfers through its
own conditional distribution. The two held stages need no joint law. -/

set_option autoImplicit false
noncomputable section
open Set MeasureTheory Filter
open scoped ENNReal

namespace IGBlueprint.Lib.N62_4

abbrev Initial := Word × (ℕ → ℝ)
abbrev Output := Stage × HField

theorem ae_held_test {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {k : ℝ} {D : Ω → HeldStage} (hD : heldLaw k P D) {E : Set (Initial × Output)}
    (hE : MeasurableSet E)
    (h : ∀ b : Initial, b.1.ready → ∀ᵐ z ∂coupled k b.1, (b,z)∈E) :
    ∀ᵐ x ∂P, (((D x).w,(D x).probes),((D x).X,(D x).h))∈E := by
  apply N1_1.ae_of_conditional hD hE
  intro b J hJ
  exact hJ.2.ae_le (h b hJ.1)

end IGBlueprint.Lib.N62_4

#print axioms IGBlueprint.Lib.N62_4.ae_held_test
