import IGBlueprint.Lib.N25_3Union
import IGBlueprint.Lib.N25_2Plane
import IGBlueprint.Lib.N25_2Pin

/-! 25.3: reading the constants gauge through the unit-turn gauge. -/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical
namespace IGBlueprint.Lib.N25_3

theorem PinRead (O : Window) (f : Fld ⊤) (t : ℝ) :
    Gauge.constants.pin ((Gauge.turns 1).pin f) = Gauge.constants.pin f ∧
      Gauge.constants.pin ((Gauge.turns 1).localize O ((Gauge.turns 1).pin (shift f t))) =
        Gauge.constants.localize O f := by
  have key : ∀ (V : Window), (points V).Nonempty → ∀ g : Fld V,
      Gauge.constants.pin ((Gauge.turns 1).pin g) = Gauge.constants.pin g := by
    intro V hV g
    rw [N25_2Pin.pin_turns hV one_pos]
    unfold N25_2Pin.canon
    exact N25_2Pin.pin_constants_shift hV _ _
  have htop : (points (⊤ : Window)).Nonempty := ⟨0, trivial⟩
  refine ⟨key ⊤ htop f, ?_⟩
  by_cases hO : (points O).Nonempty
  · unfold Gauge.localize
    rw [key O hO, N25_2Pin.pin_turns htop one_pos]
    unfold N25_2Pin.canon
    simp only [N25_2.restrictField_shift, N25_2Pin.pin_constants_shift hO]
  · haveI := subsingleton_fld_of_empty hO
    exact Subsingleton.elim _ _

end IGBlueprint.Lib.N25_3
