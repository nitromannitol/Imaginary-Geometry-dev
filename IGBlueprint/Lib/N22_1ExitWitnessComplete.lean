import IGBlueprint.Lib.N22_1ProperExitWitness
import IGBlueprint.Lib.N22_1FullLocalUnique

set_option autoImplicit false
noncomputable section
open MeasureTheory
namespace IGBlueprint.Lib.N22_1
open IGBlueprint IGBlueprint.Lib N20_0

theorem exitWitness (p : Seed) (hp : p.good) :
    ∀ U V m, properData U m → exitWindow V U →
      ∃ (Ω : Type) (_ : MeasurableSpace Ω) (_ : StandardBorelSpace Ω) (_ : Nonempty Ω)
        (ν : Measure Ω) (_ : SFinite ν) (_ : NeZero ν) (Φ : Ω → ExitPair U) (g : Ω → PlaneRay),
        Measurable Φ ∧ Measurable g ∧ exitJoint p m V U ≪ ν.map Φ ∧ ν.map g ≪ p.rayLaw ∧
        ∀ᵐ ω ∂ν,(Φ ω).1∈planeCont ∧ (Φ ω).1.η=((g ω).exitRay V).η :=
  exitWitness_of_unique p hp (fun U V m hU hV=>local_exit_unique p hp hU hV)

theorem exitFullWitness (p : Seed) (hp : p.good) :
    ∀ U V m, properData U m → exitWindow V U →
      ∃ (Ω : Type) (_ : MeasurableSpace Ω) (_ : StandardBorelSpace Ω) (_ : Nonempty Ω)
        (ν : Measure Ω) (_ : SFinite ν) (_ : NeZero ν) (Φ : Ω → ExitPair U) (g : Ω → PlaneRay),
        Measurable Φ ∧ Measurable g ∧ IsProbabilityMeasure ν ∧ ν.map Φ=exitJoint p m V U ∧ ν.map g ≪ p.rayLaw ∧
        ∀ᵐ ω ∂ν,(Φ ω).1∈planeCont ∧ ∃ i : ℤ,(Φ ω).1=(liftRay (g ω) i).exitRay V :=
  exitFullWitness_of_unique p hp (fun U V m hU hV=>local_exit_unique p hp hU hV)

end IGBlueprint.Lib.N22_1
