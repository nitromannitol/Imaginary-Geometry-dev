import IGBlueprint.Lib.N20_2Land
import IGBlueprint.Lib.N2_4Land

set_option autoImplicit false
noncomputable section

open MeasureTheory Set
open scoped NNReal

namespace IGBlueprint.Lib.N20_2

open IGBlueprint

/-- Almost-sure exposure of each rational point beyond the mark gives the exact
one-mark landing input for the radial windows. -/
theorem rightLanding_of_rat_exposed {q ρ : ℝ} (hq : 0 < q) (hρ : ρ ≤ crit q)
    (hcore : ∀ x : ℝ, 0 < x → ∀ (e : Experiment) (X : e.space → Stage),
      Runs q (N2_4.w1 x ρ) e.law X → ∀ᵐ ω ∂e.law, ∀ t : ℝ≥0,
        (X ω).toDrive.contact .right 0 t →
          ∀ y : ℚ, x < (y : ℝ) → (X ω).toDrive.exposed (y : ℝ) t) :
    RightLanding q ρ := by
  intro x hx
  have hav : ρ < avoid q := hρ.trans_lt (N2_7.crit_lt_avoid q)
  filter_upwards [N2_4Swallow.conj2 q ρ x hq hx hav,
    N2_4Land.conj3_of_rat_exposed hq hx hρ (hcore x hx)] with a ⟨u, hu, _, him⟩ hre t ht
  have ht' : t = u := N2_4Swallow.contact_unique ht hu
  rw [N2_4Swallow.landing_eq ht] at hre
  exact Complex.ext (by simpa using hre) (by simpa [ht'] using him)

end IGBlueprint.Lib.N20_2
