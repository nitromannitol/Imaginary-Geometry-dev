import IGBlueprint.Lib.PrintedP16LimitHit
import IGBlueprint.Lib.PrintedP16LimitStepA
import IGBlueprint.Lib.PrintedP16LimitLift
import IGBlueprint.Lib.PrintedP16LimitGreen
import IGBlueprint.Lib.PrintedP16LimitChar

/-!
# Theorem 1.6 of arXiv 1302.4738 in a proper domain: the time at which the line hits the boundary

The counterflow line from `z` in a proper domain `U` is stored as the family of the paths stopped at
the exits from the windows `W j` of an exhaustion of `U`, as seen from `z`. The limit `j → ∞` is the
time at which the line first hits the boundary.

`counter_hit`: the lifts of the stopped paths can be chosen so that they continue one another, and
given all of them, that is given the whole line before the hit,

* the field is a free field with zero boundary values on `A`, the domain without the closure of the
  line, plus a mean `-N`;
* on `A` this mean is a harmonic function `g`;
* on a bounded component which the line has cut off before the hit, and which lies in the domain,
  `g` is the mean of the plane, whose values on the two sides of the line are in `SidesAt`.

What is not said: that the line has a limit at the hit; and the values which `g` has at the line and
at the boundary of the domain on the other components of `A`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.PrintedIV.Limit

/-- **The conditional law given the whole line before the hit**, for every choice of lifts which
continue one another. -/
theorem hit_time : HitTimeStmt :=
  hit_time_of_stepA greenLimit charLimit hit_time_stepA

/-- **The counterflow line at the first hit of the boundary**: such lifts exist, and given them the
field is a free field off the closure of the line plus a harmonic mean. -/
theorem counter_hit :
  ∀ κ α β : ℝ, 4 < κ → α < chi κ →
  ∀ (U : Window) (m : ℂ → ℝ) (z : ℂ), Greenian U → U ≠ ⊤ → IsConnected (points U) →
    Harmonic (points U) m → z ∈ points U →
  ∀ W : ℕ → Window, Exhausts (around U z) W →
  ∀ J : Measure (Ray × Fld U), PrintedCounter κ α β U m z W J →
  ∃ L : ℕ → Ray × Fld U → PlaneRay, Lifted κ α β U m z W J L ∧
    let s : ℕ → Ray × Fld U → ℝ := fun j x => (x.1 j).exitTime (W j)
    let A : Ray × Fld U → Set ℂ := fun x =>
      points (around U z) \ closure (⋃ j, (L j x).trace (s j x))
    ∃ N : Ray × Fld U → Fld (around U z),
      GreenGiven J (⨆ j, readSigma J (fun x => (s j x, L j x)))
        (fun x => moveField (around U z) z 0 x.2) (fun x => -N x) A ∧
      ∀ᵐ x ∂J, ∃ g : ℂ → ℝ, Harmonic (A x) g ∧ Represents (N x) (A x) g ∧
        ∀ (j : ℕ), ∀ w ∈ A x,
          Bornology.IsBounded (connectedComponentIn ((L j x).trace (s j x))ᶜ w) →
          connectedComponentIn ((L j x).trace (s j x))ᶜ w ⊆ points (around U z) →
          g w = (L j x).mean (Seed.counter κ α β) (s j x) w := by
  intro κ α β hκ ha U m z hG hU hc hm hz W hW J hJ
  obtain ⟨L, hL⟩ := counter_lift κ α β hκ ha U m z hG hU hc hm hz W hW J hJ
  exact ⟨L, hL, hit_time κ α β hκ ha U m z hG hU hc hm hz W hW J hJ L hL⟩

end IGBlueprint.PrintedIV.Limit
