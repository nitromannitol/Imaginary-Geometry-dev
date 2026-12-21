import IGBlueprint.Lib.N28_2PolygonalWindows
import IGBlueprint.Lib.PlaneAlignment

set_option autoImplicit false
noncomputable section

open Set
open scoped Real

namespace IGBlueprint.Lib.N28_2
open IGBlueprint

/-- A fixed window, a fixed point of the dense list and an integer
specify the single-valued argument branch even on windows that wind
beyond the two principal branch cuts. -/
def bufferedSheet (V : Window) (z : ℂ) (j : ℤ) : Sheet :=
  ⟨0,logAt (points V) id z (deck j (Complex.log z))⟩

/-- Any actual analytic sheet on a connected buffered window has a
representative among these countably indexed choices. Its values agree
throughout the window, hence at every marked visit in it. -/
theorem bufferedSheet_represents {V : Window} {l : Sheet} {z : ℂ}
    (hV : IsConnected (points V)) (hz : z ∈ points V)
    (hl : l.«over» V) (hlz : l.z = 0) :
    ∃ j : ℤ, (bufferedSheet V z j).«over» V ∧
      EqOn (bufferedSheet V z j).log l.log (points V) := by
  have hexp (w : ℂ) (hw : w ∈ points V) : Complex.exp (l.log w) = w := by
    simpa [hlz] using hl.2 w hw
  have hzn : z ≠ 0 := fun h => Complex.exp_ne_zero (l.log z) ((hexp z hz).trans h)
  obtain ⟨j,hj⟩ := Complex.exp_eq_exp_iff_exists_int.1
    ((hexp z hz).trans (Complex.exp_log hzn).symm)
  have hdeck : l.log z = deck j (Complex.log z) := by
    rw [hj]
    unfold deck fullTurn
    push_cast
    ring
  have hs : DifferentiableOn ℂ l.log (points V) ∧
      l.log z = deck j (Complex.log z) ∧ ∀ w ∈ points V, Complex.exp (l.log w) = id w :=
    ⟨hl.1,hdeck,hexp⟩
  have hEq := PlaneTurn.logAt_unique hV.isPreconnected hz hs
  have hSpec := Classical.epsilon_spec (p := fun g : ℂ → ℂ => DifferentiableOn ℂ g (points V) ∧
      g z = deck j (Complex.log z) ∧ ∀ w ∈ points V, Complex.exp (g w) = id w) ⟨l.log,hs⟩
  exact ⟨j,⟨hSpec.1,fun w hw => by simpa [bufferedSheet,logAt] using hSpec.2.2 w hw⟩,hEq⟩

end IGBlueprint.Lib.N28_2
