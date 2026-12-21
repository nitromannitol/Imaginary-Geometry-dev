import IGBlueprint.Lib.N28_2WindowSheets

set_option autoImplicit false
noncomputable section

open Set Filter Topology
open scoped Real

namespace IGBlueprint.Lib.N28_2
open IGBlueprint

/-- The same countable argument-window family can be centered at
any of the fixed auxiliary seeds. -/
def translatedBufferedSheet (V : Window) (z w : ℂ) (j : ℤ) : Sheet :=
  ⟨z,logAt (points V) (fun x => x-z) w (deck j (Complex.log (w-z)))⟩

/-- On a connected buffered window the translated analytic sheet
is uniquely specified by its actual value at one fixed observation
point, which differs from the principal logarithm by an integer. -/
theorem translatedBufferedSheet_represents {V : Window} {l : Sheet} {w : ℂ}
    (hV : IsConnected (points V)) (hw : w ∈ points V) (hl : l.«over» V) :
    ∃ j : ℤ, (translatedBufferedSheet V l.z w j).«over» V ∧
      EqOn (translatedBufferedSheet V l.z w j).log l.log (points V) := by
  have hexp := hl.2 w hw
  have hn : w-l.z≠0 := fun h => Complex.exp_ne_zero (l.log w) (hexp.trans h)
  obtain ⟨j,hj⟩ := Complex.exp_eq_exp_iff_exists_int.1 (hexp.trans (Complex.exp_log hn).symm)
  have hdeck : l.log w = deck j (Complex.log (w-l.z)) := by
    rw [hj]
    unfold deck fullTurn
    push_cast
    ring
  have hspec : DifferentiableOn ℂ l.log (points V) ∧
      l.log w=deck j (Complex.log (w-l.z)) ∧ ∀ q∈points V,Complex.exp (l.log q)=q-l.z :=
    ⟨hl.1,hdeck,hl.2⟩
  have hEq := PlaneTurn.logAt_unique hV.isPreconnected hw hspec
  have hLog := Classical.epsilon_spec (p:=fun g : ℂ→ℂ => DifferentiableOn ℂ g (points V) ∧
    g w=deck j (Complex.log (w-l.z)) ∧ ∀ q∈points V,Complex.exp (g q)=q-l.z) ⟨l.log,hspec⟩
  exact ⟨j,⟨hLog.1,hLog.2.2⟩,hEq⟩

end IGBlueprint.Lib.N28_2
