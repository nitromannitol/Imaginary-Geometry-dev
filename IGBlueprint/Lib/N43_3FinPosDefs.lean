import IGBlueprint.Lib.N43_3FinDefs

/-!
# Node 43.3, the second stage: the points which the chord avoids

`JoinStep` of `N43_3FinDefs` only says that some finite set `S` works. For the assembly of `PositiveStep` the set must depend
on the slit chart, the word and `extra` only. `joinSet` is this set: the switches of the slit, and the points of the two outer
intervals which land at a break or at a point of `extra`. `JoinAt` is `JoinStep` with this set.
-/

set_option autoImplicit false
noncomputable section

open Set
open scoped NNReal

namespace IGBlueprint.Lib.N43_3Fin

open IGBlueprint IGBlueprint.Lib

/-- The points of the slit chart which the chord must avoid. -/
def joinSet (l : ArmSlit) (w : Word) (extra : Finset ℝ) : Finset ℝ :=
  let j := fun x : ℝ => Classical.epsilon fun r : ℝ => (r < 0 ∨ l.other < r) ∧ l.f (realPt r) = realPt x
  {0, l.M l.seed, l.M l.other, l.q} ∪ (w.breaks ∪ extra).image fun x => l.M (j x)

/-- **The two arcs together** (deterministic), with the explicit set of avoided points. -/
def JoinAt : Prop :=
  ∀ (a : ArmInput) (extra : Finset ℝ), 8 ≤ a.K → Arc a → a.x ∉ extra → a.slit.valid a →
    (a.slit.steps a).valid → (a.slit.word a).ready → ∀ t,
      Reaches (a.slit.stage a) (a.slit.M a.slit.other) a.slit.q (joinSet a.slit a.w extra) t → Second a extra

theorem joinStep_of (h : JoinAt) : JoinStep := fun a extra h1 h2 h3 h4 h5 h6 => ⟨_, h a extra h1 h2 h3 h4 h5 h6⟩

end IGBlueprint.Lib.N43_3Fin
