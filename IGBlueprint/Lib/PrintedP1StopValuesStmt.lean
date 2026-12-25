import IGBlueprint.Lib.PrintedP1WholeClosure

/-!
# The values at a stopping time which may or may not reach the end

The statement of the values of the mean for an arbitrary stopping time of the path, on the event that
the stopping time is not before the exit of any window of the exhaustion. This event contains the
event that the stopping time is the end time. It is typed here and not proved.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Topology
open scoped ENNReal Real Classical

namespace IGBlueprint.PrintedIV

variable {U : Window}

/-- For every stopping time `σ` there are lifts, grounded means and a limit with the law of the field
given the path up to `σ`, off the closure of that path, such that on the event that `σ` is not before
the exit of any `W i` the mean is harmonic off the closure of the path and has, away from the part of
the path after the exit of `W i` and from the limit points of that part, the values of the grounded
mean `Mi i`. The functions `χ` have compact support: nothing is said at infinity, and nothing at the
limit points of the later part of the path. Before the end the values are those of the grounded means
in the law. -/
def PrintedStopValuesStmt : Prop :=
  ∀ (p : Seed), p.good → flowing p.q → ∀ (U : Window) (m : ℂ → ℝ), properData U m →
    ∀ W : ℕ → Window, Exhausts U W →
    ∀ J : Measure (MaxPair U), PrintedMaximal p m W J →
    ∀ σ : Ray → WithTop ℝ, UpToBoundary W J σ →
    ∃ (F : MaxPair U → ℕ → ℝ × PlaneRay) (Mi : ℕ → MaxPair U → Fld U) (M : MaxPair U → Fld U),
      LawUpToClosure p m W J σ F Mi M ∧
      ∀ᵐ x ∂J, (∀ i, ((x.1 i).exitTime (W i) : WithTop ℝ) ≤ σ x.1) →
        let A := points U \ closure (⋃ i, (F x i).2.trace (F x i).1)
        HarmonicDist (M x) A ∧
        ∀ i, ∀ χ : ℂ → ℝ, smooth χ → HasCompactSupport χ →
          Disjoint (tsupport χ)
            (closure (⋃ j, (x.1 j).η '' Icc ((x.1 i).exitTime (W i)) ((x.1 j).exitTime (W j)))) →
          dirichletMember (win A) (fun z => χ z * (hvalue (M x) z - hvalue (Mi i x) z))

end IGBlueprint.PrintedIV
