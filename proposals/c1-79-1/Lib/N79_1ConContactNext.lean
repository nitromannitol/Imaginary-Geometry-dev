import IGBlueprint.S79GaussianData

/-! # Node 79.1: a new contact of line 1 with the old edge is followed at once by further ones

One self-contained statement over the frozen data, what is left of `ArcTouch`. Almost surely: if line 1 is on the old edge at
`i y` at the time `s` and has no contact with that edge in some interval `(s-d, s)`, then it has contacts further from the
force mark than `i y` at times in `(s, s+e)`, for every `e > 0`. Further means higher above the force mark and lower below it.

Proposed route (igx-s2, not checked in Lean): the clause "follows" gives an edge line with a legal word; restart at the first
contact after a rational time and use `N78_MbgSoo.ae_soon` and `N78_MbgAcc.first_accum`. -/

set_option autoImplicit false
noncomputable section

namespace IGBlueprint.ArcNext

open IGBlueprint AnnularCut MeasureTheory Set

/-- **The statement.** -/
def ContactNext (p : PairParameters) : Prop :=
  ∀ I : AnnularCut, I.marked → I.separated → I.outer.matched p → ∀ᵐ h ∂I.gaussian p, ∀ A : Curve,
    I.lineBefore p h false A → ∀ s ∈ Ioo (0:ℝ) 1, ∀ y : ℝ, A.run s = pt ((y:ℂ)*Complex.I) →
      (∃ d > (0:ℝ), ∀ t ∈ Ioo (s-d) s, A.run t ∉ I.base) →
      ∀ e > (0:ℝ), ∃ t ∈ Ioo s (s+e), ∃ y' : ℝ, A.run t = pt ((y':ℂ)*Complex.I) ∧
        (I.force < y → y < y') ∧ (y < I.force → y' < y)

end IGBlueprint.ArcNext
