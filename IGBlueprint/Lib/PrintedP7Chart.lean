import IGBlueprint.S30Observation

/-!
# P7: a chart at a bank of a complete run

Statement only; nothing here is proved. It stands beside the nodes and changes none of them.

The bank clause of `SurveyRun.prescriptions` speaks of every chart from the complement of what
has been seen whose real edge lies on the trace of one stopped ray. `ChartAt` is the list of
premises of that clause, and `exists_chart` says that in the plane a positive run has such a
chart, so that there the clause is not empty.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology

namespace IGBlueprint.PrintedIV
open IGBlueprint

variable {n m : ℕ} {Ω : Type} [MeasurableSpace Ω] {d : Survey n}

/-- The premises of the bank clause of `SurveyRun.prescriptions` for request `j`, rational
time `t` and chart `f` on the half disk of radius `R`, at the sample `x`. -/
def ChartAt (r : SurveyRun d m Ω) (x : Ω) (j : Fin m) (t : ℚ) (f : ℂ → ℂ) (R : ℝ) : Prop :=
  (r.s x j).atCut.containsTime t ∧
  let i := (r.s x j).label
  let z := d.z i
  let U := around d.b.U z
  let e := (Ray.atClock U (r.γ x i) t).addIndex (-r.origin x)
  Ray.live U (r.γ x i) t ∧ e.freshTip t ∧ 0 < R ∧
    ContinuousOn f (closure (halfDisk R)) ∧ InjOn f (closure (halfDisk R)) ∧
    DifferentiableOn ℂ f (halfDisk R) ∧ MapsTo f (halfDisk R) (points (r.complement x)) ∧
    ∀ y ∈ Ioo (-R) R, f y - z ∈ e.trace t

/-- **The chart lemma.** In the plane, almost surely a positive run has a chart into the
complement of everything it has seen whose real edge lies on the trace of one stopped ray at a
rational time with a fresh tip. -/
theorem exists_chart (P : Measure Ω) (r : SurveyRun d m Ω) (hr : r.legal P) (hU : d.b.U = ⊤) :
    ∀ᵐ x ∂P.restrict r.positive, ∃ (j : Fin m) (t : ℚ) (f : ℂ → ℂ) (R : ℝ),
      ChartAt r x j t f R := by
  sorry

end IGBlueprint.PrintedIV
