import IGBlueprint.Lib.N1_3M3

/-!
# Node 1.3, M2: the chart-free parts

For the bare chordal law:
* `inChart_dil_bare`: it is invariant under every positive dilation (Lib/N61_1U `chordal_wdil`
  with the bare word, which has no marks to move);
* `inChart_toRight_bare`: it is read the same from either side (`inChart_left_bare` of M3 and
  `inChart_id`).

So `MarkedFamily s (fun _ => chordal q .bare)` is `RightFamily (fun _ => chordal q .bare)`, and
the scaling clause of `RightFamily` holds.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal

namespace IGBlueprint.Lib.N1_3

open IGBlueprint

theorem wdil_bare (k : ℝ) : N61_1.wdil k Word.bare = Word.bare := rfl

/-- **The bare chordal law is scale invariant.** -/
theorem inChart_dil_bare {q : ℝ} (hq : 0 < q) {a : ℝ} (ha : 0 < a) :
    inChart (dilation a) (chordal q .bare) = chordal q .bare := by
  set c : ℝ≥0 := ⟨a⁻¹ ^ 2, by positivity⟩ with hcdef
  have hc : c ≠ 0 := by
    intro h
    have : (a⁻¹ ^ 2 : ℝ) = 0 := congrArg NNReal.toReal h
    exact (pow_ne_zero 2 (inv_ne_zero ha.ne')) this
  have hs : (√(c : ℝ))⁻¹ = a := by
    show (√(a⁻¹ ^ 2))⁻¹ = a
    rw [Real.sqrt_sq (inv_nonneg.2 ha.le), inv_inv]
  have h := N61_1.chordal_wdil hq ordered_bare hc
  rw [hs, wdil_bare] at h
  exact h.symm

/-- **The bare chordal law is read the same from either side.** -/
theorem inChart_toRight_bare {q : ℝ} (hq : 0 < q) (s : Side) :
    inChart s.toRight (chordal q .bare) = chordal q .bare := by
  cases s
  · exact inChart_left_bare hq
  · exact N1_1.inChart_id _

end IGBlueprint.Lib.N1_3
