import MoT.Anc11Def

/-!
# Tests of the numbered statements of Sections 11 and 13: they fit together

The first theorem uses the statement of 13.1 as a hypothesis, to compare statements.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped NNReal ENNReal Real Classical

namespace MoT.Anc

/-- The gauge "length" read from the whole field is the bank length of `SrfMeas`. -/
theorem size_len_univ (γ : ℝ) (s : Side) (h : HField) (a : ℝ) :
    (Gauge.len s).size γ univ h a = bankLen γ h s (Ioc 0 a) := by
  have hm : Measurable fun x : ℝ => s.sign * x := measurable_const_mul _
  have h1 : {x : ℝ | x ≠ 0 ∧ (x : ℂ) ∈ (univ : Set ℂ)} = {0}ᶜ := by ext x; simp
  show qLenOn γ {x : ℝ | x ≠ 0 ∧ (x : ℂ) ∈ (univ : Set ℂ)} h _ = _
  rw [h1]
  unfold bankLen qLen
  rw [Measure.restrict_apply measurableSet_Ioc, inter_eq_left.2 fun x hx => hx.1,
    Measure.map_apply hm measurableSet_Ioc]
  rfl

end MoT.Anc
