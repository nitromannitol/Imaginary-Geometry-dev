import IGBlueprint.S09TiltData
import IGBlueprint.Profiles
import IGBlueprint.Couplings
import IGBlueprint.Lib.N9_5Fin
import IGBlueprint.Lib.N9_8Fin

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint

/-- 9.5. Exact density, without a free multiplicative constant. -/
theorem n9_5 (k a b : ℝ) (hk : flowing k) (ha : lp k ≤ a) (hb : lp k ≤ b)
    (f : Test Vstrip) :
    IsProbabilityMeasure (shiftedUp k a b f) ∧ IsProbabilityMeasure (shiftedDown k a b f) ∧
    shiftedUp k a b f = weight (shiftedDown k a b f) (response k a b f) := by
  exact Lib.N9_5Fin.n9_5 k a b hk ha hb f

/-- 9.8. An uncentered exponential fails. Conditioning on the support
assignment cancels the constant on each assignment event. -/
theorem n9_8 (k : ℝ) (hk : flowing k) :
    let a := lp k
    (∃ f : Test Vstrip, f ≠ 0 ∧ (∀ z, 0 ≤ f z) ∧
      tsupport f ⊆ {z | 0 < z.re ∧ z.re < 1/2} ∧
      shiftedUp k a a f ≠ weight (shiftedDown k a a f)
        (fun c => Real.exp (against (fieldDifference k a a c) f))) ∧
    ∀ (n : ℕ) (f : Fin n → Test Vstrip) (s : Fin n → Side),
      sameConditional (shiftedUp k a a (∑ i, f i)) (shiftedDown k a a (∑ i, f i)) (assigned f s) := by
  exact Lib.N9_8Fin.n9_8 k hk

end IGBlueprint
