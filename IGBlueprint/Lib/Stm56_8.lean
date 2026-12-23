import IGBlueprint.S56ExamplesData
import IGBlueprint.S05

/-! The statement of node 56.8 as a proposition, for the files which the file of that node imports. -/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.Stm

/-- The statement of node 56.8. -/
abbrev n56_8 : Prop :=
  ∀ {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) (hP : IsProbabilityMeasure P)
    (x y θ φ : ℝ) (b : Steps) (hb : b.valid)
    (h : Ω → HField) (hh : InteractingSLE.IsGFFWithBoundaryData P h b.value b.changes)
    (A B : Ω → Curve) (hA : BoundaryLine 2 b x θ P h A) (hB : BoundaryLine 2 b y φ P h B),
    period 2 = 2*lam 2 ∧ twoDistance (θ-φ) ∈ Icc 0 (lam 2) ∧
    ∀ᵐ ω ∂P,
      let E := H ∩ (A ω).finiteTrace ∩ (B ω).finiteTrace
      (twoDistance (θ-φ) = lam 2 → E = ∅) ∧
      (E.Nonempty → dimH E = ENNReal.ofReal (twoAngle (θ-φ)))

end IGBlueprint.Lib.Stm
