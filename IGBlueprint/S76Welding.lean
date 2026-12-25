import IGBlueprint.S76WeldingData
import MoTWeld.Nodes76
import Mathlib.MeasureTheory.Constructions.BorelSpace.ContinuousMap
import Mathlib.Probability.Distributions.Poisson.Basic

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint
attribute [-instance] IGBlueprint.Lib.N78_Mhg.instMeasurableSpaceEdg in
theorem n76_3 (γ W : ℝ) (hγ : γ ∈ Ioo 0 2) (hW : W ∈ Ioo 0 (γ^2/2))
    (P : Measure (C(ℝ, ℝ) × PlaneField)) (hP : thinCone γ W P) :
    DiskReadings γ W ∧
    (∀ M : Measure BeadSequence, quantumWedge γ W M →
      wedgeReadings γ M ∧ ∃ q, hasBeadDensities γ M q) ∧
    let R := (zipperOrientedLaw γ W).prod P
    ∃ D : (Curve × C(ℝ, ℝ) × PlaneField) → BeadSequence,
      AEMeasurable D R ∧ quantumWedge γ W (R.map D) ∧
      ∀ᵐ x ∂ R, weldedSeam γ (D x) x.1 ∧
        (∀ n, ((D x n).2).resolve γ x.1 x.2.2) ∧
        (∀ n k, (D x n).1 < (D x k).1 →
          ∀ s y z, y ∈ (D x n).2.interval s → z ∈ (D x k).2.interval s →
            (D x n).2.bank s y < (D x k).2.bank s z) := by
  exact MoT.Weld.n76_3 γ W hγ hW P hP

end IGBlueprint
