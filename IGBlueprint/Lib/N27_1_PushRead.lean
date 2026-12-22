import IGBlueprint.Lib.N27_1RefScale
import IGBlueprint.Lib.N27_1RefNear
import IGBlueprint.Lib.N4_6TestCode
import IGBlueprint.Lib.N25_2FieldMeas
import InteractingSLE.GFF.PushforwardMeas

/-! 27.1: the push of a fixed test by an affine chart is measurable in the chart. -/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N27_1
open IGBlueprint IGBlueprint.Lib LQGMetric
open RefLaw RefScale RefNear
open InteractingSLE.Chart (pullField pushTest)

theorem PushRead {Rc : Type} [mR : MeasurableSpace Rc] {x y : Rc → ℝ}
    (hx : Measurable x) (hy : Measurable y) (hp : ∀ r, 0 < y r) (ψ : Test hWin) (z : ℂ) :
    Measurable fun r => pushTest (isConformal_affChart (x r) (hp r)) ψ z := by
  have hdomeq : ∀ r, ((affChart (x r) (y r)).dom : Set ℂ) = QuantumZipper.H := fun r =>
    dom_eq (isConformal_affChart (x r) (hp r)) (image_affChart (hp r))
  have hmem : ∀ w, MeasurableSet {r | w ∈ (affChart (x r) (y r)).dom} := by
    intro w
    by_cases h : w ∈ QuantumZipper.H
    · have e : {r | w ∈ (affChart (x r) (y r)).dom} = univ := eq_univ_of_forall fun r => by
        show w ∈ ((affChart (x r) (y r)).dom : Set ℂ)
        rw [hdomeq]
        exact h
      rw [e]
      exact MeasurableSet.univ
    · have e : {r | w ∈ (affChart (x r) (y r)).dom} = ∅ := eq_empty_of_forall_notMem fun r hr => by
        have h' : w ∈ ((affChart (x r) (y r)).dom : Set ℂ) := hr
        rw [hdomeq] at h'
        exact h h'
      rw [e]
      exact MeasurableSet.empty
  refine InteractingSLE.Chart.measurable_pushTest_apply (c := fun r => affChart (x r) (y r))
    (hc := fun r => isConformal_affChart (x r) (hp r)) hmem (fun w => ?_) ψ z
  refine Measurable.indicator ?_ (hmem w)
  show Measurable fun r => (w - (x r : ℂ)) / (y r : ℂ)
  exact (measurable_const.sub (Complex.measurable_ofReal.comp hx)).div
    (Complex.measurable_ofReal.comp hy)

end IGBlueprint.Lib.N27_1
