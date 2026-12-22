import IGBlueprint.Laws
import Mathlib.MeasureTheory.Constructions.Polish.Basic
import Mathlib.MeasureTheory.Measure.Typeclasses.SFinite
import IGBlueprint.Lib.N27_1_BuildPrefixes
import IGBlueprint.Lib.N27_1_PrefixLimit

/-! 27.1: a measurable right inverse on the range, up to a null set. -/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N27_1
open IGBlueprint PiNat

theorem DecodePrefix {X : Type} [TopologicalSpace X] [MeasurableSpace X] [BorelSpace X] [PolishSpace X]
    {μ : Measure X} [IsFiniteMeasure μ] {f : (ℕ → ℕ) → X} (hf : Continuous f) :
    ∃ w : X → ℕ → ℕ, Measurable w ∧ ∀ᵐ x ∂μ, x ∈ range f → f (w x) = x := by

  obtain ⟨u, hu, hkeep, hae⟩ := BuildPrefixes (μ := μ) (f := f)
  let w : X → ℕ → ℕ := fun x i => u (i+1) x i
  have hstab : ∀ x i n, i+1 ≤ n → u n x i = w x i := by
    intro x i n hn
    induction n, hn using Nat.le_induction with
    | base => rfl
    | succ m hm ih => rw [hkeep m x i (by omega), ih]
  refine ⟨w, measurable_pi_iff.2 fun i => (measurable_pi_apply i).comp (hu (i+1)), ?_⟩
  filter_upwards [hae] with x hx hr
  refine PrefixLimit hf fun n => ?_
  have hc : cylinder (w x) n = cylinder (u n x) n :=
    mem_cylinder_iff_eq.1 fun i hi => (hstab x i n (by omega)).symm
  rw [hc]
  exact (hx hr n).2

end IGBlueprint.Lib.N27_1
