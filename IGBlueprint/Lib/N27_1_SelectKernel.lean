import IGBlueprint.Lib.N27_1Record
import IGBlueprint.Lib.N27_1History
import IGBlueprint.Lib.N27_1Bridge
import IGBlueprint.Lib.N27_1CollarRef

/-! 27.1: the rays have a Markov kernel given the field with independent coordinates. -/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N27_1
open IGBlueprint IGBlueprint.Lib LQGMetric

theorem SelectKernel {Ω : Type} [mΩ : MeasurableSpace Ω] {P : Measure Ω} {b : Background} {k θ : ℝ}
    {z : ℕ → ℂ} {h : Ω → Fld b.U} {γ : Ω → ℕ → Ray}
    (hf : OrdinaryFamily b k P z (fun _ => θ) h γ) :
    ∃ K : Kernel (Fld b.U) (ℕ → Ray), IsMarkovKernel K ∧ Given P h γ K ∧
      ∀ᵐ g ∂P.map h, iIndepFun (fun i (w : ℕ → Ray) => w i) (K g) := by

  have hr := hf.2
  have : IsProbabilityMeasure P := hr.2.1
  have : Nonempty Ω := nonempty_of_isProbabilityMeasure P
  obtain ⟨x⟩ := this
  have : Nonempty Ray := ⟨γ x 0⟩
  exact exists_markov_of_independentOver hr.2.2.2.2

end IGBlueprint.Lib.N27_1
