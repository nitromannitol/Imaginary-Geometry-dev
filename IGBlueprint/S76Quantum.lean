import IGBlueprint.S76QuantumData
import IGBlueprint.S29LiftsData
import IGBlueprint.Lib.N76_1Fin

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint
/-- The area statement uses a Dirichlet patch. The boundary
statement uses the reflected Neumann patch, realized as the
symmetrized Dirichlet field with doubled covariance. -/
theorem n76_1 (γ : ℝ) (hγ : γ ∈ Ioo 0 2) :
    QuantumReadingsMeasurable γ ∧
    (∀ U : Window, IsOpen (points U) → Bornology.IsBounded (points U) →
      ∀ᵐ h ∂gffLaw U 0,
        let μ := areaLimit γ h
        CirclePatch h (points U) ∧ AreaLimit γ h μ ∧ diffuseSupport (points U) μ ∧
        ∀ (V : Window) (F : ℂ → ℂ) (v : ℂ → ℝ),
          DifferentiableOn ℂ F (points V) → InjOn F (points V) →
          F '' points V ⊆ points U → ContinuousOn v (points U) →
          let g := pullAdd V F
            (fun z => v (F z)+quantumQ γ*Real.log ‖deriv F z‖) h
          let ν := areaLimit γ g
          CirclePatch g (points V) ∧ AreaLimit γ g ν ∧ diffuseSupport (points V) ν ∧
          ν.map F = (weight μ (fun z => Real.exp (γ*v z))).restrict
            (F '' points V)) ∧
    (∀ᵐ h ∂gffLaw dWin 0,
      let G := reflectedDisk h
      let I := Ioo (-1 : ℝ) 1
      let ν := lengthLimit γ I G
      CirclePatch G (Complex.ofReal '' I) ∧ LengthLimit γ I G ν ∧ diffuseSupport I ν ∧
        ∀ (J : Set ℝ) (f : ℝ → ℝ) (F : ℂ → ℂ) (W : Window),
          IsOpen J → (∀ t ∈ J, (t : ℂ) ∈ points W ∧ F (t : ℂ) = (f t : ℂ)) →
          DifferentiableOn ℂ F (points W) → InjOn F (points W) →
          f '' J ⊆ I →
          let V := win (points W ∩ F ⁻¹' points dWin)
          let h' := pullAdd V F (fun z => quantumQ γ*Real.log ‖deriv F z‖) G
          let ν' := lengthLimit γ J h'
          CirclePatch h' (Complex.ofReal '' J) ∧ LengthLimit γ J h' ν' ∧ diffuseSupport J ν' ∧
          ν'.map f = ν.restrict (f '' J)) := by
  exact Lib.N76_1Fin.n76_1 γ hγ

/-- The strip coordinates with the median translation exist; and whenever the boundary limits exist
in such coordinates, the two measures along the time line agree and do not charge multiple visits.
That the boundary limits exist is not claimed. -/
theorem n76_2 (γ W : ℝ) (hγ : γ ∈ Ioo 0 2) (hW : W ∈ Ioo 0 (γ^2/2))
    (P : Measure PlaneField) (hP : planeUnitPinned γ W P) :
    ∀ᵐ x ∂(thinInwardLaw γ W).prod P,
      (∃ D, resolvesBeads γ x.1 x.2 D) ∧
      ∀ D : ℕ → QuantumBead, resolvesBeads γ x.1 x.2 D → DiffuseLimits γ D →
        alongShore γ D .left = alongShore γ D .right ∧
          ∀ s, alongShore γ D s (repeatedTimes x.1) = 0 := by
  sorry

end IGBlueprint
