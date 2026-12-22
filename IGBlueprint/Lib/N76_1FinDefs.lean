import IGBlueprint.S76QuantumData

/-!
# Node 76.1: the statement
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N76_1Fin

export IGBlueprint (quantumQ radialMollifier circleTest fieldCircle scalarLimit circleTerm quantumCircle CirclePatch vagueLocal diffuseSupport localArea localLength AreaLimit LengthLimit dyadicVague dyadicMeasure areaLimit lengthLimit reflectedDisk stripArea quantumStrip stripShore inwardTerm inwardInner inwardAverage InwardConverges InwardPatch stripLengthApprox StripLengthLimit stripLengthLimit QuantumReadingsMeasurable)

/-- **Node 76.1.** -/
def Statement : Prop := ∀ (γ : ℝ) (hγ : γ ∈ Ioo 0 2),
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
          ν'.map f = ν.restrict (f '' J))

end IGBlueprint.Lib.N76_1Fin
