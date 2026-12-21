import IGBlueprint.Lib.N22_1AbsoluteExitLaw
import IGBlueprint.Lib.N24_3StrictExitPull

set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal
namespace IGBlueprint.Lib.N24_3
open IGBlueprint IGBlueprint.Lib N22_1

/-- The absolute whole-plane compact-exit law used for both directions
of the change of field measure. The marked conditional field law is
specified on all ambient tests, including the trace. -/
def StrictAbsoluteExitLaw (p : Seed) (V : Window) (J : Measure (PlaneRay×PlaneField)) : Prop :=
  SigmaFinite J ∧
  (∀ᵐ x∂J,x.1.stoppedAt V ∧ x.1.admissibleTo (x.1.exitTime V) ∧
    (p.ρ=0→x.1.passiveTo (x.1.exitTime V))) ∧
  ∀ τ : PlaneRay→ℝ,StrictPlaneRecordStop (J.map Prod.fst) PlaneRay.absolute τ →
    (∀ᵐ x∂J,τ x.1≤x.1.exitTime V) →
    let R := markedObservation τ
    SigmaFinite (J.map R) ∧
    ∃ K : Kernel MarkedHistory PlaneField,∃ _ : IsMarkovKernel K,
    ∃ M : MarkedHistory→PlaneField,Measurable M ∧ Given J R Prod.snd K ∧
      (∀ φ : PlaneTest,∀ᵐ x∂J,(K (R x)).map (fun g=>g φ)=gaussianReal (M (R x) φ)
        (greenCov (x.1.outside (τ x.1)) φ φ).toNNReal) ∧
      ∀ᵐ x∂J,x.1.hasBanks p (τ x.1) ∧ Represents (M (R x)) (x.1.outside (τ x.1)) (x.1.mean p (τ x.1))

end IGBlueprint.Lib.N24_3
