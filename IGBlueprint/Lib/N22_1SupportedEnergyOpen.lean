import IGBlueprint.Lib.N22_1PlaneAmbientTransportGeneral
import IGBlueprint.Lib.N22_1PlaneAmbientIso
import IGBlueprint.Lib.N22_1CollarApprox
import IGBlueprint.Lib.N22_1AmbientPredictor

set_option autoImplicit false
set_option maxHeartbeats 400000
noncomputable section
open Set Filter Topology MeasureTheory TopologicalSpace
open scoped RealInnerProductSpace
open QuantumZipper QuantumZipper.K3 LQGMetric LQGMetric.MarkovZB InteractingSLE.GFF
namespace IGBlueprint.Lib.N22_1
open IGBlueprint N30_2EnergyDistribution N30_2CompletedMultiplier

/-- Supported energy on any open side is the image of the energy of
its intersection with the surviving domain. -/
theorem supportedEnergy_inter_range {A B : Window} :
    supportedEnergy A (points B) =
      LinearMap.range (inclEnergy (show A ⊓ B ≤ A from inf_le_left)).toLinearMap := by
  have he : (A : Set ℂ) ∩ (points B) = (A:Set ℂ) ∩ ((A ⊓ B : Window):Set ℂ) := by
    ext x
    change (x∈(A:Set ℂ) ∧ x∈(B:Set ℂ)) ↔
      (x∈(A:Set ℂ) ∧ x∈(A:Set ℂ) ∧ x∈(B:Set ℂ))
    tauto
  have h : supportedEnergy A (points B) = supportedEnergy A ((A ⊓ B : Window):Set ℂ) := by
    unfold supportedEnergy
    rw [he]
  rw [h,supportedEnergy_eq_range inf_le_left]

theorem inclEnergy_supported_open {A D B : Window} (hAD : A≤D)
    {u : gradClosure A (zeroSpace A)} (hu : u∈supportedEnergy A (points B)) :
    inclEnergy hAD u∈supportedEnergy D (points B) := by
  rw [supportedEnergy_inter_range] at hu ⊢
  obtain ⟨w,hw⟩ := hu
  change inclEnergy (show A ⊓ B ≤ A from inf_le_left) w=u at hw
  have hABDB : A ⊓ B ≤ D ⊓ B := inf_le_inf hAD le_rfl
  refine ⟨inclEnergy hABDB w,?_⟩
  rw [←hw]
  change inclEnergy (show D ⊓ B ≤ D from inf_le_left) (inclEnergy hABDB w)=
    inclEnergy hAD (inclEnergy (show A ⊓ B ≤ A from inf_le_left) w)
  refine (denseRange_gradLin (A ⊓ B)).induction_on w
    (isClosed_eq ((inclEnergy (show D ⊓ B ≤ D from inf_le_left)).continuous.comp (inclEnergy hABDB).continuous)
      ((inclEnergy hAD).continuous.comp (inclEnergy (show A ⊓ B ≤ A from inf_le_left)).continuous)) ?_
  intro f
  rw [inclEnergy_gradLin,inclEnergy_gradLin,inclEnergy_gradLin,inclEnergy_gradLin]
  rfl

end IGBlueprint.Lib.N22_1
