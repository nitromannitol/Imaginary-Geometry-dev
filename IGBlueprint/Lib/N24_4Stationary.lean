import IGBlueprint.Lib.N24_4Prescription
import IGBlueprint.Lib.N24_5H

/-! Stationarity uses the prescribed field characterization with
canonical marks, also for the zero-weight mark. -/
set_option autoImplicit false
noncomputable section
open MeasureTheory
namespace IGBlueprint.Lib.N24_4

theorem stationary_of_unique {p : Seed} (hp : p.good) {J : Measure (PlanePair p)}
    (hJ : IsEntrance p J)
    (hu : ∀ K, PlanePrescription p K → (∀ᵐ y ∂K, y.1.canonical) → K = J) (d : ℝ) :
    MeasurePreserving (rescale p d) J J :=
  ⟨rescale_measurable hp d,hu _ (prescription_view hp d hJ.2.1 hJ.2.2.1)
    (rescale_canonical hp d hJ.2.2.1)⟩

theorem stationary {p : Seed} (hp : p.good) (d : ℝ) :
    MeasurePreserving (rescale p d) (entrance p) (entrance p) :=
  stationary_of_unique hp (N24_5.isEntrance hp)
    (fun K hK hc => (n21_3 p hp K hK).2.1 (Or.inr hc)) d

theorem stationary_dyadic {p : Seed} (hp : p.good) :
    MeasurePreserving (Prod.map N24_5.dRay (N24_5.dField p)) (entrance p) (entrance p) := by
  have he : rescale p (Real.log 2) = Prod.map N24_5.dRay (N24_5.dField p) := by
    funext x
    simp only [rescale,Real.exp_log (by norm_num : (0 : ℝ) < 2),Complex.ofReal_ofNat]
    rfl
  rw [← he]
  exact stationary hp _

end IGBlueprint.Lib.N24_4
