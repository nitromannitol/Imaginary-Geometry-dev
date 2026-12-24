import IGBlueprint.S79GaussianData
import IGBlueprint.Lib.N79_1Standard

/-! The outer observations and the annular cuts are standard Borel, for `GaMarkov79` and `GaMeasurable79`. -/

set_option autoImplicit false

namespace IGBlueprint.QMeas

open IGBlueprint IGBlueprint.Lib MeasureTheory

instance outerObservation_standard : StandardBorelSpace OuterObservation := by
  have h1 : StandardBorelSpace ((Bool → ℂ) × (Bool → ℂ × ℝ)) := inferInstance
  have h2 : StandardBorelSpace ((Bool → ℤ) × (Bool → ℂ) × (Bool → ℂ × ℝ)) := inferInstance
  have h3 : StandardBorelSpace (Marks × (Bool → ℤ) × (Bool → ℂ) × (Bool → ℂ × ℝ)) := inferInstance
  have h4 : StandardBorelSpace ((Bool → ℝ × ℝ) × Marks × (Bool → ℤ) × (Bool → ℂ) × (Bool → ℂ × ℝ)) :=
    inferInstance
  have h5 : StandardBorelSpace
      (DirectedPair × (Bool → ℝ × ℝ) × Marks × (Bool → ℤ) × (Bool → ℂ) × (Bool → ℂ × ℝ)) := inferInstance
  exact N79_1Std.standard_of_observed
    (fun M : OuterObservation => (M.paths,M.receiverEnds,M.jumps,M.offsets,M.seeds,M.spots))
    (fun x => ⟨x.1,x.2.1,x.2.2.1,x.2.2.2.1,x.2.2.2.2.1,x.2.2.2.2.2⟩) (fun _ => rfl) (fun _ => rfl)

instance annularCut_standard : StandardBorelSpace AnnularCut :=
  N79_1Std.standard_of_observed
    (fun I : AnnularCut => (I.outer,I.stub,I.time,I.modulus,I.driver,I.force))
    (fun x => ⟨x.1,x.2.1,x.2.2.1,x.2.2.2.1,x.2.2.2.2.1,x.2.2.2.2.2⟩) (fun _ => rfl) (fun _ => rfl)

end IGBlueprint.QMeas
