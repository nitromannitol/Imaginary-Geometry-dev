import Mathlib.MeasureTheory.Measure.WithDensity

set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory
open scoped ENNReal
namespace IGBlueprint.Lib.N22_1

/-- The strictly positive finite deterministic seam tilt is reversible
at the level of each actual conditional field measure. -/
theorem reverse_seam_tilt {X : Type} [MeasurableSpace X] {W P : Measure X}
    {d : X→ℝ≥0∞} (hd : Measurable d) {c : ℝ≥0∞}
    (hc0 : c≠0) (hct : c≠∞)
    (hd0 : ∀ᵐ x∂W,d x≠0) (hdt : ∀ᵐ x∂W,d x≠∞)
    (h : W.withDensity d=c • P) :
    P.withDensity (fun x=>(d x)⁻¹)=c⁻¹ • W := by
  have he := withDensity_inv_same hd hd0 hdt
  rw [h,withDensity_smul_measure] at he
  have h' := congrArg (fun μ : Measure X=>c⁻¹ • μ) he
  simpa only [smul_smul,ENNReal.inv_mul_cancel hc0 hct,one_smul] using h'

end IGBlueprint.Lib.N22_1
