import IGBlueprint.Lib.N21_1DiskRestartFieldFiber

set_option autoImplicit false
noncomputable section
open Set Filter Topology MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal Real Classical
namespace IGBlueprint.Lib.N21_2
open IGBlueprint IGBlueprint.Lib.N21_1Pair

/-- The character determinacy of the disk field also holds for finite
restrictions of a common experiment. -/
theorem diskField_map_eq_of_char_finite {Ω : Type} [MeasurableSpace Ω]
    {P : Measure Ω} [IsFiniteMeasure P] {F G : Ω→DiskField}
    (hF : Measurable F) (hG : Measurable G)
    (h : ∀ φ : DiskTest, (∫ x,cis (F x φ)∂P)=(∫ x,cis (G x φ)∂P)) :
    P.map F=P.map G := by
  by_cases he : P univ=0
  · have h0 : P=0 := Measure.measure_univ_eq_zero.mp he
    simp [h0]
  · let Q := (P univ)⁻¹ • P
    haveI : IsProbabilityMeasure Q := ⟨by
      dsimp [Q]
      exact ENNReal.inv_mul_cancel he (measure_ne_top P univ)⟩
    have heq : Q.map F=Q.map G := diskField_map_eq_of_char hF hG (fun φ=>by
      simp only [mul_comm Complex.I]
      change (∫ x,cis (F x φ)∂Q)=(∫ x,cis (G x φ)∂Q)
      simp only [Q,integral_smul_measure,h φ])
    have hPQ : P=P univ • Q := by
      dsimp [Q]
      rw [smul_smul,ENNReal.mul_inv_cancel he (measure_ne_top P univ),one_smul]
    calc P.map F=(P univ • Q).map F := congrArg (fun μ : Measure Ω=>μ.map F) hPQ
      _ = P univ • Q.map F := Measure.map_smul _ hF.aemeasurable
      _ = P univ • Q.map G := by rw [heq]
      _ = (P univ • Q).map G := (Measure.map_smul _ hG.aemeasurable).symm
      _ = P.map G := congrArg (fun μ : Measure Ω=>μ.map G) hPQ.symm

end IGBlueprint.Lib.N21_2
