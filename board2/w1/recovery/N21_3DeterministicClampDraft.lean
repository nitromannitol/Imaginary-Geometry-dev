import IGBlueprint.Lib.N21_3CrossTelescope
import IGBlueprint.Lib.N21_3BrownianCrossSupport

set_option autoImplicit false
noncomputable section
open Set Filter Topology MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal Real Classical
namespace IGBlueprint.Lib.N21_3
open IGBlueprint IGBlueprint.Lib N2_2Ito

theorem martingale_min_const {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsFiniteMeasure P]
    {F : Filtration ℝ≥0 (inferInstance : MeasurableSpace Ω)} {M : ℝ≥0→Ω→ℝ}
    (hM : Martingale M F P) (T : ℝ≥0) : Martingale (fun t=>M (min t T)) F P := by
  refine martingale_iff_setIntegral_eq.2 ⟨fun t=>(hM.1 (min t T)).mono (F.mono (min_le_left _ _)),
    fun t=>hM.integrable _,?_⟩
  intro s t hst A hA
  by_cases h : s≤T
  · rw [min_eq_left h]
    exact hM.setIntegral_eq (le_min hst h) hA
  · rw [min_eq_right (le_of_not_ge h),min_eq_right ((le_of_not_ge h).trans hst)]

theorem isSqMart_min_const {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsFiniteMeasure P]
    {F : Filtration ℝ≥0 (inferInstance : MeasurableSpace Ω)} {M C : ℝ≥0→Ω→ℝ}
    (hM : IsSqMart F P M C) (T : ℝ≥0) :
    IsSqMart F P (fun t=>M (min t T)) (fun t=>C (min t T)) :=
  ⟨martingale_min_const hM.mart T,martingale_min_const hM.sq T,fun t=>hM.memLp _⟩

end IGBlueprint.Lib.N21_3
