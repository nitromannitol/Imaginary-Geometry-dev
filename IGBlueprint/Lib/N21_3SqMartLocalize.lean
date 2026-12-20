import IGBlueprint.Lib.N21_3Mixed
import IGBlueprint.Lib.N21_3DeterministicClamp

set_option autoImplicit false
noncomputable section
open Set Filter Topology MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal Real Classical
namespace IGBlueprint.Lib.N21_3
open IGBlueprint IGBlueprint.Lib N2_2Ito Semimart

theorem isSqMart_indicator_initial {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsFiniteMeasure P]
    {F : Filtration ℝ≥0 (inferInstance : MeasurableSpace Ω)} {M C : ℝ≥0→Ω→ℝ}
    (h : IsSqMart F P M C) {S : Set Ω} (hS : MeasurableSet[F 0] S) :
    IsSqMart F P (fun t=>S.indicator (M t)) (fun t=>S.indicator (C t)) := by
  refine ⟨martingale_indicator_of_zero h.mart hS,?_,fun t=>(h.memLp t).indicator (F.le 0 S hS)⟩
  have he : (fun t x=>S.indicator (M t) x ^ 2-S.indicator (C t) x)=
      (fun t=>S.indicator (fun x=>M t x^2-C t x)) := by
    funext t x
    by_cases hx:x∈S <;> simp [hx]
  rw [he]
  exact martingale_indicator_of_zero h.sq hS

theorem mode_isSqMart_of_ItoData {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsFiniteMeasure P]
    {F : Filtration ℝ≥0 (inferInstance : MeasurableSpace Ω)} {ι : Type} [Fintype ι] [DecidableEq ι]
    {X : ℝ≥0→Ω→ι→ℝ} {M : ι→ℝ≥0→Ω→ℝ} {b : ι→ℝ→Ω→ℝ} {a : ι→ι→ℝ→Ω→ℝ} {K : ℝ}
    (h : ItoData P F X M b a K) (i : ι) :
    IsSqMart F P (M i) (Ab a i i) := by
  refine ⟨h.mart i,?_ ,fun t=>MemLp.of_bound (((h.mart i).1 t).mono (F.le t)).aestronglyMeasurable K (ae_of_all _ fun x=>by simpa [Real.norm_eq_abs] using h.bdd i t x)⟩
  simpa [sq] using h.bracket i i

end IGBlueprint.Lib.N21_3
