import IGBlueprint.Lib.N22_1UnpinnedLaw
import Mathlib.MeasureTheory.Measure.Count

set_option autoImplicit false
noncomputable section
open Set MeasureTheory ProbabilityTheory
open scoped ENNReal Classical
namespace IGBlueprint.Lib.N22_1
open IGBlueprint IGBlueprint.Lib N21_2 N25_2 LQGMetric

/-- Sampling all integer lifts of any section over the entrance coupling
produces the absolute whole-plane Gaussian intensity. -/
theorem count_lift_eq_model {Ω Ξ : Type} [MeasurableSpace Ω] [MeasurableSpace Ξ]
    {Q : Measure Ω} [IsProbabilityMeasure Q] {P : Measure Ξ} [IsProbabilityMeasure P]
    {h : Ξ→Fld ⊤} (hh : IsWholePlaneGFF h P) {r : ℝ} (hr : 0<r)
    {φ : PlaneTest} (hφ : mass φ=1) {F : Ω→PlaneField} (hF : Measurable F)
    (hQ : Q.map (reduceField r ∘ F)=wpField r) :
    ENNReal.ofReal r • (Q.prod Measure.count).map (fun x : Ω×ℤ=>shift (F x.1) ((x.2:ℝ)*r)) =
      (P.prod volume).map (model 1 h) := by
  have hm : Measurable (fun x : Ω×ℤ=>shift (F x.1) ((x.2:ℝ)*r)) := by
    apply measurable_distOn_iff.2
    intro ψ
    simp only [shift_apply_window]
    exact ((measurable_distOn_apply ψ).comp (hF.comp measurable_fst)).add
      (((measurable_of_countable (fun n : ℤ=>(n:ℝ))).comp measurable_snd).mul_const _ |>.mul_const _)
  rw [show (Measure.count : Measure ℤ)=Measure.sum Measure.dirac from rfl,Measure.prod_sum_right,Measure.map_sum hm.aemeasurable]
  simp_rw [Measure.prod_dirac,Measure.map_map hm measurable_prodMk_right]
  change ENNReal.ofReal r • Measure.sum (fun n : ℤ=>Q.map (fun x=>shift (F x) ((n:ℝ)*r)))=(P.prod volume).map (model 1 h)
  rw [←sum_lift_translates hr hφ hF,hQ,unpinned_eq_model hh hr hφ]

end IGBlueprint.Lib.N22_1
