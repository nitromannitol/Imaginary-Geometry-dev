import MoT.S07IA
import MoT.S03F1A

/-!
# S07I, file C: the physical chart is a measurable function of the ray, as the limit of `e^n g_{t,n}`
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric MeasureTheory IGBlueprint IGBlueprint.Lib
open scoped NNReal Real Classical

namespace MoT.S07I

theorem aemeasurable_chart {P : Measure PlaneRay} (hP : ∀ᵐ a ∂P, a.generated) (t : ℝ) {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1) :
    AEMeasurable (fun a : PlaneRay => Anc7.rayChart a t z) P := by
  have hS : MeasurableSet {a : PlaneRay | Continuous a.U ∧ Continuous a.η} := by
    have h1 : Measurable fun a : PlaneRay => decide (Continuous a.U ∧ Continuous a.η) :=
      measurable_fst.comp (measurable_snd.comp (measurable_snd.comp (measurable_snd.comp Lib.N20_0.measurable_planeTuple)))
    simpa [Set.preimage] using h1 (measurableSet_singleton true)
  have hU (s : ℝ) : Measurable fun a : PlaneRay => a.U s := (measurable_pi_apply s).comp Lib.N20_0.measurable_planeU
  have hw (s : ℝ) : Measurable fun a : PlaneRay => a.w s :=
    (Complex.measurable_arg.comp (S03F1.continuous_cis.measurable.comp (hU s))).neg
  refine aemeasurable_of_tendsto_metrizable_ae' (f := fun (n : ℕ) (a : PlaneRay) => (Real.exp n : ℂ) * S07H.revFlow a t n z)
    (fun n => AEMeasurable.const_mul ?_ _) ?_
  · let W (a : PlaneRay) : C(ℝ≥0, ℝ) := if h : Continuous a.U ∧ Continuous a.η then
      ⟨(a.inward (-(n : ℝ))).W, by
        have := h.1
        show Continuous fun q : ℝ≥0 => a.w (-(n : ℝ)) - (a.U (-(n : ℝ) + q) - a.U (-(n : ℝ)))
        fun_prop⟩ else 0
    have hW : Measurable W := by
      refine ContinuousMap.measurable_iff_eval.2 fun q => ?_
      have e : (fun a => W a q) = {a : PlaneRay | Continuous a.U ∧ Continuous a.η}.indicator
          fun a => a.w (-(n : ℝ)) - (a.U (-(n : ℝ) + q) - a.U (-(n : ℝ))) := by
        funext a
        by_cases h : Continuous a.U ∧ Continuous a.η
        · rw [indicator_of_mem (by exact h)]; simp only [W, dite_eq_left h]; rfl
        · rw [indicator_of_notMem (by exact h)]; simp only [W, dite_eq_right h]; rfl
      rw [e]
      exact ((hw _).sub ((hU _).sub (hU _))).indicator hS
    refine ⟨fun a => radialInv (W a) ((n : ℝ) - t).toNNReal z,
      (N20_1T.continuous_radialInv_point _ (by simpa using hz)).measurable.comp hW, ?_⟩
    filter_upwards [hP] with a ha
    have h := Lib.N20_0.continuous_of_generated ha
    simp only [W, dite_eq_left h]; rfl
  · filter_upwards [hP] with a ha
    exact (flow_tendsto ha t hz).comp tendsto_natCast_atTop_atTop

end MoT.S07I
