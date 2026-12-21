import IGBlueprint.Lib.N4_1SlabClock
import InteractingSLE.Spec.Zhan.TargetChangeProcessBrownianMart

/-! The image capacity is observed from the stopped slope alone. -/
set_option autoImplicit false
noncomputable section
open Set Filter Topology MeasureTheory
open scoped NNReal
open InteractingSLE Zhan.Retarget
namespace IGBlueprint.Lib.N4_1.SharedSlab
variable {ι : Type} {Ω : Type} {mΩ : MeasurableSpace Ω}
    {𝓕 : Filtration ℝ≥0 mΩ} {σ : Ω → ℝ≥0} {p : ∀ ω, SharedSlab ι (σ ω)}

theorem stopped_clock_read (t : ℝ≥0) (ω : Ω) :
    (p ω).s (cut (σ ω) t) =
      (∫ u in (0 : ℝ)..t, (p ω).a (cut (σ ω) u.toNNReal)^2) -
        ((t : ℝ)-cut (σ ω) t)*(p ω).a (cut (σ ω) t)^2 := by
  by_cases ht : t ≤ σ ω
  · rw [(p ω).clock_integral ht,cut_eq ht,sub_self,zero_mul,sub_zero]
  · have ht' := le_of_not_ge ht
    have hcut : cut (σ ω) t = σ ω := by simp [cut,min_eq_right ht']
    have hc : Continuous fun u : ℝ => (p ω).a (cut (σ ω) u.toNNReal)^2 :=
      ((p ω).cont_slope.comp continuous_real_toNNReal).pow 2
    have htail : (∫ u in (σ ω : ℝ)..(t : ℝ), (p ω).a (cut (σ ω) u.toNNReal)^2) =
        ((t : ℝ)-(σ ω : ℝ))*(p ω).a (σ ω)^2 := by
      calc
        _ = ∫ _u in (σ ω : ℝ)..(t : ℝ), (p ω).a (σ ω)^2 := by
          apply intervalIntegral.integral_congr
          intro u hu
          rw [uIcc_of_le (show (σ ω : ℝ) ≤ t from ht')] at hu
          have hs : σ ω ≤ u.toNNReal := (Real.le_toNNReal_iff_coe_le (show 0 ≤ u from (σ ω).coe_nonneg.trans hu.1)).2 hu.1
          simp [cut,min_eq_right hs]
        _ = _ := by rw [intervalIntegral.integral_const,smul_eq_mul]
    have hsplit := intervalIntegral.integral_add_adjacent_intervals (μ := volume)
      (hc.intervalIntegrable 0 (σ ω : ℝ)) (hc.intervalIntegrable (σ ω : ℝ) t)
    have hinit := (p ω).clock_integral (t := σ ω) le_rfl
    rw [cut_eq le_rfl] at hinit
    rw [hcut,← hsplit,← hinit,htail]
    ring

theorem adapted_clock_of_slope (hσ : IsStoppingTime 𝓕 fun ω => (σ ω : WithTop ℝ≥0))
    (ha : StronglyAdapted 𝓕 fun t ω => (p ω).a (cut (σ ω) t)) :
    StronglyAdapted 𝓕 fun t ω => (p ω).s (cut (σ ω) t) := by
  let A := fun t ω => (p ω).a (cut (σ ω) t)
  have hp : IsStronglyProgressive 𝓕 A :=
    ha.isStronglyProgressive_of_continuous fun ω => (p ω).cont_slope
  intro t
  have hI := stronglyMeasurable_integral_comp₂ hp hp (g := fun x : ℝ × ℝ => x.1^2) (by fun_prop) t
  have hcut : Measurable[𝓕 t] fun ω => cut (σ ω) t := by
    have h := ((isStoppingTime_const 𝓕 t).min hσ).measurable_of_le (i := t) (fun ω => min_le_left _ _)
    have h' := NNReal.continuous_coe.measurable.comp h.untopA
    convert h' using 1
    funext ω
    change ((min t (σ ω) : ℝ≥0) : ℝ) = ((min (t : WithTop ℝ≥0) (σ ω : WithTop ℝ≥0)).untopA : ℝ)
    rw [← WithTop.coe_min]
    rfl
  have hM : Measurable[𝓕 t] (fun ω => (∫ u in (0 : ℝ)..t, A u.toNNReal ω^2) -
      ((t : ℝ) - cut (σ ω) t)*(A t ω)^2) :=
    hI.measurable.sub ((measurable_const.sub hcut).mul ((ha t).measurable.pow_const 2))
  convert hM.stronglyMeasurable using 1
  funext ω
  exact stopped_clock_read t ω

end IGBlueprint.Lib.N4_1.SharedSlab

#print axioms IGBlueprint.Lib.N4_1.SharedSlab.stopped_clock_read
#print axioms IGBlueprint.Lib.N4_1.SharedSlab.adapted_clock_of_slope
