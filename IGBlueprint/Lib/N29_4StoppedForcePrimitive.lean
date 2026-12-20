import IGBlueprint.Lib.N29_4InitialCollider
import IGBlueprint.Lib.N29_4NoGapEntrance
import InteractingSLE.Spec.Sec7.PocketMartLife

set_option autoImplicit false
noncomputable section
open Set Filter Topology MeasureTheory ProbabilityTheory Finset
open scoped NNReal ENNReal Classical

namespace IGBlueprint.Lib.N29_4
open InteractingSLE InteractingSLE.MartChar

/-- A geometric force path with no singular defect strictly before a
finite horizon has the same primitive equation at the horizon by
continuity, and after stopping its density is the truncated reciprocal
gap. -/
theorem stopped_force_primitive {W V : ℝ≥0 → ℝ} (hV : IsForcePath W V) (C : ℝ≥0)
    (he : ∀ t < C, V t = V 0+∫ r in (0:ℝ)..(t:ℝ), 2/(V r.toNNReal-W r.toNNReal)) :
    let g := (Ioc (0:ℝ) (C:ℝ)).indicator (fun r => 2/(V r.toNNReal-W r.toNNReal))
    Integrable g ∧ ∀ t : ℝ≥0, V (min t C) = V 0+∫ r in (0:ℝ)..(t:ℝ), g r := by
  let f := fun r : ℝ => 2/(V r.toNNReal-W r.toNNReal)
  let g := (Ioc (0:ℝ) (C:ℝ)).indicator f
  have hf := hV.intervalIntegrable_gap (a := 0) (b := C) le_rfl C.coe_nonneg
  have hg : Integrable g := (integrable_indicator_iff measurableSet_Ioc).2
    ((intervalIntegrable_iff_integrableOn_Ioc_of_le C.coe_nonneg).1 hf)
  have hlt_int (t : ℝ≥0) : (∫ r in (0:ℝ)..(t:ℝ), g r) = ∫ r in (0:ℝ)..(min t C:ℝ≥0), f r := by
    unfold g
    rw [intervalIntegral.integral_of_le t.coe_nonneg,intervalIntegral.integral_of_le (min t C).coe_nonneg,
      setIntegral_indicator measurableSet_Ioc,Set.Ioc_inter_Ioc,max_self,NNReal.coe_min]
  refine ⟨hg,fun t => ?_⟩
  have hclosed : ∀ u ≤ C, V u = V 0+∫ r in (0:ℝ)..(u:ℝ), g r := by
    intro u hu
    rcases hu.lt_or_eq with h|h
    · rw [hlt_int,min_eq_left h.le]; exact he u h
    · subst u
      by_cases hC : C = 0
      · simp [hC]
      · have hC0 : 0 < C := pos_iff_ne_zero.2 hC
        have hc : Continuous (fun u : ℝ≥0 => V 0+∫ r in (0:ℝ)..(u:ℝ), g r) :=
          continuous_const.add ((intervalIntegral.continuous_primitive (fun a b => hg.intervalIntegrable) 0).comp NNReal.continuous_coe)
        have hs := (isClosed_eq hV.1 hc).closure_subset_iff.2 (show Iio C ⊆ {u | V u = V 0+∫ r in (0:ℝ)..(u:ℝ), g r} from
          fun u hu => by
            change V u = V 0+∫ r in (0:ℝ)..(u:ℝ), g r
            rw [hlt_int,min_eq_left hu.le]; exact he u hu)
        rw [_root_.closure_Iio' (show (Iio C).Nonempty from ⟨0,hC0⟩)] at hs
        exact hs (show C ∈ Set.Iic C from mem_Iic.2 le_rfl)
  rw [hclosed _ (min_le_right _ _),hlt_int,hlt_int,min_assoc,min_self]

end IGBlueprint.Lib.N29_4
