import IGBlueprint.Lib.N4_1PassiveRead

/-! The Möbius coefficients and passive clock depend only on the
passive read up to the current capacity. -/
set_option autoImplicit false
noncomputable section
open Set Filter Topology MeasureTheory Complex
open scoped NNReal ENNReal
open InteractingSLE Zhan.Retarget
namespace IGBlueprint.Lib.N4_1

theorem passive_coefficients_congr {a : ℝ} {w v v' : ℝ≥0 → ℝ} {t : ℝ≥0}
    (he : ∀ u ≤ t, v u = v' u) :
    alpha a w v t = alpha a w v' t ∧ beta a w v t = beta a w v' t ∧
    clk (rate a w v) t = clk (rate a w v') t ∧ mobC a w v t = mobC a w v' t := by
  have hα : ∀ s : ℝ≥0, s ≤ t → alpha a w v s = alpha a w v' s := by
    intro s hs
    have hI : (∫ u in (0 : ℝ)..s, (gap w v u^2)⁻¹) = ∫ u in (0 : ℝ)..s, (gap w v' u^2)⁻¹ := by
      apply intervalIntegral.integral_congr
      intro u hu
      rw [uIcc_of_le s.coe_nonneg] at hu
      change (gap w v u^2)⁻¹ = (gap w v' u^2)⁻¹
      rw [gap,gap,he _ ((Real.toNNReal_le_iff_le_coe.2 hu.2).trans hs)]
    rw [alpha,alpha,hI]
  have hβ : beta a w v t = beta a w v' t := by
    have hI : (∫ u in (0 : ℝ)..t, alpha a w v u / gap w v u^3) = ∫ u in (0 : ℝ)..t, alpha a w v' u / gap w v' u^3 := by
      apply intervalIntegral.integral_congr
      intro u hu
      rw [uIcc_of_le t.coe_nonneg] at hu
      have h := hα u.toNNReal (Real.toNNReal_le_iff_le_coe.2 hu.2)
      rw [Real.coe_toNNReal _ hu.1] at h
      change alpha a w v u / gap w v u^3 = alpha a w v' u / gap w v' u^3
      rw [h,gap,gap,he _ (Real.toNNReal_le_iff_le_coe.2 hu.2)]
    rw [beta,beta,hI]
  have hclock : clk (rate a w v) t = clk (rate a w v') t := by
    unfold clk
    apply intervalIntegral.integral_congr
    intro u hu
    rw [uIcc_of_le t.coe_nonneg] at hu
    have h := hα u.toNNReal (Real.toNNReal_le_iff_le_coe.2 hu.2)
    rw [Real.coe_toNNReal _ hu.1] at h
    change rate a w v u = rate a w v' u
    rw [rate,rate,h,gap,gap,he _ (Real.toNNReal_le_iff_le_coe.2 hu.2)]
  refine ⟨hα t le_rfl,hβ,hclock,?_⟩
  funext z
  rw [mobC,mobC,hα t le_rfl,hβ,Real.toNNReal_coe,he t le_rfl]

theorem passiveRead_coefficients_eq {a : ℝ} {w vk : ℝ≥0 → ℝ} {T : ℝ≥0∞} {t : ℝ≥0}
    (hP : PullData w vk a T) (hW : Continuous w) (ht : (t : ℝ≥0∞) < T) :
    alpha a w (passiveRead a w) t = alpha a w vk t ∧
    beta a w (passiveRead a w) t = beta a w vk t ∧
    clk (rate a w (passiveRead a w)) t = clk (rate a w vk) t ∧
    mobC a w (passiveRead a w) t = mobC a w vk t :=
  passive_coefficients_congr fun u hu => passiveRead_eq_of_pullData hP hW ((ENNReal.coe_le_coe.2 hu).trans_lt ht)

end IGBlueprint.Lib.N4_1

#print axioms IGBlueprint.Lib.N4_1.passive_coefficients_congr
#print axioms IGBlueprint.Lib.N4_1.passiveRead_coefficients_eq
