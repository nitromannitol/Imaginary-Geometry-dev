import IGBlueprint.Lib.N7_2FinOne

/-!
# Node 7.2: transport of a density through a reversal

`rev_prop`: if `P`, `P'` have positive densities `G`, `G'` against `M`, `M'`, the image of `M` is a
multiple of `w • M'`, and `F' G' ∘ E = K F G (w ∘ E)`, then the image of `F • P` is a multiple of
`F' • P'`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology
open scoped NNReal ENNReal

namespace IGBlueprint.Lib.N7_2Fin

open IGBlueprint IGBlueprint.Lib

variable {X Y : Type} [MeasurableSpace X] [MeasurableSpace Y]

theorem withDensity_exp_mul {μ : Measure X} {G F : X → ℝ} (hG : AEMeasurable G μ)
    (hF : AEMeasurable F μ) :
    (μ.withDensity fun c => ENNReal.ofReal (Real.exp (G c))).withDensity
      (fun c => ENNReal.ofReal (Real.exp (F c))) =
    μ.withDensity fun c => ENNReal.ofReal (Real.exp (F c + G c)) := by
  rw [← withDensity_mul₀ hG.exp.ennreal_ofReal hF.exp.ennreal_ofReal]
  congr 1
  funext c
  show ENNReal.ofReal _ * ENNReal.ofReal _ = _
  rw [← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add, add_comm]

/-- **Transport of densities.** All densities are given by their logarithms. -/
theorem rev_prop {M P : Measure X} {M' P' : Measure Y} {E : X → Y} (hE : Measurable E)
    {G F : X → ℝ} {G' F' w : Y → ℝ} (hG : AEMeasurable G M) (hF : AEMeasurable F M)
    (hG' : AEMeasurable G' M') (hF' : AEMeasurable F' M') (hw : AEMeasurable w M') (hw0 : ∀ᵐ d ∂M', 0 < w d)
    (hP : P = M.withDensity fun c => ENNReal.ofReal (Real.exp (G c)))
    (hP' : P' = M'.withDensity fun c => ENNReal.ofReal (Real.exp (G' c)))
    {a : ℝ≥0} (ha : 0 < a) (hM : M.map E = a • M'.withDensity fun c => ENNReal.ofReal (w c))
    {L : X → ℝ} (hwL : ∀ᵐ c ∂M, w (E c) = Real.exp (L c)) {K : ℝ}
    (hid : ∀ᵐ c ∂M, F' (E c) + G' (E c) = F c + G c + L c + K) :
    ∃ b : ℝ≥0, 0 < b ∧ (P.withDensity fun c => ENNReal.ofReal (Real.exp (F c))).map E =
      b • P'.withDensity fun c => ENNReal.ofReal (Real.exp (F' c)) := by
  rw [hP, hP', withDensity_exp_mul hG hF, withDensity_exp_mul hG' hF']
  set H : Y → ℝ≥0∞ := fun d => ENNReal.ofReal (Real.exp (F' d + G' d)) *
    (ENNReal.ofReal (w d))⁻¹ with hH
  have hHm : AEMeasurable H M' := (hF'.add hG').exp.ennreal_ofReal.mul hw.ennreal_ofReal.inv
  have hac : M.map E ≪ M' := by
    rw [hM]; exact (withDensity_absolutelyContinuous _ _).smul_left _
  have hb : (0 : ℝ) < Real.exp (-K) := Real.exp_pos _
  refine ⟨a * (Real.exp (-K)).toNNReal, mul_pos ha (Real.toNNReal_pos.2 hb),
    Measure.ext fun A hA => ?_⟩
  have h1 : ∀ᵐ c ∂M, ENNReal.ofReal (Real.exp (F c + G c)) =
      ENNReal.ofReal (Real.exp (-K)) * H (E c) := by
    filter_upwards [hwL, hid] with c h1 h2
    simp only [hH]
    rw [h1, h2, ← ENNReal.ofReal_inv_of_pos (Real.exp_pos _), ← Real.exp_neg,
      ← ENNReal.ofReal_mul (Real.exp_pos _).le, ← ENNReal.ofReal_mul hb.le, ← Real.exp_add,
      ← Real.exp_add]
    congr 2; ring
  have hset : ∫⁻ c in E ⁻¹' A, H (E c) ∂M = ∫⁻ d in A, H d ∂M.map E := by
    rw [← lintegral_indicator hA, lintegral_map' ((hHm.mono_ac hac).indicator hA) hE.aemeasurable,
      ← lintegral_indicator (hE hA)]
    rfl
  rw [Measure.map_apply hE hA, withDensity_apply _ (hE hA),
    lintegral_congr_ae (ae_restrict_of_ae h1), lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, hset,
    hM, Measure.restrict_smul, lintegral_smul_measure, restrict_withDensity hA,
    lintegral_withDensity_eq_lintegral_mul₀ hw.restrict.ennreal_ofReal hHm.restrict,
    Measure.smul_apply, withDensity_apply _ hA]
  have h2 : ∀ᵐ d ∂M'.restrict A, ((fun d => ENNReal.ofReal (w d)) * H) d =
      ENNReal.ofReal (Real.exp (F' d + G' d)) := by
    filter_upwards [ae_restrict_of_ae hw0] with d hd
    have h3 : ENNReal.ofReal (w d) ≠ 0 := (ENNReal.ofReal_pos.2 hd).ne'
    show ENNReal.ofReal (w d) * (_ * (ENNReal.ofReal (w d))⁻¹) = _
    rw [mul_comm, mul_assoc, ENNReal.inv_mul_cancel h3 ENNReal.ofReal_ne_top, mul_one]
  rw [lintegral_congr_ae h2]
  simp only [ENNReal.smul_def, smul_eq_mul, ENNReal.coe_mul]
  rw [mul_left_comm, mul_assoc]
  rfl

end IGBlueprint.Lib.N7_2Fin
