import IGBlueprint.Lib.N2_2Integrand

/-! The drift correction is integrable at every spatial point, including
points swallowed before the observation stop. The time integral of the
nonnegative Poisson kernel is bounded by the initial imaginary height. -/
set_option autoImplicit false
noncomputable section
open MeasureTheory Set Filter Topology Complex
open scoped NNReal ENNReal
namespace IGBlueprint.Lib.N4_1
open N2_2Green N2_2Adapt N2_2Integrand QuantumZipper InteractingSLE

/-- The forward Poisson factor integrates to at most the starting height,
even through a swallowing time. -/
theorem forward_poisson_time_L1 {W : ℝ → ℝ} (hW : Continuous W) {z : ℂ} (hz : z ∈ H) :
    IntegrableOn (fun s => -pk W s z) (Ioi 0) ∧
      ∫ s in Ioi 0, -pk W s z ≤ z.im := by
  let p (s : ℝ) := -pkP W s z
  have hm : Measurable p := ((measurable_pkP hW).comp (measurable_id.prodMk measurable_const)).neg
  have hp (s : ℝ) (hs : 0 ≤ s) : p s = -pk W s z := by unfold p; rw [pkP_eq hs hz]
  have hnonneg : ∀ s ≥ 0, 0 ≤ p s := fun s hs => by rw [hp s hs]; exact neg_nonneg.2 (pk_nonpos hW hz hs)
  have hl : ∫⁻ s in Ioi 0, ENNReal.ofReal (p s) ≤ ENNReal.ofReal z.im := by
    have hsqrt (u : ℝ) (hu : 0 ≤ u) : Real.sqrt (p u)^2 = p u :=
      Real.sq_sqrt (hnonneg u hu)
    have heq (t : ℝ) :
        ∫⁻ u in Ioc 0 t, ENNReal.ofReal (Real.sqrt (p u)^2) =
        ∫⁻ u in Ioc 0 t, ENNReal.ofReal (p u) :=
      setLIntegral_congr_fun measurableSet_Ioc fun u hu => congrArg ENNReal.ofReal (hsqrt u hu.1.le)
    rw [← setLIntegral_congr_fun measurableSet_Ioi
      (fun u hu => congrArg ENNReal.ofReal (hsqrt u hu.le))]
    apply lintegral_Ioi_le_of_lt (Real.continuous_sqrt.measurable.comp hm) (L := swallowTime W z)
    · intro s hs hstop
      change Real.sqrt (p s) = 0
      rw [hp s hs.le,pk_eq_zero_of_le hstop,neg_zero,Real.sqrt_zero]
    · intro t ht
      change (∫⁻ u in Ioc 0 (t:ℝ), ENNReal.ofReal (Real.sqrt (p u)^2)) ≤ _
      rw [heq]
      have hT : 0 ≤ (t:ℝ) := t.coe_nonneg
      have ht' : ENNReal.ofReal (t:ℝ) < swallowTime W z := by rw [ENNReal.ofReal_coe_nnreal]; exact ht
      have hz' := mem_compl_hull hz ht'
      have hsol := Ito.isForwardSol_fwdMap_of_mem hW hT hz'
      have hcont : ContinuousOn (fun s => 2 / fwdMap W s z) (Icc 0 (t:ℝ)) :=
        continuousOn_const.div hsol.1 (fun s hs => (hsol.2 s hs).1)
      have hint := hcont.intervalIntegrable_of_Icc (μ := volume) hT
      have hI : IntervalIntegrable p volume 0 t := by
        refine ((Complex.imCLM.continuous.comp_continuousOn hcont).neg.intervalIntegrable_of_Icc (μ := volume) hT).congr ?_
        intro s hs
        rw [uIoc_of_le hT] at hs
        change -(2/fwdMap W s z).im = p s
        rw [hp s hs.1.le,pk_eq_of_lt ((ENNReal.ofReal_le_ofReal hs.2).trans_lt ht')]
      have hi : ∫ s in (0:ℝ)..(t:ℝ),p s = z.im-(fwdMap W t z).im := by
        have he := congrArg Complex.im (hsol.2 t ⟨hT,le_rfl⟩).2
        simp only [Complex.add_im,Complex.sub_im,Complex.ofReal_im,sub_zero] at he
        have hei := Complex.imCLM.intervalIntegral_comp_comm hint
        change (∫ s in (0:ℝ)..(t:ℝ), (2/fwdMap W s z).im) = (∫ s in (0:ℝ)..(t:ℝ), 2/fwdMap W s z).im at hei
        have hh : ∫ s in (0:ℝ)..(t:ℝ),p s = -(∫ s in (0:ℝ)..(t:ℝ), (2/fwdMap W s z).im) := by
          rw [← intervalIntegral.integral_neg]
          apply intervalIntegral.integral_congr
          intro s hs
          rw [uIcc_of_le hT] at hs
          rw [hp s hs.1,pk_eq_of_lt ((ENNReal.ofReal_le_ofReal hs.2).trans_lt ht')]
        rw [hh,hei]
        linarith
      rw [← ofReal_integral_eq_lintegral_ofReal ((intervalIntegrable_iff_integrableOn_Ioc_of_le hT).1 hI)
        (ae_restrict_of_forall_mem measurableSet_Ioc fun s hs => hnonneg s hs.1.le),
        ← intervalIntegral.integral_of_le hT,hi]
      exact ENNReal.ofReal_le_ofReal (by linarith [Ito.im_fwdMap_pos hW hT hz' ⟨hT,le_rfl⟩])
  have hpInt : IntegrableOn p (Ioi 0) := ⟨hm.aestronglyMeasurable,
    (hasFiniteIntegral_iff_ofReal (ae_restrict_of_forall_mem measurableSet_Ioi fun s hs => hnonneg s hs.le)).2
      (hl.trans_lt ENNReal.ofReal_lt_top)⟩
  have hpb : ∫ s in Ioi 0,p s ≤ z.im := by
    rw [integral_eq_lintegral_of_nonneg_ae (ae_restrict_of_forall_mem measurableSet_Ioi fun s hs => hnonneg s hs.le)
      hpInt.aestronglyMeasurable]
    exact ENNReal.toReal_le_of_le_ofReal hz.le hl
  refine ⟨hpInt.congr_fun (fun s hs => hp s hs.le) measurableSet_Ioi,?_⟩
  rwa [← setIntegral_congr_fun measurableSet_Ioi (fun s hs => hp s hs.le)]

end IGBlueprint.Lib.N4_1
