import IGBlueprint.Lib.N2_2Green5

set_option autoImplicit false
noncomputable section

open Set Filter Topology MeasureTheory
open scoped NNReal ENNReal Classical

namespace IGBlueprint.Lib.N21_1Pair

open QuantumZipper QuantumZipper.K3 IGBlueprint.Lib.N2_2Green

/-- The square of the extended nonnegative tested chordal Poisson
integral has finite time integral, including tests meeting the trace.
Using extended integrals ensures that this also establishes genuine
spatial integrability almost everywhere. -/
theorem chord_poisson_lintegral_square_lt_top {W : ℝ → ℝ} {η : ℝ → ℂ} (hg : GenTrace W η)
    {T : ℝ} (hT : 0≤T) (φ : HTest) (hφ : ∀ z,0≤φ z) :
    ∫⁻ s in Icc 0 T,(∫⁻ z,ENNReal.ofReal (-pkP W s z*φ z))^2 < ⊤ := by
  let μ := volume.restrict (Icc 0 T)
  let ν := (volume : Measure ℂ).prod (volume : Measure ℂ)
  let F (p : ℝ × (ℂ × ℂ)) := ENNReal.ofReal (-pkP W p.1 p.2.1*φ p.2.1)*ENNReal.ofReal (-pkP W p.1 p.2.2*φ p.2.2)
  have hP := measurable_pkP hg.contW
  have hFm : Measurable F := by
    have hf := φ.continuous.measurable
    unfold F
    exact (ENNReal.measurable_ofReal.comp ((hP.comp (measurable_fst.prodMk measurable_snd.fst)).neg.mul (hf.comp measurable_snd.fst))).mul
      (ENNReal.measurable_ofReal.comp ((hP.comp (measurable_fst.prodMk measurable_snd.snd)).neg.mul (hf.comp measurable_snd.snd)))
  have hS (s : ℝ) : (∫⁻ z,ENNReal.ofReal (-pkP W s z*φ z))^2=∫⁻ p,F (s,p) ∂ν := by
    have hm : Measurable fun z => ENNReal.ofReal (-pkP W s z*φ z) :=
      ENNReal.measurable_ofReal.comp ((measurable_pkP_left hg.contW s).neg.mul φ.continuous.measurable)
    change _=∫⁻ p,ENNReal.ofReal (-pkP W s p.1*φ p.1)*ENNReal.ofReal (-pkP W s p.2*φ p.2) ∂ν
    rw [lintegral_prod_mul hm.aemeasurable hm.aemeasurable,pow_two]
  change ∫⁻ s,(∫⁻ z,ENNReal.ofReal (-pkP W s z*φ z))^2 ∂μ < ⊤
  simp_rw [hS]
  rw [lintegral_lintegral_swap hFm.aemeasurable]
  let G (p : ℂ × ℂ) := |φ p.1| *(|φ p.2| *(c5Vm W 0 p).toReal)
  have hG : Integrable G ν := integrable_dom hg (toTF φ) (toTF φ)
  refine lt_of_le_of_lt (lintegral_mono_ae ?_) hG.lintegral_lt_top
  filter_upwards [ae_ne_diag] with p hp
  by_cases hH : p.1∈QuantumZipper.H ∧ p.2∈QuantumZipper.H
  · let K (s : ℝ) := φ p.1*φ p.2*(pk W s p.1*pk W s p.2)
    obtain ⟨hki,hkv⟩ := integral_pk_mul_eq hg.contW hH.1 hH.2 hp hT
    have hi : Integrable K μ := ((intervalIntegrable_iff_integrableOn_Icc_of_le hT).1 hki).const_mul _
    have hK0 : ∀ s∈Icc 0 T,0≤K s := fun s hs => mul_nonneg (mul_nonneg (hφ _) (hφ _)) (pk_mul_nonneg hg.contW hH.1 hH.2 hs.1)
    have hFe (s : ℝ) (hs : s∈Icc 0 T) : F (s,p)=ENNReal.ofReal (K s) := by
      simp only [F,K,pkP_eq hs.1 hH.1,pkP_eq hs.1 hH.2]
      rw [← ENNReal.ofReal_mul (mul_nonneg (neg_nonneg.2 (pk_nonpos hg.contW hH.1 hs.1)) (hφ _))]
      congr 1
      ring
    have he : (∫⁻ s,F (s,p) ∂μ)=ENNReal.ofReal (∫ s,K s ∂μ) := by
      rw [ofReal_integral_eq_lintegral_ofReal hi (ae_restrict_of_forall_mem measurableSet_Icc hK0)]
      exact setLIntegral_congr_fun measurableSet_Icc hFe
    rw [he]
    apply ENNReal.ofReal_le_ofReal
    have hInt : (∫ s,K s ∂μ)=φ p.1*φ p.2*(VT W 0 p.1 p.2-VT W T p.1 p.2) := by
      change ∫ s in Icc 0 T,φ p.1*φ p.2*(pk W s p.1*pk W s p.2) = _
      rw [integral_const_mul,integral_Icc_eq_integral_Ioc,← intervalIntegral.integral_of_le hT,hkv,VT_zero hg.contW hg.zeroW hH.1 hH.2 hp]
    rw [hInt]
    change _≤|φ p.1| *(|φ p.2| *(c5Vm W 0 p).toReal)
    rw [abs_of_nonneg (hφ _),abs_of_nonneg (hφ _),c5Vm,indicator_of_mem (show p∈QuantumZipper.H ×ˢ QuantumZipper.H from hH)]
    change _≤φ p.1*(φ p.2*VT W 0 p.1 p.2)
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_left (sub_le_self _ (VT_nonneg _ _)) (mul_nonneg (hφ _) (hφ _))
  · have hz : ∫⁻ s,F (s,p) ∂μ=0 := by
      rw [← lintegral_zero (μ := μ)]
      apply lintegral_congr
      intro s
      rcases not_and_or.1 hH with h|h
      · simp [F,pkP_of_notMem h]
      · simp [F,pkP_of_notMem h]
    rw [hz]
    exact bot_le

end IGBlueprint.Lib.N21_1Pair
