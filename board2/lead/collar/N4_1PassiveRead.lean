import IGBlueprint.Lib.N4_1ActualTargetRate
import InteractingSLE.Spec.ZhanGT4.DualSeedInstMeas

/-! A canonical adapted version of the passive target. The definition
uses interior-map limits and agrees with every separated real flow
before the passive anchor's lifetime. -/
set_option autoImplicit false
noncomputable section
open Set Filter Topology Complex MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal
open InteractingSLE InteractingSLE.Zhan.Retarget
namespace IGBlueprint.Lib.N4_1
open IGBlueprint
open InteractingSLE.ZhanGT4 (stepC tendsto_stepC)

def passiveRead (a : ℝ) (w : ℝ≥0 → ℝ) (t : ℝ≥0) : ℝ :=
  w t + limUnder atTop (fun n : ℕ => (QuantumZipper.fwdMap (fun s => w s.toNNReal) t ((a : ℂ) + stepC n * I)).re)

theorem passiveRead_adapted {Ω : Type} {mΩ : MeasurableSpace Ω} {𝓕 : Filtration ℝ≥0 mΩ}
    {W : ℝ≥0 → Ω → ℝ} (hW : Adapted 𝓕 W) (hWc : ∀ ω, Continuous (W · ω)) (a : ℝ) :
    Adapted 𝓕 (fun t ω => passiveRead a (W · ω) t) := by
  intro t
  let f := fun (n : ℕ) (ω : Ω) => (QuantumZipper.fwdMap (fun s => W s.toNNReal ω) t ((a : ℂ) + stepC n * I)).re
  have hm : ∀ n, Measurable[𝓕 t] (f n) := by
    intro n
    exact Complex.measurable_re.comp (ZhanGT4.measurable_fwdMap_of_adapted hW hWc t (by
      simp only [add_im,ofReal_im,mul_im,stepC,ofReal_re,I_im,mul_one,I_re,mul_zero,add_zero,zero_add]
      positivity))
  have hlim : Measurable[𝓕 t] (fun ω => limUnder atTop (fun n => f n ω)) := by
    letI : MeasurableSpace Ω := 𝓕 t
    exact (StronglyMeasurable.limUnder (l := atTop) (f := f) fun n => (hm n).stronglyMeasurable).measurable
  exact (hW t).add hlim

theorem passiveRead_eq_of_pullData {w vk : ℝ≥0 → ℝ} {a : ℝ} {T : ℝ≥0∞}
    (hP : PullData w vk a T) (hw : Continuous w) {t : ℝ≥0} (ht : (t : ℝ≥0∞) < T) :
    passiveRead a w t = vk t := by
  let W := fun s : ℝ => w s.toNNReal
  let v := fun r : ℝ => ((vk r.toNNReal - w r.toNNReal : ℝ) : ℂ)
  have hW : Continuous W := hw.comp continuous_real_toNNReal
  have hsep := hP.sep.isSep_of_lt ht
  have hv : QuantumZipper.IsForwardSol W (a : ℂ) t v := by
    refine ⟨continuous_ofReal.comp_continuousOn (hsep.cont_vk.sub hsep.cont_w),?_⟩
    intro s hs
    have hpos := hsep.pos s hs
    have ht' : (s.toNNReal : ℝ≥0∞) < T := by
      exact (ENNReal.coe_le_coe.2 (Real.toNNReal_le_iff_le_coe.2 hs.2)).trans_lt ht
    have he := hP.target s.toNNReal ht'
    rw [Real.coe_toNNReal _ hs.1] at he
    refine ⟨ofReal_ne_zero.2 (ne_of_gt hpos),?_⟩
    have hi : (∫ r in (0 : ℝ)..s, 2 / v r) = ((∫ r in (0 : ℝ)..s, 2 / (vk r.toNNReal - w r.toNNReal) : ℝ) : ℂ) := by
      rw [← intervalIntegral.integral_ofReal]
      exact intervalIntegral.integral_congr fun r hr => by simp only [v,ofReal_div,ofReal_ofNat]
    rw [hi]
    change ((vk s.toNNReal - w s.toNNReal : ℝ) : ℂ) = _
    rw [he]
    push_cast
    ring
  have hlim : Tendsto (fun n : ℕ => (a : ℂ) + stepC n * I) atTop (𝓝[H] (a : ℂ)) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_,Eventually.of_forall (fun n => ?_)⟩
    · simpa only [zero_mul,add_zero] using (tendsto_stepC.mul_const I).const_add (a : ℂ)
    · change 0 < ((a : ℂ) + stepC n * I).im
      simp only [add_im,ofReal_im,mul_im,stepC,ofReal_re,I_im,mul_one,I_re,mul_zero,add_zero,zero_add]
      positivity
  have he := (InteractingSLE.tendsto_fwdMap_of_isForwardSol hW t.coe_nonneg hv).comp hlim
  have hr : Tendsto (fun n : ℕ => (QuantumZipper.fwdMap W t ((a : ℂ) + stepC n * I)).re)
      atTop (𝓝 ((v t).re)) := (continuous_re.tendsto _).comp he
  unfold passiveRead
  rw [hr.limUnder_eq]
  simp only [v,Real.toNNReal_coe,ofReal_re]
  ring

theorem pullData_passiveRead {w vk : ℝ≥0 → ℝ} {a : ℝ} {T : ℝ≥0∞}
    (hP : PullData w vk a T) (hw : Continuous w) : PullData w (passiveRead a w) a T := by
  have he : ∀ t : ℝ≥0, (t : ℝ≥0∞) < T → passiveRead a w t = vk t :=
    fun t ht => passiveRead_eq_of_pullData hP hw ht
  refine ⟨hP.pos,hP.w_zero,?_,?_⟩
  · intro S hS hST
    have hs := hP.sep S hS hST
    have hEq : ∀ r ∈ Icc 0 S, passiveRead a w r.toNNReal = vk r.toNNReal := by
      intro r hr
      exact he _ ((ENNReal.coe_le_coe.2 (Real.toNNReal_mono hr.2)).trans_lt hST)
    refine ⟨hS,hs.cont_w,hs.cont_vk.congr (fun r hr => hEq r hr),?_⟩
    intro r hr
    change 0 < passiveRead a w r.toNNReal - w r.toNNReal
    rw [hEq r hr]
    exact hs.pos r hr
  · intro t ht
    rw [he t ht,hP.target t ht]
    congr 1
    apply intervalIntegral.integral_congr
    intro s hs
    rw [uIcc_of_le t.coe_nonneg] at hs
    change 2 / (vk s.toNNReal - w s.toNNReal) = 2 / (passiveRead a w s.toNNReal - w s.toNNReal)
    rw [he _ ((ENNReal.coe_le_coe.2 (Real.toNNReal_le_iff_le_coe.2 hs.2)).trans_lt ht)]

end IGBlueprint.Lib.N4_1

#print axioms IGBlueprint.Lib.N4_1.passiveRead
#print axioms IGBlueprint.Lib.N4_1.passiveRead_adapted
#print axioms IGBlueprint.Lib.N4_1.passiveRead_eq_of_pullData
#print axioms IGBlueprint.Lib.N4_1.pullData_passiveRead
