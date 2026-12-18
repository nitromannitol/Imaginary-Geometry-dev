import IGBlueprint.Lib.N2_4CDFBounds

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal
namespace IGBlueprint.Lib.N2_4
open InteractingSLE InteractingSLE.Aux25

variable {α β r : ℝ}

theorem scaleMass_pos (hβ : -1 < β) : 0 < scaleMass α β :=
  add_pos_of_nonneg_of_pos (scaleFromZero_nonneg ⟨by norm_num,by norm_num⟩) (scaleTop_pos hβ)

theorem fullScale (hα : α < 1) (hβ : -1 < β) :
    IntervalIntegrable (scaleDens α β) volume 0 1 ∧
    ContinuousOn (scaleFromZero α β) (Icc 0 1) ∧ scaleFromZero α β 1 = scaleMass α β := by
  have h₀ := intervalIntegrable_scaleDens_zero (β := β) hα
    (show (1/2 : ℝ) ∈ Ioo 0 1 from ⟨by norm_num,by norm_num⟩)
  have h₁ := intervalIntegrable_scaleDens_one (α := α) hβ
  have h := h₀.trans h₁
  refine ⟨h,?_,(intervalIntegral.integral_add_adjacent_intervals h₀ h₁).symm⟩
  unfold scaleFromZero
  simpa only [uIcc_of_le zero_le_one] using!
    intervalIntegral.continuousOn_primitive_interval' h left_mem_uIcc

theorem mass_sub_eq (hα : α < 1) (hβ : -1 < β) (hr : r ∈ Ioo 0 1) :
    scaleMass α β - scaleFromZero α β r = ∫ t in r..1, scaleDens α β t := by
  obtain ⟨h,_,h₁⟩ := fullScale hα hβ
  have hi : IntervalIntegrable (scaleDens α β) volume r 1 :=
    h.mono_set (by rw [uIcc_of_le hr.2.le,uIcc_of_le zero_le_one]; exact Icc_subset_Icc_left hr.1.le)
  rw [← h₁,scaleFromZero,scaleFromZero,← intervalIntegral.integral_add_adjacent_intervals
    (intervalIntegrable_scaleDens_zero hα hr) hi,add_sub_cancel_left]

theorem separated_prob {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {E : Set Ω}
    (hα : α < 1) (hβ : -1 < β) (hr : r ∈ Ioo 0 1)
    (hc : ∀ a ∈ Ioo 0 1, r < a → 0 < scaleFromZero α β a →
      P Eᶜ ≤ ENNReal.ofReal (scaleFromZero α β r / scaleFromZero α β a))
    (hs : ∀ b ∈ Ioo 0 1, 0 < scaleMass α β - scaleFromZero α β b →
      P E ≤ ENNReal.ofReal ((scaleMass α β - scaleFromZero α β r) /
        (scaleMass α β - scaleFromZero α β b))) :
    P E = ENNReal.ofReal ((scaleMass α β - scaleFromZero α β r) / scaleMass α β) := by
  let F := scaleFromZero α β
  let m := scaleMass α β
  have hm : 0 < m := scaleMass_pos hβ
  obtain ⟨_,hh,h1⟩ := fullScale hα hβ
  have ht : Tendsto F (𝓝[<] 1) (𝓝 m) := by
    rw [← show F 1 = m from h1]
    exact (hh 1 ⟨zero_le_one,le_rfl⟩).mono_of_mem_nhdsWithin
      (Icc_mem_nhdsLT zero_lt_one)
  have ht' : Tendsto (fun b => m - F b) (𝓝[>] 0) (𝓝 m) := by
    have hz : Tendsto F (𝓝[>] 0) (𝓝 0) := by
      have hzero : F 0 = 0 := intervalIntegral.integral_same
      simpa only [hzero] using
        (show Tendsto F (𝓝[>] 0) (𝓝 (F 0)) from
          (hh 0 ⟨le_rfl,zero_le_one⟩).mono_of_mem_nhdsWithin (Icc_mem_nhdsGT zero_lt_one))
    simpa only [sub_zero] using (tendsto_const_nhds (x := m)).sub hz
  have hc' : P Eᶜ ≤ ENNReal.ofReal (F r / m) := by
    apply ge_of_tendsto ((ENNReal.continuous_ofReal.tendsto _).comp
      ((tendsto_const_nhds (x := F r)).div ht hm.ne'))
    filter_upwards [Ioo_mem_nhdsLT hr.2,ht.eventually (lt_mem_nhds hm)] with a ha ha'
    exact hc a ⟨hr.1.trans ha.1,ha.2⟩ ha.1 ha'
  have hs' : P E ≤ ENNReal.ofReal ((m - F r) / m) := by
    apply ge_of_tendsto ((ENNReal.continuous_ofReal.tendsto _).comp
      ((tendsto_const_nhds (x := m - F r)).div ht' hm.ne'))
    filter_upwards [Ioo_mem_nhdsGT zero_lt_one,ht'.eventually (lt_mem_nhds hm)] with b hb hb'
    exact hs b hb hb'
  refine le_antisymm hs' ?_
  have hcr : P.real Eᶜ ≤ F r / m := by
    have h := ENNReal.toReal_mono ENNReal.ofReal_ne_top hc'
    rwa [ENNReal.toReal_ofReal (div_nonneg (scaleFromZero_nonneg (Ioo_subset_Icc_self hr)) hm.le)] at h
  have hsum : 1 ≤ P.real E + P.real Eᶜ := by
    simpa only [union_compl_self,probReal_univ] using measureReal_union_le (μ := P) E Eᶜ
  apply (ENNReal.ofReal_le_iff_le_toReal (measure_ne_top P E)).2
  change (m - F r) / m ≤ P.real E
  rw [sub_div,div_self hm.ne']
  linarith

end IGBlueprint.Lib.N2_4
