import IGBlueprint.Lib.GapFatou

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real

/-! # The limit gap path stays in `[0, 2π]` without collision time

On the good event with finite `liminf`s of the localized drift integrals, the limit path takes
values in `[0, 2π]`, spends zero time at the ends and has integrable reciprocal distances to
them (`noCollisionTime_gLim`). -/

namespace IGBlueprint.Lib.GapProps

open InteractingSLE.Bessel IGBlueprint.Lib.GapPath IGBlueprint.Lib.GapTest
  IGBlueprint.Lib.GapEst IGBlueprint.Lib.GapLimit IGBlueprint.Lib.GapFatou

variable {a m : ℝ}

theorem mem_Icc_of_ae {g : ℝ → ℝ} (hg : Continuous g)
    (h : ∀ N : ℕ, ∀ᵐ r ∂volume.restrict (Ioc 0 (N : ℝ)), g r ∈ Ioo 0 (2 * π)) {s : ℝ}
    (hs : 0 ≤ s) : g s ∈ Icc 0 (2 * π) := by
  by_contra hns
  have hopen : IsOpen (Icc (0 : ℝ) (2 * π))ᶜ := isClosed_Icc.isOpen_compl
  have hev : ∀ᶠ r in 𝓝 s, g r ∉ Icc 0 (2 * π) :=
    hg.continuousAt.eventually (hopen.mem_nhds hns)
  obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff.1 hev
  obtain ⟨N, hN⟩ := exists_nat_gt (s + δ)
  have hsub : Ioo s (s + δ) ⊆ Ioc 0 (N : ℝ) := fun r hr =>
    ⟨hs.trans_lt hr.1, (hr.2.trans hN).le⟩
  have h1 := ae_restrict_of_ae_restrict_of_subset hsub (h N)
  rw [ae_restrict_iff' measurableSet_Ioo] at h1
  have h2 : ∀ᵐ r ∂volume, r ∉ Ioo s (s + δ) := by
    filter_upwards [h1] with r hr hrin
    have hd : dist r s < δ := by
      rw [Real.dist_eq, abs_lt]; constructor <;> linarith [hrin.1, hrin.2]
    exact hball hd (Ioo_subset_Icc_self (hr hrin))
  have h3 : volume (Ioo s (s + δ)) = 0 := measure_eq_zero_iff_ae_notMem.2 h2
  rw [Real.volume_Ioo, ENNReal.ofReal_eq_zero] at h3
  linarith

theorem inv_le_abs_cot {y : ℝ} (hy : y ∈ Ioo 0 (2 * π)) : y⁻¹ ≤ |Real.cot (y / 2)| + 1 := by
  have hpi := pi_gt_two
  rcases le_total y (π / 2) with h | h
  · have := inv_le_cot_half hy.1 h
    rw [one_div] at this
    linarith [le_abs_self (Real.cot (y / 2))]
  · have : y⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by linarith)
    linarith [abs_nonneg (Real.cot (y / 2))]

theorem inv_sub_le_abs_cot {y : ℝ} (hy : y ∈ Ioo 0 (2 * π)) :
    (2 * π - y)⁻¹ ≤ |Real.cot (y / 2)| + 1 := by
  have h := inv_le_abs_cot (y := 2 * π - y) ⟨by linarith [hy.2], by linarith [hy.1]⟩
  rwa [cot_half_two_pi_sub, abs_neg] at h

theorem abs_drift_le_cut2 {η y : ℝ} (hη : 0 < η) (hηπ : η ≤ π / 2) (ha : 0 ≤ a) :
    |a * Real.cot (y / 2) - m| ≤ cut2 η y * |a * Real.cot (y / 2) - m| + dB a m η := by
  have hpi := pi_gt_two
  have hcot : 0 ≤ Real.cot (η / 2) := cot_half_nonneg hη (by linarith)
  by_cases hy : y ∈ Icc η (2 * π - η)
  · have h1 := abs_cot_half_le_of_mem hη (by linarith) hy
    have : |a * Real.cot (y / 2) - m| ≤ dB a m η := by
      unfold dB
      calc |a * Real.cot (y / 2) - m| ≤ |a * Real.cot (y / 2)| + |m| := abs_sub _ _
        _ = a * |Real.cot (y / 2)| + |m| := by rw [abs_mul, abs_of_nonneg ha]
        _ ≤ a * Real.cot (η / 2) + |m| := by gcongr
    have := mul_nonneg (cut2_nonneg η y) (abs_nonneg (a * Real.cot (y / 2) - m))
    linarith
  · have hc : 1 ≤ cut2 η y := by
      simp only [mem_Icc, not_and_or, not_le] at hy
      unfold cut2
      rcases hy with h | h
      · rw [cut_eq_one hη h.le]; linarith [cut_nonneg η (2 * π - y)]
      · rw [cut_eq_one hη (by linarith : 2 * π - y ≤ η)]; linarith [cut_nonneg η y]
    have hdB : 0 ≤ dB a m η := by unfold dB; positivity
    have := mul_le_mul_of_nonneg_right hc (abs_nonneg (a * Real.cot (y / 2) - m))
    linarith

section Pathwise

variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {B : ℝ≥0 → Ω → ℝ} {e x : ℝ}

/-- The hypotheses of the pathwise conclusions. -/
def Fin0 (a m e x : ℝ) (B : ℝ≥0 → Ω → ℝ) (ω : Ω) : Prop :=
  Good a m e x B ω ∧ ∀ N : ℕ, Yv a m e x B (eps a m e 0) (N : ℝ≥0) ω < ∞

theorem continuous_gLim_real (hBc : ∀ ω, Continuous (B · ω)) (ha : 0 < a) {ω : Ω}
    (hω : Good a m e x B ω) : Continuous fun r : ℝ => gLim a m e x B r.toNNReal ω :=
  (continuous_gLim hBc ha hω).comp continuous_real_toNNReal

theorem ae_mem_Ioo (hBc : ∀ ω, Continuous (B · ω)) (ha : 0 < a) {ω : Ω}
    (hω : Fin0 a m e x B ω) (N : ℕ) :
    ∀ᵐ r ∂volume.restrict (Ioc 0 (N : ℝ)), gLim a m e x B r.toNNReal ω ∈ Ioo 0 (2 * π) :=
  ae_mem_Ioo_of_lt_top hBc ha hω.1 (eps_pos ha 0) (hω.2 N)

theorem gLim_mem_Icc (hBc : ∀ ω, Continuous (B · ω)) (ha : 0 < a) {ω : Ω}
    (hω : Fin0 a m e x B ω) (s : ℝ≥0) : gLim a m e x B s ω ∈ Icc 0 (2 * π) := by
  have := mem_Icc_of_ae (continuous_gLim_real hBc ha hω.1) (ae_mem_Ioo hBc ha hω) s.coe_nonneg
  simpa using this

theorem integrableOn_cut2 (hBc : ∀ ω, Continuous (B · ω)) (ha : 0 < a) {ω : Ω}
    (hω : Fin0 a m e x B ω) (N : ℕ) :
    IntegrableOn (fun r : ℝ => cut2 (eps a m e 0) (gLim a m e x B r.toNNReal ω) *
      |a * Real.cot (gLim a m e x B r.toNNReal ω / 2) - m|) (Ioc 0 (N : ℝ)) := by
  have hc := continuous_gLim_real hBc ha hω.1
  have hmeas : Measurable fun r : ℝ => cut2 (eps a m e 0) (gLim a m e x B r.toNNReal ω) *
      |a * Real.cot (gLim a m e x B r.toNNReal ω / 2) - m| :=
    ((continuous_cut2 _).measurable.comp hc.measurable).mul
      (continuous_abs.measurable.comp ((measurable_const.mul
        (GapContraction.measurable_cot'.comp (hc.measurable.div_const 2))).sub measurable_const))
  refine ⟨hmeas.aestronglyMeasurable, (hasFiniteIntegral_iff_ofReal ?_).2 ?_⟩
  · exact ae_of_all _ fun r => mul_nonneg (cut2_nonneg _ _) (abs_nonneg _)
  · have := lintegral_lt_top_of_lt_top hBc ha hω.1 (eps_pos ha 0) (hω.2 N)
    simpa using this

theorem integrableOn_cot (hBc : ∀ ω, Continuous (B · ω)) (ha : 0 < a) {ω : Ω}
    (hω : Fin0 a m e x B ω) (N : ℕ) :
    IntegrableOn (fun r : ℝ => Real.cot (gLim a m e x B r.toNNReal ω / 2)) (Ioc 0 (N : ℝ)) := by
  have hpi := pi_gt_two
  have hc := continuous_gLim_real hBc ha hω.1
  have hη := eps_pos (m := m) (e := e) ha 0
  have hηπ := eps_le_pi (m := m) (e := e) ha 0
  have hf := integrableOn_cut2 hBc ha hω N
  refine Integrable.mono' ((hf.add (integrableOn_const (C := dB a m (eps a m e 0) + |m|)
    (by simp))).div_const a)
    (GapContraction.measurable_cot'.comp (hc.measurable.div_const 2)).aestronglyMeasurable ?_
  filter_upwards with r
  set y := gLim a m e x B r.toNNReal ω
  have h1 := abs_drift_le_cut2 (m := m) (y := y) hη (by linarith) ha.le
  have h2 : a * |Real.cot (y / 2)| ≤ |a * Real.cot (y / 2) - m| + |m| := by
    have e1 : |a * Real.cot (y / 2)| = a * |Real.cot (y / 2)| := by rw [abs_mul, abs_of_pos ha]
    rw [← e1]
    calc |a * Real.cot (y / 2)| = |(a * Real.cot (y / 2) - m) + m| := by ring_nf
      _ ≤ |a * Real.cot (y / 2) - m| + |m| := abs_add_le _ _
  rw [Real.norm_eq_abs, le_div_iff₀ ha]
  simp only [Pi.add_apply]
  linarith

theorem integrableOn_inv (hBc : ∀ ω, Continuous (B · ω)) (ha : 0 < a) {ω : Ω}
    (hω : Fin0 a m e x B ω) (N : ℕ) :
    IntegrableOn (fun r : ℝ => (gLim a m e x B r.toNNReal ω)⁻¹) (Ioc 0 (N : ℝ)) ∧
      IntegrableOn (fun r : ℝ => (2 * π - gLim a m e x B r.toNNReal ω)⁻¹) (Ioc 0 (N : ℝ)) := by
  have hc := continuous_gLim_real hBc ha hω.1
  have hcot := integrableOn_cot hBc ha hω N
  have hb : IntegrableOn (fun r : ℝ => |Real.cot (gLim a m e x B r.toNNReal ω / 2)| + 1)
      (Ioc 0 (N : ℝ)) := hcot.abs.add (integrableOn_const (by simp))
  have hae := ae_mem_Ioo hBc ha hω N
  constructor
  · refine Integrable.mono' hb (hc.measurable.inv).aestronglyMeasurable ?_
    filter_upwards [hae] with r hr
    rw [Real.norm_eq_abs, abs_of_pos (inv_pos.2 hr.1)]
    exact inv_le_abs_cot hr
  · refine Integrable.mono' hb ((measurable_const.sub hc.measurable).inv).aestronglyMeasurable ?_
    filter_upwards [hae] with r hr
    rw [Real.norm_eq_abs, abs_of_pos (inv_pos.2 (by linarith [hr.2]))]
    exact inv_sub_le_abs_cot hr

theorem noCollisionTime_gLim (hBc : ∀ ω, Continuous (B · ω)) (ha : 0 < a) {ω : Ω}
    (hω : Fin0 a m e x B ω) (t : ℝ≥0) : noCollisionTime (gLim a m e x B · ω) t := by
  obtain ⟨N, hN⟩ := exists_nat_gt (t : ℝ)
  have hsub : Ioc 0 (t : ℝ) ⊆ Ioc 0 (N : ℝ) := Ioc_subset_Ioc_right hN.le
  obtain ⟨h1, h2⟩ := integrableOn_inv hBc ha hω N
  refine ⟨?_, ?_, ?_⟩
  · have h := ae_restrict_of_ae_restrict_of_subset hsub (ae_mem_Ioo hBc ha hω N)
    rwa [Measure.restrict_congr_set Ioc_ae_eq_Icc] at h
  · exact (intervalIntegrable_iff_integrableOn_Ioc_of_le t.coe_nonneg).2 (h1.mono_set hsub)
  · exact (intervalIntegrable_iff_integrableOn_Ioc_of_le t.coe_nonneg).2 (h2.mono_set hsub)

end Pathwise

end IGBlueprint.Lib.GapProps
