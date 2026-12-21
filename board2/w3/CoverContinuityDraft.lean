import IGBlueprint.Lib.N23_1FrontierInduction
import IGBlueprint.Lib.N23_1LiftRecords

set_option autoImplicit false
noncomputable section
open Set Filter Topology Metric
open scoped NNReal Real

namespace IGBlueprint.Lib.N23_1
open IGBlueprint IGBlueprint.Lib

/-- Global continuity of the normalized cover tip follows from the local
continuous normalized logarithm and the exact sewing identity. -/
theorem continuous_radialCoverTip_of_restarts {W : Angle} (hW : Continuous W)
    (hg : ∀ t, diskGenerated W t)
    (hgs : ∀ s r, diskGenerated (RadSew.shiftW W s) r)
    (hc : ∀ s, Continuous (radialTip (RadSew.shiftW W s))) : Continuous (radialCoverTip W) := by
  apply continuous_iff_continuousAt.2
  intro t
  have hWu := isCompact_Icc.uniformContinuousOn_of_continuous (s := Icc (0 : ℝ≥0) (t+1)) hW.continuousOn
  obtain ⟨δ,hδ,hδW⟩ := Metric.uniformContinuousOn_iff.1 hWu (1/100) (by norm_num)
  let T : ℝ≥0 := (min (δ/2) (1/10000)).toNNReal
  have hTR : (T : ℝ) = min (δ/2) (1/10000) := Real.coe_toNNReal _ (by positivity)
  have hT : 0 < T := by rw [←NNReal.coe_pos,hTR]; positivity
  have hTδ : (T : ℝ) < δ := by rw [hTR]; exact (min_le_left ..).trans_lt (by linarith)
  have hTsmall : (T : ℝ) ≤ (1/100 : ℝ)^2 := by rw [hTR]; exact (min_le_right ..).trans (by norm_num)
  have hT1 : T ≤ 1 := NNReal.coe_le_coe.1 (hTsmall.trans (by norm_num))
  let s := t-T/2
  have hs : s ≤ t := tsub_le_self
  have htT : t < s+T := by
    dsimp [s]
    by_cases h : T/2 ≤ t
    · rw [←NNReal.coe_lt_coe,NNReal.coe_add,NNReal.coe_sub h,NNReal.coe_div]
      norm_num
      linarith [show (0 : ℝ) < T from hT]
    · rw [tsub_eq_zero_of_le (le_of_not_ge h),zero_add]
      exact (lt_of_not_ge h).trans (by rw [div_lt_iff₀ (by norm_num : (0 : ℝ≥0) < 2)]; simpa using mul_lt_mul_of_pos_left (by norm_num : (1 : ℝ≥0) < 2) hT)
  let U := RadSew.shiftW W s
  have hUc := RadSew.continuous_shiftW hW s
  have hosc (r : ℝ≥0) (hr : r ≤ T) : |U r-U 0| ≤ 1/100 := by
    have hdist : dist (s+r) s < δ := by
      rw [NNReal.dist_eq,NNReal.coe_add,add_sub_cancel_left,abs_of_nonneg (NNReal.coe_nonneg _)]
      exact (NNReal.coe_le_coe.2 hr).trans_lt hTδ
    have hm : s+r ∈ Icc (0 : ℝ≥0) (t+1) := ⟨zero_le,add_le_add hs (hr.trans hT1)⟩
    have hm' : s ∈ Icc (0 : ℝ≥0) (t+1) := ⟨zero_le,hs.trans (le_add_right le_rfl)⟩
    have hh := hδW (s+r) hm s hm' hdist
    simpa [Real.dist_eq,U,RadSew.shiftW] using hh.le
  have hL := continuousOn_radialCoverTip_short hUc (fun r _ => hgs s r) (hc s).continuousOn
    (κ := 1/100) (by norm_num) (by norm_num) hTsmall hosc
  have hcomp : ContinuousOn (fun r => radialCoverInv W s (radialCoverTip U (r-s))) (Icc s (s+T)) := by
    apply ((radialCoverInv_spec hW (hg s)).1.comp hL (fun r hr =>
      radialCoverTip_im_nonneg hUc (hgs s r))).comp (continuous_id.sub continuous_const).continuousOn
    intro r hr
    exact (tsub_le_iff_right).2 (by simpa [add_comm] using hr.2)
  have hfin : ContinuousOn (radialCoverTip W) (Icc s (s+T)) := by
    apply hcomp.congr
    intro r hr
    have hh := radialCoverTip_add hW (hg s) (hgs s (r-s)) (hg (s+(r-s)))
    rwa [add_tsub_cancel_of_le hr.1] at hh
  apply (hfin t ⟨hs,htT.le⟩).continuousAt
  by_cases hs0 : s = 0
  · rw [hs0,show Icc (0 : ℝ≥0) (0+T) = Iic T by ext x; simp]
    exact Iic_mem_nhds (by simpa [hs0] using htT)
  · have hst : s < t := by
      have h := lt_of_le_of_ne hs (fun he => by
        dsimp [s] at he
        have ht0 : 0 < t := by rw [←he]; exact pos_iff_ne_zero.2 hs0
        exact (tsub_lt_self ht0 (by positivity : (0 : ℝ≥0) < T/2)).ne he)
      exact h
    exact Icc_mem_nhds hst htT

end IGBlueprint.Lib.N23_1
