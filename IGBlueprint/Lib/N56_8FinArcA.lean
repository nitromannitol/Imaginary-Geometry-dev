import IGBlueprint.Lib.N28_4FinDimC

/-!
# Node 56.8: the dimension event for short windows

`WinEv c d` is `N28_4Fin.DimEv d` for the windows of length at most `c`; the proofs are those of `N28_4FinDimC`.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric MeasureTheory
open scoped NNReal ENNReal Real

namespace IGBlueprint.Lib.N56_8Fin

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N23_1 IGBlueprint.Lib.N23_1Fin IGBlueprint.Lib.N4_7Meas IGBlueprint.Lib.N28_4Fin

/-- The bound in every short window started at time zero, read from rational times. -/
def WinEv (c d : ℝ) : Set Angle :=
  {g | ∀ T : ℚ, 0 < T → (T : ℝ) ≤ c → (∀ r : ℚ, (r : ℝ) ∈ Icc (0 : ℝ) T → |g (rt r) - g 0| ≤ π/9) →
    ∀ m j n : ℕ, ∃ t : Finset (ℕ × ℚ), Small (d + 1/((j : ℝ)+1)) n t ∧
      ∀ r : ℚ, (r : ℝ) ∈ Icc (0 : ℝ) T → ‖N20_1T.tipM (rt r) g‖ ≤ 1 - 1/((m : ℝ)+1) →
        N20_1T.tipM (rt r) g ∈ cover t}

theorem measurableSet_winEv (c d : ℝ) : MeasurableSet (WinEv c d) := by
  refine measurableSet_setOfPred.2 (Measurable.forall fun T => Measurable.imp measurable_const
    (Measurable.imp measurable_const (Measurable.imp ?_ ?_)))
  · refine Measurable.forall fun r => Measurable.imp measurable_const (measurableSet_setOfPred.1 ?_)
    exact measurableSet_le (((measurable_pi_apply (rt r)).sub (measurable_pi_apply 0)).abs) measurable_const
  · refine Measurable.forall fun m => Measurable.forall fun j => Measurable.forall fun n =>
      Measurable.exists fun t => Measurable.and measurable_const (Measurable.forall fun r =>
        Measurable.imp measurable_const (Measurable.imp (measurableSet_setOfPred.1 ?_)
          (measurableSet_setOfPred.1 ?_)))
    · exact measurableSet_le (N20_1T.measurable_tipM _).norm measurable_const
    · exact (N20_1T.measurable_tipM _) (isOpen_cover t).measurableSet

variable {W : Angle} {c d : ℝ}

theorem mem_winEv (hd : 0 ≤ d) (hW : Continuous W) (hgen : ∀ t, diskGenerated W t)
    (htip : Continuous (radialTip W))
    (h : ∀ T : ℝ, 0 < T → T ≤ c → (∀ v ∈ Icc (0 : ℝ) T, |W v.toNNReal - W 0| < π/8) →
      dimH (radialTip W '' {u : ℝ≥0 | (u : ℝ) ≤ T} ∩ D) ≤ ENNReal.ofReal d) : W ∈ WinEv c d := by
  intro T hT hTπ hosc m j n
  have hT' : (0 : ℝ) < T := by exact_mod_cast hT
  have hosc' : ∀ v ∈ Icc (0 : ℝ) T, |W v.toNNReal - W 0| ≤ π/9 := by
    have hc : IsClosed {v : ℝ | |W v.toNNReal - W 0| ≤ π/9} :=
      isClosed_le ((hW.comp continuous_real_toNNReal).sub continuous_const).abs continuous_const
    have hsub : Ioo (0 : ℝ) T ⊆ {v : ℝ | |W v.toNNReal - W 0| ≤ π/9} := by
      intro v hv
      have h1 := Rat.isDenseEmbedding_coe_real.dense.open_subset_closure_inter (isOpen_Ioo (a := (0:ℝ)) (b := T)) hv
      refine hc.closure_subset_iff.2 ?_ h1
      rintro _ ⟨hr,⟨r,rfl⟩⟩
      exact hosc r ⟨hr.1.le,hr.2.le⟩
    intro v hv
    have h2 := hc.closure_subset_iff.2 hsub
    rw [closure_Ioo hT'.ne] at h2
    exact h2 hv
  have hdim := h T hT' hTπ fun v hv => (hosc' v hv).trans_lt (by linarith [Real.pi_pos])
  let A := radialTip W '' {u : ℝ≥0 | (u : ℝ) ≤ T} ∩ closedBall 0 (1 - 1/((m : ℝ)+1))
  have hAc : IsCompact A := by
    refine IsCompact.inter_right ?_ isClosed_closedBall
    refine IsCompact.image ?_ htip
    have : {u : ℝ≥0 | (u : ℝ) ≤ T} = Icc 0 (rt T) := by
      ext u
      simp only [mem_ofPred_eq, mem_Icc, true_and, zero_le, rt]
      rw [← NNReal.coe_le_coe, Real.coe_toNNReal _ hT'.le]
    rw [this]; exact isCompact_Icc
  have hm : (0 : ℝ) < 1/((m : ℝ)+1) := by positivity
  have hj : (0 : ℝ) < 1/((j : ℝ)+1) := by positivity
  have hp : 0 < d + 1/((j : ℝ)+1) := by positivity
  have hAd : dimH A < ((d + 1/((j : ℝ)+1)).toNNReal : ℝ≥0∞) := by
    refine ((dimH_mono (inter_subset_inter_right _ ?_)).trans hdim).trans_lt ?_
    · exact closedBall_subset_ball (by linarith)
    · exact (ENNReal.ofReal_lt_ofReal_iff hp).2 (by linarith)
  have h0 := hausdorffMeasure_of_dimH_lt hAd
  rw [Real.coe_toNNReal _ hp.le] at h0
  obtain ⟨t,ht,hS⟩ := covers_of_hausdorff_zero hAc hp h0 n
  refine ⟨t,hS,fun r hr hn => ht ?_⟩
  rw [N20_1T.tipM_eq hW (hgen _)] at hn ⊢
  refine ⟨mem_image_of_mem _ ?_,mem_closedBall_zero_iff.2 hn⟩
  change ((rt r : ℝ≥0) : ℝ) ≤ T
  rw [rt,Real.coe_toNNReal _ hr.1]; exact hr.2

theorem dim_of_win (hd : 0 ≤ d) (hW : Continuous W) (hgen : ∀ t, diskGenerated W t)
    (htip : Continuous (radialTip W)) (h : W ∈ WinEv c d) {T : ℚ} (hT : 0 < T) (hTπ : (T : ℝ) ≤ c)
    (hosc : ∀ r : ℚ, (r : ℝ) ∈ Icc (0 : ℝ) T → |W (rt r) - W 0| ≤ π/9) :
    dimH (radialTip W '' {u : ℝ≥0 | (u : ℝ) ≤ T} ∩ D) ≤ ENNReal.ofReal d := by
  have hT' : (0 : ℝ) < T := by exact_mod_cast hT
  have hU : radialTip W '' {u : ℝ≥0 | (u : ℝ) ≤ T} ∩ D ⊆
      ⋃ m : ℕ, radialTip W '' {u : ℝ≥0 | (u : ℝ) ≤ T} ∩ ball 0 (1 - 1/((m : ℝ)+1)) := by
    rintro z ⟨hz,hzD⟩
    have h1 : ‖z‖ < 1 := mem_ball_zero_iff.1 hzD
    obtain ⟨m,hm⟩ := exists_nat_one_div_lt (sub_pos.2 h1)
    exact mem_iUnion.2 ⟨m,hz,mem_ball_zero_iff.2 (by linarith)⟩
  refine (dimH_mono hU).trans ?_
  rw [dimH_iUnion]
  refine iSup_le fun m => ?_
  have hj (j : ℕ) : dimH (radialTip W '' {u : ℝ≥0 | (u : ℝ) ≤ T} ∩ ball 0 (1 - 1/((m : ℝ)+1))) ≤
      ENNReal.ofReal (d + 1/((j : ℝ)+1)) := by
    have hp : 0 < d + 1/((j : ℝ)+1) := by positivity
    have h0 : μH[d + 1/((j : ℝ)+1)] (radialTip W '' {u : ℝ≥0 | (u : ℝ) ≤ T} ∩ ball 0 (1 - 1/((m : ℝ)+1))) = 0 := by
      refine hausdorff_zero_of_closure hp fun n => ?_
      obtain ⟨t,hS,ht⟩ := h T hT hTπ hosc m j n
      refine ⟨t,?_,hS⟩
      rintro _ ⟨⟨v,hv,rfl⟩,hz⟩
      rw [_root_.mem_closure_iff]
      intro O hO hvO
      let U : Set ℝ := (fun x : ℝ => radialTip W x.toNNReal) ⁻¹' (O ∩ ball 0 (1 - 1/((m : ℝ)+1)))
      have hUo : IsOpen U := (hO.inter isOpen_ball).preimage (htip.comp continuous_real_toNNReal)
      have hvU : (v : ℝ) ∈ U := by
        change radialTip W (v : ℝ).toNNReal ∈ O ∩ ball 0 (1 - 1/((m : ℝ)+1))
        rw [Real.toNNReal_coe]; exact ⟨hvO,hz⟩
      have hvc : (v : ℝ) ∈ closure (Ioo (0 : ℝ) T) := by
        rw [closure_Ioo hT'.ne]; exact ⟨v.coe_nonneg,hv⟩
      obtain ⟨x,hx⟩ := _root_.mem_closure_iff.1 hvc U hUo hvU
      obtain ⟨r,hr⟩ := (Rat.denseRange_cast (𝕜 := ℝ)).exists_mem_open (hUo.inter isOpen_Ioo) ⟨x,hx⟩
      have ht' := ht r ⟨hr.2.1.le,hr.2.2.le⟩
      rw [N20_1T.tipM_eq hW (hgen _)] at ht'
      exact ⟨radialTip W (rt r),hr.1.1,ht' (mem_ball_zero_iff.1 hr.1.2).le⟩
    exact dimH_le_of_hausdorffMeasure_ne_top (d := (d + 1/((j : ℝ)+1)).toNNReal)
      (by rw [Real.coe_toNNReal _ hp.le, h0]; exact ENNReal.zero_ne_top)
  have hl : Tendsto (fun j : ℕ => ENNReal.ofReal (d + 1/((j : ℝ)+1))) atTop (𝓝 (ENNReal.ofReal d)) := by
    have := ENNReal.tendsto_ofReal ((tendsto_const_nhds (x := d)).add tendsto_one_div_add_atTop_nhds_zero_nat)
    rwa [add_zero] at this
  exact ge_of_tendsto' hl hj

end IGBlueprint.Lib.N56_8Fin
