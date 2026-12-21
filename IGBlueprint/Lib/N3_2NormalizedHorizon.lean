import IGBlueprint.Lib.N3_2NormalizedObservation

set_option autoImplicit false
noncomputable section
open Set Filter Topology MeasureTheory
open scoped NNReal ENNReal
namespace IGBlueprint.Lib.N3_2
open scoped Classical
open InteractingSLE.Zhan.Retarget

/-- Actual stopped normalized capacity, read as the supremum of
strictly earlier rational sample capacities. The endpoint is
recovered by continuity, without any terminal hull assumption. -/
def sampledCapacityHorizon (C : ℝ≥0→ℝ≥0∞) (S : ℝ≥0) : ℝ≥0∞ :=
  ⨆ q : ℚ,if 0≤(q:ℝ) ∧ (q:ℝ).toNNReal<S then C (q:ℝ).toNNReal else 0

theorem measurable_sampledCapacityHorizon {Ω : Type} [MeasurableSpace Ω]
    {C : Ω→ℝ≥0→ℝ≥0∞} {S : Ω→ℝ≥0}
    (hC : ∀ t,Measurable (fun ω=>C ω t)) (hS : Measurable S) :
    Measurable (fun ω=>sampledCapacityHorizon (C ω) (S ω)) := by
  unfold sampledCapacityHorizon
  apply Measurable.iSup
  intro q
  by_cases hq : 0≤(q:ℝ)
  · simp only [hq,true_and]
    exact Measurable.ite (measurableSet_lt measurable_const hS) (hC _) measurable_const
  · simp [hq,measurable_const]

theorem sampledCapacityHorizon_eq {v : ℝ→ℝ} {S : ℝ≥0} (hv : IsRate v S)
    {C : ℝ≥0→ℝ≥0∞} (hC : ∀ t<S,C t=ENNReal.ofReal (2*clk v t)) :
    sampledCapacityHorizon C S=ENNReal.ofReal (2*clk v S) := by
  unfold sampledCapacityHorizon
  apply le_antisymm
  · apply iSup_le
    intro q
    split_ifs with hh
    · rw [hC _ hh.2]
      have hi : ((q:ℝ).toNNReal:ℝ)∈Icc 0 S := ⟨(q:ℝ).toNNReal.coe_nonneg,NNReal.coe_le_coe.2 hh.2.le⟩
      have he := (hv.clk_le_clk hi ⟨S.coe_nonneg,le_rfl⟩).2 hi.2
      exact ENNReal.ofReal_le_ofReal (by linarith)
    · exact bot_le
  · apply le_of_not_gt
    intro hn
    have hR : ∀ u : ℝ≥0,(u:ℝ)<clk v S→ENNReal.ofReal (2*u)≤
        ⨆ q : ℚ,if 0≤(q:ℝ) ∧ (q:ℝ).toNNReal<S then C (q:ℝ).toNNReal else 0 := by
      intro u hu
      obtain ⟨q,hq,hqS,hqlt⟩ := (normalizedReadLive_iff hv hC).2 hu
      exact hqlt.le.trans (le_iSup_of_le q (by simp [hq,hqS]))
    have hC0 := hv.clk_nonneg ⟨S.coe_nonneg,le_rfl⟩
    have hfin : (⨆ q : ℚ,if 0≤(q:ℝ) ∧ (q:ℝ).toNNReal<S then C (q:ℝ).toNNReal else 0)≠⊤ :=
      ne_top_of_lt (hn.trans_le le_top)
    let R := (⨆ q : ℚ,if 0≤(q:ℝ) ∧ (q:ℝ).toNNReal<S then C (q:ℝ).toNNReal else 0).toReal
    have hRlt : R<2*clk v S := by
      have hh := ENNReal.toReal_strictMonoOn
        (show _∈Iio (⊤:ℝ≥0∞) from lt_top_iff_ne_top.2 hfin)
        (show ENNReal.ofReal (2*clk v S)∈Iio (⊤:ℝ≥0∞) from ENNReal.ofReal_lt_top) hn
      simpa [R,ENNReal.toReal_ofReal (by positivity : 0≤2*clk v S)] using hh
    let u := ((R+2*clk v S)/4).toNNReal
    have hR0 : 0≤R := ENNReal.toReal_nonneg
    have hu : (u:ℝ)=(R+2*clk v S)/4 := Real.coe_toNNReal _ (by positivity)
    have he := hR u (by rw [hu];linarith)
    have hle := ENNReal.toReal_mono hfin he
    rw [ENNReal.toReal_ofReal (by positivity),hu] at hle
    dsimp [R] at *
    linarith

end IGBlueprint.Lib.N3_2
