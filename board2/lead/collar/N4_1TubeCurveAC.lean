import IGBlueprint.Lib.N4_1ChartOpenTube
import IGBlueprint.Lib.N4_1ChartTubeControl
import IGBlueprint.Lib.N4_1TubeCell
import IGBlueprint.Lib.N4_1LocalCurveAC

/-! Transport an absolutely continuous moving real point along the
actual protected chart region. A common compact neighborhood of
its graph yields the uniform short-cell estimates. -/
set_option autoImplicit false
noncomputable section
open Set Filter Topology MeasureTheory
open scoped NNReal
namespace IGBlueprint.Lib.N4_1

set_option maxHeartbeats 500000 in
theorem chart_curve_ac {T : ℝ≥0} {x : ℝ → ℝ} (hx : AbsolutelyContinuousOnInterval x 0 T)
    {f d h j : ℝ≥0 → ℝ → ℝ} {V : ℝ≥0 × ℝ → ℝ} {O : Set (ℝ≥0 × ℝ)}
    (hO : RealChartRegion T f d h j V O)
    (hgraph : ∀ t∈Icc 0 T, (t,x t)∈O) :
    AbsolutelyContinuousOnInterval (fun t : ℝ => f t.toNNReal (x t)) 0 T := by
  have hxc : ContinuousOn x (Icc 0 (T:ℝ)) := by
    simpa only [uIcc_of_le T.coe_nonneg] using hx.continuousOn
  have hX : ContinuousOn (fun t : ℝ≥0 => x t) (Icc 0 T) :=
    hxc.comp NNReal.continuous_coe.continuousOn (fun t ht => ⟨t.coe_nonneg,NNReal.coe_le_coe.2 ht.2⟩)
  obtain ⟨P,hP,hPO,hPgraph,δ,hδ,hcell⟩ := exists_compact_chart_tube hO.opened hX hgraph
  have hFc := hO.value.mono hPO
  have hDc := hO.first.mono hPO
  have hVc := hO.velocity.mono hPO
  obtain ⟨B,hB⟩ := hP.exists_bound_of_continuousOn hFc
  obtain ⟨D,hD⟩ := hP.exists_bound_of_continuousOn hDc
  obtain ⟨R,hR⟩ := hP.exists_bound_of_continuousOn hVc
  let K := max 0 (max D R)
  have hK : 0≤K := le_max_left _ _
  have hDK : D≤K := (le_max_left _ _).trans (le_max_right _ _)
  have hRK : R≤K := (le_max_right _ _).trans (le_max_right _ _)
  refine ac_of_short_cell_bound (K := K) (B := max B 0) T.coe_nonneg hx hK (le_max_right _ _) hδ ?_ ?_
  · intro t ht
    have ht' : t.toNNReal∈Icc 0 T := ⟨bot_le,Real.toNNReal_le_iff_le_coe.2 ht.2⟩
    have hp := hPgraph t.toNNReal ht'
    rw [Real.coe_toNNReal _ ht.1] at hp
    exact (by simpa only [Real.norm_eq_abs] using (hB _ hp).trans (le_max_left _ _))
  · intro u v hu hv huv hδ'
    let a := u.toNNReal
    let b := v.toNNReal
    have ha : (a:ℝ)=u := Real.coe_toNNReal _ hu.1
    have hb : (b:ℝ)=v := Real.coe_toNNReal _ hv.1
    have hab : a≤b := Real.toNNReal_le_toNNReal huv
    have hbT : b≤T := Real.toNNReal_le_iff_le_coe.2 hv.2
    have hδ'' : (b:ℝ)-a≤δ := by rwa [ha,hb]
    have hcell' := hcell a b hab hbT hδ''
    have hsp : |f a (x v)-f a (x u)|≤K*|x v-x u| := by
      apply abs_diff_slope (d := d a)
      · intro z hz
        exact (hO.spatial _ (hPO (hcell' a ⟨le_rfl,hab⟩ z (by simpa only [ha,hb] using hz)))).1
      · intro z hz
        exact (by simpa only [Real.norm_eq_abs] using (hD _ (hcell' a ⟨le_rfl,hab⟩ z (by simpa only [ha,hb] using hz))).trans hDK)
    have hcellV (t : ℝ≥0) (ht : t∈Icc a b) : (t,x v)∈P :=
      hcell' t ht _ (by rw [hb];exact right_mem_uIcc)
    obtain ⟨hi,he⟩ := tube_temporal_step hFc hVc hab hcellV (fun r hr => hO.temporal r
      ((NNReal.coe_nonneg a).trans_lt hr.1) (hr.2.trans_le (NNReal.coe_le_coe.2 hbT)) _
      (hPO (hcellV r.toNNReal (by
        rw [mem_Icc,← NNReal.coe_le_coe,← NNReal.coe_le_coe,Real.coe_toNNReal _ ((NNReal.coe_nonneg a).trans hr.1.le)]
        exact ⟨hr.1.le,hr.2.le⟩))))
    have htime : |f b (x v)-f a (x v)|≤K*(v-u) := by
      rw [he,← Real.norm_eq_abs,← hb,← ha,← abs_of_nonneg (sub_nonneg.2 (NNReal.coe_le_coe.2 hab))]
      apply intervalIntegral.norm_integral_le_of_norm_le_const
      intro r hr
      rw [uIoc_of_le (NNReal.coe_le_coe.2 hab)] at hr
      have ht : r.toNNReal∈Icc a b := by
        rw [mem_Icc,← NNReal.coe_le_coe,← NNReal.coe_le_coe,Real.coe_toNNReal _ ((NNReal.coe_nonneg a).trans hr.1.le)]
        exact ⟨hr.1.le,hr.2⟩
      rw [hb]
      exact (hR _ (hcellV _ ht)).trans hRK
    have heq : f b (x v)-f a (x u)=(f b (x v)-f a (x v))+(f a (x v)-f a (x u)) := by ring
    rw [← show a=u.toNNReal from rfl,← show b=v.toNNReal from rfl,heq,mul_add]
    exact (abs_add_le _ _).trans (add_le_add htime hsp)

end IGBlueprint.Lib.N4_1

#print axioms IGBlueprint.Lib.N4_1.chart_curve_ac
