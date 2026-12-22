import IGBlueprint.GateLines

/-!
# Node 27.4: one-sided limits of a clock

An increasing continuous clock carries the left neighbourhoods of an interior time exactly onto the
left neighbourhoods of its value, and the right ones into the right ones.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Metric Complex
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N27_4

open IGBlueprint IGBlueprint.Lib InteractingSLE


theorem clock_side {τ : ℝ → ℝ} {s : ℝ} (hs : s ∈ Ioo (0 : ℝ) 1)
    (hc : ContinuousOn τ (Ico 0 1)) (hm : StrictMonoOn τ (Ico 0 1)) :
    ContinuousAt τ s ∧ Filter.map τ (𝓝[<] s) = 𝓝[<] (τ s) ∧
      Tendsto τ (𝓝[>] s) (𝓝[>] (τ s)) := by
  have hI : Ico (0 : ℝ) 1 ∈ 𝓝 s := Ico_mem_nhds hs.1 hs.2
  have hsI : s ∈ Ico (0 : ℝ) 1 := ⟨hs.1.le, hs.2⟩
  have hca : ContinuousAt τ s := hc.continuousAt hI
  have hl : Tendsto τ (𝓝[<] s) (𝓝[<] (τ s)) := by
    refine tendsto_nhdsWithin_iff.2 ⟨hca.tendsto.mono_left nhdsWithin_le_nhds, ?_⟩
    filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds hI] with u hu huI
    exact hm huI hsI hu
  have hr : Tendsto τ (𝓝[>] s) (𝓝[>] (τ s)) := by
    refine tendsto_nhdsWithin_iff.2 ⟨hca.tendsto.mono_left nhdsWithin_le_nhds, ?_⟩
    filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds hI] with u hu huI
    exact hm hsI huI hu
  refine ⟨hca, le_antisymm hl fun A hA => ?_, hr⟩
  obtain ⟨l, hls, hlA⟩ := mem_nhdsLT_iff_exists_Ioo_subset.1 (Filter.mem_map.1 hA)
  obtain ⟨c, hc1, hc2⟩ := exists_between (max_lt hls hs.1)
  have hc0 : 0 ≤ c := (le_max_right _ _).trans hc1.le
  have hcI : c ∈ Ico (0 : ℝ) 1 := ⟨hc0, hc2.trans hs.2⟩
  refine mem_nhdsLT_iff_exists_Ioo_subset.2 ⟨τ c, hm hcI hsI hc2, ?_⟩
  rintro v ⟨hv1, hv2⟩
  obtain ⟨u, hu, rfl⟩ := intermediate_value_Icc hc2.le
    (hc.mono fun x hx => ⟨hc0.trans hx.1, hx.2.trans_lt hs.2⟩) ⟨hv1.le, hv2.le⟩
  have hus : u < s := lt_of_le_of_ne hu.2 fun h => by
    rw [h] at hv2
    exact lt_irrefl _ hv2
  exact hlA ⟨((le_max_left _ _).trans_lt hc1).trans_le hu.1, hus⟩

end IGBlueprint.Lib.N27_4
