import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Topology.Order.Compact
import Mathlib.Topology.Instances.NNReal.Lemmas

set_option autoImplicit false
noncomputable section

open Set Filter Topology
open scoped NNReal

namespace IGBlueprint.Lib.N21_1Pair

/-- Between two ordered crossed levels there is a closed subinterval
whose endpoint values are the two levels and whose image stays between
them. The argument is valid for the nonnegative clock. -/
theorem exists_crossing_interval {f : ℝ≥0 → ℝ} {s t : ℝ≥0} (hst : s ≤ t)
    (hf : ContinuousOn f (Icc s t)) {l u : ℝ}
    (hl : f s≤l) (hlu : l≤u) (hu : u≤f t) :
    ∃ a b : ℝ≥0, s≤a ∧ a≤b ∧ b≤t ∧ f a=l ∧ f b=u ∧
      ∀ r∈Icc a b,f r∈Icc l u := by
  let U := Icc s t ∩ f ⁻¹' {u}
  have hU : IsCompact U := isCompact_Icc.of_isClosed_subset (hf.preimage_isClosed_of_isClosed isClosed_Icc isClosed_singleton) inter_subset_left
  have hUne : U.Nonempty := by
    obtain ⟨b,hb,hfb⟩ := intermediate_value_Icc hst hf ⟨hl.trans hlu,hu⟩
    exact ⟨b,hb,hfb⟩
  obtain ⟨b,hb,hbmin⟩ := hU.exists_isMinOn hUne continuous_id.continuousOn
  have hbs : s≤b := hb.1.1
  have hbt : b≤t := hb.1.2
  have hbu : f b=u := hb.2
  have hsub : Icc s b⊆Icc s t := Icc_subset_Icc_right hbt
  let L := Icc s b ∩ f ⁻¹' {l}
  have hL : IsCompact L := isCompact_Icc.of_isClosed_subset ((hf.mono hsub).preimage_isClosed_of_isClosed isClosed_Icc isClosed_singleton) inter_subset_left
  have hLne : L.Nonempty := by
    obtain ⟨a,ha,hfa⟩ := intermediate_value_Icc hbs (hf.mono hsub) ⟨hl,by rw [hbu]; exact hlu⟩
    exact ⟨a,ha,hfa⟩
  obtain ⟨a,ha,hamax⟩ := hL.exists_isMaxOn hLne continuous_id.continuousOn
  have hal : f a=l := ha.2
  refine ⟨a,b,ha.1.1,ha.1.2,hbt,hal,hbu,fun r hr => ?_⟩
  constructor
  · by_contra hn
    have hrlt : f r<l := lt_of_not_ge hn
    have hrb : r≤b := hr.2
    obtain ⟨v,hv,hvl⟩ := intermediate_value_Icc hrb
      (hf.mono (Icc_subset_Icc (ha.1.1.trans hr.1) hbt)) ⟨hrlt.le,by rw [hbu]; exact hlu⟩
    have hvL : v∈L := ⟨⟨ha.1.1.trans (hr.1.trans hv.1),hv.2⟩,hvl⟩
    have hva := hamax hvL
    have hv_eq : v=r := le_antisymm (hva.trans hr.1) hv.1
    exact hrlt.ne (hv_eq ▸ hvl)
  · by_contra hn
    have hru : u<f r := lt_of_not_ge hn
    obtain ⟨v,hv,hvu⟩ := intermediate_value_Icc (ha.1.1.trans hr.1)
      (hf.mono (Icc_subset_Icc_right (hr.2.trans hbt))) ⟨hl.trans hlu,hru.le⟩
    have hvU : v∈U := ⟨⟨hv.1,hv.2.trans (hr.2.trans hbt)⟩,hvu⟩
    have hbv := hbmin hvU
    have hv_eq : v=r := le_antisymm hv.2 (hr.2.trans hbv)
    exact hru.ne (hv_eq ▸ hvu).symm

end IGBlueprint.Lib.N21_1Pair
