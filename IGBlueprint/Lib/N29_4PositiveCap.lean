import IGBlueprint.Lib.N29_4Hull

set_option autoImplicit false
noncomputable section

open Set Filter Topology Complex Metric
open scoped NNReal

namespace IGBlueprint.Lib.N29_4
open IGBlueprint InteractingSLE

/-- Density of interior visits gives strictly positive half-capacity at
every strictly positive original-clock cut. -/
theorem cap_pos_of_time_pos {a : HalfPath} (ha : a.valid) {t : ℝ≥0} (ht : 0 < t) :
    0 < a.cap t := by
  obtain ⟨s,hs,hsH⟩ := ha.2.2.2.2.inter_open_nonempty (Ioo 0 t) isOpen_Ioo (nonempty_Ioo.2 ht)
  have hmem : a.η s ∈ fillH (a.track t) :=
    mem_fillH_of_mem_closure hsH (subset_closure ⟨s,⟨hs.1.le,hs.2.le⟩,rfl⟩)
  have hcap : (HPHull.hcap ⟨fillH (a.track t),prefix_hull ha t⟩ : ℝ) = 2*(a.cap t : ℝ) :=
    (N29_3.two_mul_eq_hcap ha.1 ((n29_3 a ha).1 t) (prefix_hull ha t)).symm
  by_contra! h
  have he : a.cap t = 0 := le_antisymm h zero_le
  rw [he,NNReal.coe_zero,mul_zero] at hcap
  have hK := (HPHull.hcap_eq_zero_iff ⟨fillH (a.track t),prefix_hull ha t⟩).1 hcap
  change fillH (a.track t) = ∅ at hK
  rw [hK] at hmem
  exact hmem

end IGBlueprint.Lib.N29_4
