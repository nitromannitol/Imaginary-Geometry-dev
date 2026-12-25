import IGBlueprint.CommonGate

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N27_5

theorem first_compare {a b : Passage} {r T u v s : ℝ}
    (ht : T ∈ a.I) (hs : s ∈ Icc r T) (hu : u ≤ v) (he : a.pos s = b.pos v)
    (ca : ContinuousOn a.pos (Icc r T)) (cb : ContinuousOn b.pos (Icc u v))
    (ha : ∀ x ∈ Ioo r T, a.isolatedIn (a.I ∩ Iic T) x)
    (hb : ∀ y ∈ Icc u v, b.fresh y)
    (hc : Disjoint (b.pos '' (b.I ∩ Iio u)) (a.pos '' (a.I ∩ Iic T)))
    (hd : Disjoint (b.pos '' Icc u v) (a.pos '' (a.I ∩ Iic r)))
    (hr : a.pos r ∉ b.pos '' Icc u v) (hend : a.pos T ∉ b.pos '' Icc u v) :
    ∃ x ∈ Ioo r T, ∃ y ∈ Icc u v, a.firstAt b T x y := by
  have hA : IsCompact (a.pos '' Icc r T) := isCompact_Icc.image_of_continuousOn ca
  have hD : IsCompact (Icc u v ∩ b.pos ⁻¹' (a.pos '' Icc r T)) :=
    isCompact_Icc.of_isClosed_subset
      (cb.preimage_isClosed_of_isClosed isClosed_Icc hA.isClosed) inter_subset_left
  have hv : v ∈ Icc u v ∩ b.pos ⁻¹' (a.pos '' Icc r T) := ⟨⟨hu, le_rfl⟩, s, hs, he⟩
  obtain ⟨y, hy, hmin⟩ := hD.exists_isMinOn ⟨v, hv⟩ (continuousOn_id (s := _))
  obtain ⟨x, hx, hxy⟩ := hy.2
  have hxr : x ≠ r := fun h => hr ⟨y, hy.1, by rw [← hxy, h]⟩
  have hxT : x ≠ T := fun h => hend ⟨y, hy.1, by rw [← hxy, h]⟩
  have hx' : x ∈ Ioo r T := ⟨lt_of_le_of_ne hx.1 hxr.symm, lt_of_le_of_ne hx.2 hxT⟩
  refine ⟨x, hx', y, hy.1, ht, hx'.2, ha x hx', hb y hy.1, hxy, ?_⟩
  rw [Set.disjoint_left]
  rintro w ⟨j, ⟨hjI, hjy⟩, hjw⟩ ⟨i, ⟨hiI, hiT⟩, hiw⟩
  have hjy' : j < y := hjy
  have hiT' : i ≤ T := hiT
  by_cases hju : j < u
  · exact Set.disjoint_left.1 hc ⟨j, ⟨hjI, hju⟩, hjw⟩ ⟨i, ⟨hiI, hiT⟩, hiw⟩
  have hj : j ∈ Icc u v := ⟨not_lt.1 hju, hjy'.le.trans hy.1.2⟩
  by_cases hir : i ≤ r
  · exact Set.disjoint_left.1 hd ⟨j, hj, hjw⟩ ⟨i, ⟨hiI, hir⟩, hiw⟩
  have hjD : j ∈ Icc u v ∩ b.pos ⁻¹' (a.pos '' Icc r T) :=
    ⟨hj, i, ⟨(not_le.1 hir).le, hiT'⟩, hiw.trans hjw.symm⟩
  exact absurd (show y ≤ j from hmin hjD) (not_le.2 hjy')
