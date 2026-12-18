import IGBlueprint.Lib.N4_6RegularBase
import IGBlueprint.Lib.N4_6ForwardLimit

/-! The compact forward observations fit in a common normalized real
interval on which both launches are regular and their nonzero marks are
absent. There is an interior forward point at which the turns calibrate. -/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Complex

namespace IGBlueprint.Lib.N4_6CommonBase

open IGBlueprint IGBlueprint.Lib.N4_6BaseChoice

/-- A real interval covers all forward points visited by a compact
physical trace, while retaining an actual forward calibration point. -/
theorem exists_common_base {K : Set ℂ} (hK : IsCompact K) {l r x : ℝ}
    (hx : x ∈ Ioo l r) (s : Side)
    (hbase : ∀ z ∈ K, z.im = 0 → z.re ∈ Ioo l r)
    {f : ℝ → ℝ} {J : Set ℝ} (hJ : J = Ioo l r ∩ {y | s.sign*x < s.sign*y})
    (hc : ContinuousOn f J) (hm : StrictMonoOn f J)
    (hlim : Tendsto f (𝓝[J] x) (𝓝 0))
    {R : ℝ → Prop} {δ : ℝ} (hδ : 0 < δ)
    (hopen : ∀ z ∈ Ioo (-δ) δ, R z) (hforward : ∀ y ∈ J, R (f y)) :
    ∃ l' r' : ℝ, l' < 0 ∧ 0 < r' ∧ (∀ z ∈ Ioo l' r', R z) ∧
      (∀ y ∈ J, (y : ℂ) ∈ K → f y ∈ Ioo l' r') ∧
      ∃ y ∈ J, f y ∈ Ioo l' r' := by
  obtain ⟨y,hy,hyx,hyK⟩ := exists_forward_bound hK hx s hbase
  cases s with
  | right =>
    have hJ' : J = Ioo x r := by
      rw [hJ]
      ext z
      simp only [mem_inter_iff,mem_Ioo,mem_setOf_eq,Side.sign,one_mul]
      exact ⟨fun h => ⟨h.2,h.1.2⟩,fun h => ⟨⟨hx.1.trans h.1,h.2⟩,h.1⟩⟩
    rw [hJ'] at hc hm hlim hforward ⊢
    have hxy : x < y := by simpa [Side.sign] using hyx
    obtain ⟨hlr,hreg,hcover⟩ := right_base_interval hx.2 hc hm hlim hδ hopen hforward ⟨hxy,hy.2⟩
    refine ⟨-δ,f y,hlr.1,hlr.2,hreg,?_,?_⟩
    · intro z hz hzK
      have hzy : z < y := by simpa [Side.sign] using hyK (z : ℂ) hzK (by simp)
      exact hcover z ⟨hz.1,hzy⟩
    · obtain ⟨z,hz⟩ := exists_between hxy
      exact ⟨z,⟨hz.1,hz.2.trans hy.2⟩,hcover z hz⟩
  | left =>
    have hJ' : J = Ioo l x := by
      rw [hJ]
      ext z
      simp only [mem_inter_iff,mem_Ioo,mem_setOf_eq,Side.sign,neg_one_mul,neg_lt_neg_iff]
      exact ⟨fun h => ⟨h.1.1,h.2⟩,fun h => ⟨⟨h.1,h.2.trans hx.2⟩,h.2⟩⟩
    rw [hJ'] at hc hm hlim hforward ⊢
    have hyx' : y < x := by simpa [Side.sign] using hyx
    obtain ⟨hlr,hreg,hcover⟩ := left_base_interval hx.1 hc hm hlim hδ hopen hforward ⟨hy.1,hyx'⟩
    refine ⟨f y,δ,hlr.1,hlr.2,hreg,?_,?_⟩
    · intro z hz hzK
      have hyz : y < z := by simpa [Side.sign] using hyK (z : ℂ) hzK (by simp)
      exact hcover z ⟨hyz,hz.2⟩
    · obtain ⟨z,hz⟩ := exists_between hyx'
      exact ⟨z,⟨hy.1.trans hz.1,hz.2⟩,hcover z hz⟩

end IGBlueprint.Lib.N4_6CommonBase
