import IGBlueprint.Lib.N4_6ForwardLimit
import IGBlueprint.Lib.N4_6ForwardStrip

/-! Select a genuine real base interval of the normalized receiving chart
whose forward endpoint lies beyond every observed contact and whose
opposite endpoint stays in the small regular opening access. -/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Complex
open scoped Classical

namespace IGBlueprint.Lib.N4_6BaseChoice

open IGBlueprint IGBlueprint.Lib.N4_6ForwardLimit IGBlueprint.Lib.N4_6RationalWindow
open IGBlueprint.Lib.N4_6ForwardStrip IGBlueprint.Lib.N4_6BankAccess

/-- A compact set of physical contacts inside a bounded open interval
admits a further point before the forward end. -/
theorem exists_forward_bound {K : Set ℂ} (hK : IsCompact K) {l r x : ℝ}
    (hx : x ∈ Ioo l r) (s : Side)
    (hKbase : ∀ z ∈ K, z.im = 0 → z.re ∈ Ioo l r) :
    ∃ y ∈ Ioo l r, s.sign*x < s.sign*y ∧
      ∀ z ∈ K, z.im = 0 → s.sign*z.re < s.sign*y := by
  let J := insert (x : ℂ) (K ∩ {z : ℂ | z.im = 0})
  have hJ : IsCompact J := (hK.inter_right (isClosed_eq continuous_im continuous_const)).insert _
  have hJn : J.Nonempty := ⟨_,mem_insert _ _⟩
  have hbase (z : ℂ) (hz : z ∈ J) : z.re ∈ Ioo l r := by
    rcases hz with rfl | hz
    · simpa using hx
    · exact hKbase z hz.1 hz.2
  cases s with
  | right =>
    obtain ⟨z,hz,hmax⟩ := hJ.exists_isMaxOn hJn continuous_re.continuousOn
    have hzr := (hbase z hz).2
    let y := (z.re+r)/2
    have hy : z.re < y ∧ y < r := by dsimp [y]; constructor <;> linarith
    have hxy : x ≤ z.re := by simpa using isMaxOn_iff.1 hmax (x : ℂ) (mem_insert _ _)
    refine ⟨y,⟨hx.1.trans (hxy.trans_lt hy.1),hy.2⟩,by simpa [Side.sign] using hxy.trans_lt hy.1,?_⟩
    intro w hw hwr
    simpa [Side.sign] using (isMaxOn_iff.1 hmax w (Or.inr ⟨hw,hwr⟩)).trans_lt hy.1
  | left =>
    obtain ⟨z,hz,hmin⟩ := hJ.exists_isMinOn hJn continuous_re.continuousOn
    have hzl := (hbase z hz).1
    let y := (z.re+l)/2
    have hy : l < y ∧ y < z.re := by dsimp [y]; constructor <;> linarith
    have hxy : z.re ≤ x := by simpa using isMinOn_iff.1 hmin (x : ℂ) (mem_insert _ _)
    refine ⟨y,⟨hy.1,(hy.2.trans_le hxy).trans hx.2⟩,by simpa [Side.sign] using hy.2.trans_le hxy,?_⟩
    intro w hw hwr
    simpa [Side.sign] using hy.2.trans_le (isMinOn_iff.1 hmin w (Or.inr ⟨hw,hwr⟩))

/-- In the rightward case the regular opening neighborhood joins the full
forward interval without leaving a gap in the normalized real base. -/
theorem right_base_interval {f : ℝ → ℝ} {x b : ℝ} (hxb : x < b)
    (hc : ContinuousOn f (Ioo x b)) (hm : StrictMonoOn f (Ioo x b))
    (hl : Tendsto f (𝓝[Ioo x b] x) (𝓝 0)) {δ : ℝ} (hδ : 0 < δ)
    {P : ℝ → Prop} (hopen : ∀ z ∈ Ioo (-δ) δ, P z)
    (hforward : ∀ y ∈ Ioo x b, P (f y)) {y : ℝ} (hy : y ∈ Ioo x b) :
    (-δ < (0 : ℝ) ∧ 0 < f y) ∧
      (∀ z ∈ Ioo (-δ) (f y), P z) ∧
      (∀ z ∈ Ioo x y, f z ∈ Ioo (-δ) (f y)) := by
  obtain ⟨hpos,hrange⟩ := right_forward_range hxb hc hm hl
  refine ⟨⟨neg_lt_zero.2 hδ,hpos y hy⟩,?_,?_⟩
  · intro z hz
    by_cases hz0 : 0 < z
    · obtain ⟨z',hz',rfl⟩ := hrange y hy ⟨hz0,hz.2⟩
      exact hforward _ (Ioo_subset_Ioo_right hy.2.le hz')
    · exact hopen z ⟨hz.1,(not_lt.1 hz0).trans_lt hδ⟩
  · intro z hz
    have hz' := Ioo_subset_Ioo_right hy.2.le hz
    exact ⟨(neg_lt_zero.2 hδ).trans (hpos z hz'),hm hz' hy hz.2⟩

/-- The leftward case is the corresponding interval from a forward value
to a short opposite opening flank. -/
theorem left_base_interval {f : ℝ → ℝ} {b x : ℝ} (hbx : b < x)
    (hc : ContinuousOn f (Ioo b x)) (hm : StrictMonoOn f (Ioo b x))
    (hl : Tendsto f (𝓝[Ioo b x] x) (𝓝 0)) {δ : ℝ} (hδ : 0 < δ)
    {P : ℝ → Prop} (hopen : ∀ z ∈ Ioo (-δ) δ, P z)
    (hforward : ∀ y ∈ Ioo b x, P (f y)) {y : ℝ} (hy : y ∈ Ioo b x) :
    (f y < (0 : ℝ) ∧ 0 < δ) ∧
      (∀ z ∈ Ioo (f y) δ, P z) ∧
      (∀ z ∈ Ioo y x, f z ∈ Ioo (f y) δ) := by
  obtain ⟨hneg,hrange⟩ := left_forward_range hbx hc hm hl
  refine ⟨⟨hneg y hy,hδ⟩,?_,?_⟩
  · intro z hz
    by_cases hz0 : z < 0
    · obtain ⟨z',hz',rfl⟩ := hrange y hy ⟨hz.1,hz0⟩
      exact hforward _ (Ioo_subset_Ioo_left hy.1.le hz')
    · exact hopen z ⟨(neg_lt_zero.2 hδ).trans_le (not_lt.1 hz0),hz.2⟩
  · intro z hz
    have hz' := Ioo_subset_Ioo_left hy.1.le hz
    exact ⟨hm hy hz' hz.1,(hneg _ hz').trans hδ⟩

end IGBlueprint.Lib.N4_6BaseChoice
