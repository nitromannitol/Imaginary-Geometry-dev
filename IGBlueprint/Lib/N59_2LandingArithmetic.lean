import IGBlueprint.Geometry

set_option autoImplicit false
noncomputable section
open Set
namespace IGBlueprint.Lib.N59_2

/-- At a nonzero endpoint, the genuine outgoing side points outside the
interval spanned by the launch and landing. -/
theorem landing_side_real_interval {x t : ℝ} (hx : x≠0) (ht : t∈Ioo 0 |x|) (s : Side) :
    (x∈s.ray → x+s.sign*t∈Iio (min 0 x)∪Ioi (max 0 x)) ∧
    (x∉s.ray → x+s.sign*t∈Ioo (min 0 x) (max 0 x)) := by
  rcases lt_or_gt_of_ne hx with hx|hx
  · simp only [min_eq_right hx.le,max_eq_left hx.le,abs_of_neg hx] at ht ⊢
    cases s <;> simp only [Side.ray,Side.sign,mem_setOf_eq,neg_one_mul,one_mul,mem_union,mem_Iio,mem_Ioi,mem_Ioo] <;> constructor <;> intro h <;> first | (left; linarith [ht.1,ht.2]) | (right; linarith [ht.1,ht.2]) | (constructor <;> linarith [ht.1,ht.2]) | linarith
  · simp only [min_eq_left hx.le,max_eq_right hx.le,abs_of_pos hx] at ht ⊢
    cases s <;> simp only [Side.ray,Side.sign,mem_setOf_eq,neg_one_mul,one_mul,mem_union,mem_Iio,mem_Ioi,mem_Ioo] <;> constructor <;> intro h <;> first | (left; linarith [ht.1,ht.2]) | (right; linarith [ht.1,ht.2]) | (constructor <;> linarith [ht.1,ht.2]) | linarith

end IGBlueprint.Lib.N59_2
