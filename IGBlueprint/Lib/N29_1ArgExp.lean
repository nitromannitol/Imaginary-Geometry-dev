import IGBlueprint.Geometry

set_option autoImplicit false
namespace IGBlueprint.Lib.N29_1
open IGBlueprint

theorem argOf_exp_im (z : ℂ) : ArgOf z.im (Complex.exp z) := by
  refine ⟨Complex.exp_ne_zero _, ?_⟩
  rw [Complex.norm_exp, cis, Complex.exp_mul_I, Complex.ofReal_exp]
  exact Complex.exp_eq_exp_re_mul_sin_add_cos z

end IGBlueprint.Lib.N29_1
