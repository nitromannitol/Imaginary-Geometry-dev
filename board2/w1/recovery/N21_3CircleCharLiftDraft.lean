import IGBlueprint.Lib.N21_3CenterBr
import IGBlueprint.Lib.N21_3Global

set_option autoImplicit false
noncomputable section
open Set Filter Topology MeasureTheory Complex
open scoped NNReal ENNReal Real Classical
namespace IGBlueprint.Lib.N21_3
open IGBlueprint IGBlueprint.Lib

theorem charGaussian_circle_lift {r l u w v : ℝ} (h : (l:AddCircle r)=(u:AddCircle r))
    (hw : ∃ k : ℤ,r*w=2*π*(k:ℝ)) :
    charGaussian (w*u) v=charGaussian (w*l) v := by
  have hz : ((u-l:ℝ):AddCircle r)=0 := by rw [AddCircle.coe_sub,← h,sub_self]
  obtain ⟨n,hn⟩ := (AddCircle.coe_eq_zero_iff r).1 hz
  obtain ⟨k,hk⟩ := hw
  have he : w*u=w*l+2*π*((n*k:ℤ):ℝ) := by
    rw [zsmul_eq_mul] at hn
    push_cast
    calc w*u = w*l + (n:ℝ)*(r*w) := by nlinarith [congrArg (w*·) hn]
         _ = _ := by rw [hk];ring
  rw [he,charGaussian_add_period]

end IGBlueprint.Lib.N21_3
