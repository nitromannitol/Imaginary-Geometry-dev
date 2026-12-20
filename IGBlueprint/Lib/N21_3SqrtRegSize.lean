import IGBlueprint.Lib.N21_3SqrtReg

set_option autoImplicit false
noncomputable section
open Set Metric
open scoped Real
namespace IGBlueprint.Lib.N21_3

theorem sqrtReg_size {ε : ℝ} (hε : 0<ε) (hε1 : ε≤1) (y : ℝ) : 0≤sqrtReg ε hε y ∧ sqrtReg ε hε y≤2 := by
  have hχ0 : 0≤sqrtBump ε hε y := (sqrtBump ε hε).nonneg
  have hχ1 : sqrtBump ε hε y≤1 := (sqrtBump ε hε).le_one
  refine ⟨mul_nonneg hχ0 (Real.sqrt_nonneg _),?_⟩
  by_cases hy:sqrtBump ε hε y=0
  · simp [sqrtReg,hy]
  · have hm : y∈ball (1:ℝ) (sqrtBump ε hε).rOut := by rw [← (sqrtBump ε hε).support_eq];exact hy
    rw [mem_ball,Real.dist_eq,abs_lt] at hm
    have hle : y+ε≤4 := by change -(1+ε/2)<y-1 ∧ y-1<1+ε/2 at hm;linarith [hm.2]
    have hs : Real.sqrt (y+ε)≤2 := Real.sqrt_le_iff.2 ⟨by norm_num,by norm_num;exact hle⟩
    unfold sqrtReg
    exact (mul_le_mul_of_nonneg_right hχ1 (Real.sqrt_nonneg _)).trans (by simpa using hs)

end IGBlueprint.Lib.N21_3
