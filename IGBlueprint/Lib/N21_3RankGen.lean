import IGBlueprint.Lib.SemimartBrA

set_option autoImplicit false
noncomputable section
open scoped Classical
namespace IGBlueprint.Lib.N21_3
open Semimart

theorem itoGen_rank_one {ι : Type} [Fintype ι] [DecidableEq ι]
    (F : (ι → ℝ) → ℝ) (x b v : ι → ℝ) :
    itoGen F x b (fun i j=>v i*v j)=fderiv ℝ F x b+(1/2)*fderiv ℝ (fderiv ℝ F) x v v := by
  rw [itoGen,bilin_apply_eq_sum]
  rfl

theorem brGen_rank_one {ι : Type} [Fintype ι] [DecidableEq ι]
    (F G : (ι → ℝ) → ℝ) (x v : ι → ℝ) :
    brGen F G x (fun i j=>v i*v j)=fderiv ℝ F x v*fderiv ℝ G x v := by
  rw [brGen,clm_apply_eq_sum (fderiv ℝ F x),clm_apply_eq_sum (fderiv ℝ G x),Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro i hi
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j hj
  unfold D1
  ring

end IGBlueprint.Lib.N21_3
