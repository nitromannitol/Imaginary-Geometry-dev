import IGBlueprint.Lib.N29_4OrdinaryEvolution

set_option autoImplicit false
noncomputable section
open Set Filter Topology MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal Classical

namespace IGBlueprint.Lib.N29_4
open IGBlueprint InteractingSLE InteractingSLE.Sec2

/-- Removing the two zero-weight support-end coordinates preserves the
local integrated path equations and the full-group threshold. -/
theorem remove_zero_ends {q : ℝ} {w : Word} {W B : ℝ≥0 → ℝ}
    {VL : Fin (w.left.length+1) → ℝ≥0 → ℝ} {VR : Fin (w.right.length+1) → ℝ≥0 → ℝ}
    {C : ℝ≥0∞} (h : IsSLEPathUpTo q (augX w .left) (augX w .right)
      (augRho w .left 0) (augRho w .right 0) W VL VR B C) :
    IsSLEPathUpTo q w.xL w.xR w.ρL w.ρR W (fun i => VL i.succ) (fun j => VR j.succ) B C := by
  refine ⟨h.w_zero,fun i => h.vL_zero i.succ,fun j => h.vR_zero j.succ,h.continuousOn_w,
    fun i => h.continuousOn_vL i.succ,fun j => h.continuousOn_vR j.succ,
    fun ht i j hij => h.antitone_vL ht (Fin.succ_le_succ_iff.mpr hij),
    fun ht i => h.vL_le_w ht i.succ,fun ht j => h.w_le_vR ht j.succ,
    fun ht i j hij => h.monotone_vR ht (Fin.succ_le_succ_iff.mpr hij),
    fun ht i => h.integrable_gapL ht i.succ,fun ht j => h.integrable_gapR ht j.succ,
    fun ht => ?_,fun ht i => h.vL_eq ht i.succ,fun ht j => h.vR_eq ht j.succ,
    fun i => h.volume_collisionL i.succ,fun j => h.volume_collisionR j.succ,fun ht => ?_⟩
  · have hh := h.w_eq ht
    rw [Fin.sum_univ_succ,Fin.sum_univ_succ] at hh
    simp only [augRho,Fin.cases_zero,Fin.cases_succ,mul_zero,zero_div,intervalIntegral.integral_zero,zero_add] at hh
    exact hh
  · have hh := h.not_threshold ht
    unfold ForceWord.ThresholdCondition at hh ⊢
    rw [Finset.sum_filter,Finset.sum_filter] at hh ⊢
    rw [Fin.sum_univ_succ,Fin.sum_univ_succ] at hh
    simp only [augRho,Fin.cases_zero,Fin.cases_succ,mul_zero,ite_self,zero_add] at hh
    exact hh

/-- Good restart words remain good when the two weight-zero end marks
are deleted. -/
theorem goodWord_remove_zero_ends {w : Word} {l : Fin (w.left.length+1) → ℝ}
    {r : Fin (w.right.length+1) → ℝ}
    (h : Assembly2.GoodWord (augRho w .left 0) (augRho w .right 0) (l,r)) :
    Assembly2.GoodWord w.ρL w.ρR (fun i => l i.succ,fun j => r j.succ) := by
  refine ⟨fun i j => h.1 i.succ j.succ,⟨fun i j hij => h.2.1.1 (Fin.succ_le_succ_iff.mpr hij),
    fun i => h.2.1.2.1 i.succ,fun i j hij => h.2.1.2.2.1 (Fin.succ_le_succ_iff.mpr hij),
    fun j => h.2.1.2.2.2 j.succ⟩,?_⟩
  have hh := h.2.2
  unfold ForceWord.ThresholdCondition at hh ⊢
  rw [Finset.sum_filter,Finset.sum_filter] at hh ⊢
  rw [Fin.sum_univ_succ,Fin.sum_univ_succ] at hh
  simp only [augRho,Fin.cases_zero,Fin.cases_succ,mul_zero,ite_self,zero_add] at hh
  exact hh

end IGBlueprint.Lib.N29_4
