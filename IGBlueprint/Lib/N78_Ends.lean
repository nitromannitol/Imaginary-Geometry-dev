import IGBlueprint.Lib.N77_5RayOuter
import IGBlueprint.Lib.N75_0FinTime
import IGBlueprint.Lib.N15_1Simple

/-! Node 78.1: deep end stubs of a path are ordered in time (`ends_ae`). The outer stub at level
`t ≤ -2` starts at modulus at least `exp (-t) / 4`; the initial stub at level `-1` stays within
modulus `4 exp (-1)`, which is smaller. -/

set_option autoImplicit false
noncomputable section

open Set

namespace IGBlueprint.Lib.N78_Ends
open IGBlueprint IGBlueprint.Lib

/-- The initial stub at a level `s ≤ -2` ends before the outer stub at a level `t ≤ -2` starts. -/
theorem capTime_lt_outerAt {A : Curve} (hA : A ∈ properCurves) (hg : stubGeometry A)
    (hgi : stubGeometry (invertedReverse A)) {s t : ℝ} (hs : s ≤ -2) (ht : t ≤ -2) :
    (coordinateRay A).capTime A s < N77_5RayMeas.outerAt A t := by
  set w := (coordinateRay (invertedReverse A)).η t with hw
  have hτ : N77_5RayMeas.outerAt A t ∈ Ioo (0 : ℝ) 1 := N77_5RayMeas.outerAt_mem hA hgi t
  have hrun : A.run (N77_5RayMeas.outerAt A t) = invert (pt w) := by
    have hcl : IsClosed (insert (1 : ℝ) {u ∈ unitInterval | A.run u ∈ ({invert (pt w)} : Set Sph)})
        :=
      isClosed_singleton.union
        (isClosed_Icc.inter (isClosed_singleton.preimage (N17_2Window.continuous_run A)))
    have hbd : BddBelow (insert (1 : ℝ) {u ∈ unitInterval | A.run u ∈ ({invert (pt w)} : Set Sph)})
        :=
      ⟨0, by
        rintro x (rfl | hx)
        exacts [zero_le_one, hx.1.1]⟩
    rcases hcl.csInf_mem (insert_nonempty _ _) hbd with h1 | h1
    · exact absurd h1 hτ.2.ne
    · exact h1.2
  have hw0 : w ≠ 0 := by
    intro h
    have hp : invert (pt w) = pole := by
      rw [h]
      exact ite_eq_left rfl
    exact disjoint_left.1 hA.2.2 (show pole ∈ A.openTrace from ⟨_, hτ, hrun.trans hp⟩)
      (mem_insert_of_mem _ rfl)
  have hz : invert (pt w) = pt w⁻¹ := ite_eq_right hw0
  have hlow : Real.exp (-t) / 4 ≤ ‖w⁻¹‖ := by
    have h : ‖w‖ ≤ 4 * Real.exp t := N75_0Fin.norm_tip_le hgi.2.1 t
    rw [norm_inv, Real.exp_neg, div_eq_inv_mul, ← mul_inv]
    exact inv_anti₀ (norm_pos_iff.2 hw0) h
  have hc : (coordinateRay A).capTime A (-1) < N77_5RayMeas.outerAt A t := by
    by_contra! hle
    obtain ⟨u, hu⟩ := N77_5RayMeas.prefix_nonempty hg (-1)
    have hcu : (coordinateRay A).capTime A (-1) ≤ u := csInf_le ⟨0, fun v hv => hv.1.1⟩ hu
    have hmem : pt w⁻¹ ∈ ((coordinateRay A).prefixTo (-1)).trace := by
      rw [← hu.2, N15_1.trace_part A le_rfl hu.1.1 hu.1.2, ← hz, ← hrun]
      exact mem_image_of_mem _ ⟨hτ.1.le, hle.trans hcu⟩
    rw [N27_1.PrefixState.trace_prefixTo hg.2.1] at hmem
    obtain ⟨y, hy, he⟩ := hmem
    have hbound : ‖w⁻¹‖ ≤ 4 * Real.exp (-1) := by
      rw [← show y = w⁻¹ from OnePoint.coe_injective he]
      rcases hy with rfl | ⟨r, hr, rfl⟩
      · rw [norm_zero]
        positivity
      · refine (N75_0Fin.norm_tip_le hg.2.1 r).trans ?_
        have := Real.exp_le_exp.2 (mem_Iic.1 hr)
        linarith
    have h2 : Real.exp 2 ≤ Real.exp (-t) := Real.exp_le_exp.2 (by linarith)
    have h4 : 16 < Real.exp 3 := by
      have h27 : (2.7 : ℝ) < Real.exp 1 := by linarith [Real.exp_one_gt_d9]
      have h3 : Real.exp 3 = Real.exp 1 ^ 3 := by
        rw [← Real.exp_nat_mul]
        norm_num
      have := pow_lt_pow_left₀ h27 (by norm_num) (three_ne_zero)
      rw [h3]
      exact lt_trans (by norm_num) this
    have h5 : Real.exp 2 * Real.exp 1 = Real.exp 3 := by
      rw [← Real.exp_add]
      norm_num
    have h6 : Real.exp (-1) * Real.exp 1 = 1 := by
      rw [← Real.exp_add]
      simp
    have h7 : Real.exp (-t) ≤ 16 * Real.exp (-1) := by linarith
    have h8 := mul_le_mul_of_nonneg_right (h2.trans h7) (Real.exp_pos 1).le
    rw [h5, mul_assoc, h6] at h8
    linarith
  exact (hg.2.2.2.1 (by linarith : s < -1)).trans hc

end IGBlueprint.Lib.N78_Ends
