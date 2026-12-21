import InteractingSLE.Spec.Sec2.CriticalAux
import Mathlib.MeasureTheory.Integral.IntervalIntegral.LebesgueDifferentiationThm
import Mathlib.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun

/-! A finite continuous force path on a fixed bank has an absolutely
integrable gap drift all the way to a positive terminal threshold.
The result uses the signed variation of the force, not a lower bound
on its possibly vanishing gap. -/
set_option autoImplicit false
noncomputable section
open Set Filter Topology MeasureTheory
open InteractingSLE Sec2
namespace IGBlueprint.Lib.N4_1

set_option maxHeartbeats 300000 in
theorem close_signed_primitive {T : ℝ} (hT : 0 < T) {v f : ℝ → ℝ}
    (hv : ContinuousOn v (Icc 0 T))
    (hi : ∀ t ∈ Ico 0 T, IntervalIntegrable f volume 0 t)
    (he : ∀ t ∈ Ico 0 T, v t = v 0+∫ u in (0:ℝ)..t, f u)
    (hs : (∀ t ∈ Ico 0 T, 0 ≤ f t) ∨ (∀ t ∈ Ico 0 T, f t ≤ 0)) :
    IntervalIntegrable f volume 0 T ∧
      (∀ t ∈ Icc 0 T, v t = v 0+∫ u in (0:ℝ)..t, f u) ∧
      AbsolutelyContinuousOnInterval v 0 T := by
  obtain ⟨K,hK⟩ := isCompact_Icc.exists_bound_of_continuousOn hv
  have hbound (t : ℝ) (ht : t ∈ Ico 0 T) : ∫ u in (0:ℝ)..t, |f u| ≤ K+|v 0| := by
    have hvb : |v t-v 0| ≤ K+|v 0| := (abs_sub _ _).trans
      (add_le_add (by simpa only [Real.norm_eq_abs] using hK t (Ico_subset_Icc_self ht)) le_rfl)
    have hV : ∫ u in (0:ℝ)..t, f u = v t-v 0 := by linarith [he t ht]
    have hsub : uIcc (0:ℝ) t ⊆ Ico 0 T := by
      rw [uIcc_of_le ht.1]
      exact fun u hu => ⟨hu.1,hu.2.trans_lt ht.2⟩
    rcases hs with h | h
    · have ha : ∫ u in (0:ℝ)..t, |f u| = ∫ u in (0:ℝ)..t, f u :=
        intervalIntegral.integral_congr fun u hu => abs_of_nonneg (h u (hsub hu))
      rw [ha,hV]
      exact (le_abs_self _).trans hvb
    · have ha : ∫ u in (0:ℝ)..t, |f u| = ∫ u in (0:ℝ)..t, - f u :=
        intervalIntegral.integral_congr fun u hu => abs_of_nonpos (h u (hsub hu))
      rw [ha,intervalIntegral.integral_neg,hV]
      exact (neg_le_abs _).trans hvb
  have hint := intervalIntegrable_of_forall_lt hT (fun u hu hu' => hi u ⟨hu,hu'⟩)
    (fun u hu hu' => hbound u ⟨hu,hu'⟩)
  have hc := intervalIntegral.continuousOn_primitive_interval' hint left_mem_uIcc
  rw [uIcc_of_le hT.le] at hc
  have heq : EqOn v (fun t => v 0+∫ u in (0:ℝ)..t, f u) (Icc 0 T) :=
    (show EqOn v _ (Ico 0 T) from he).of_subset_closure hv (continuousOn_const.add hc)
      Ico_subset_Icc_self (by rw [closure_Ico hT.ne])
  refine ⟨hint,heq,?_⟩
  have hc₀ : AbsolutelyContinuousOnInterval (fun _ : ℝ => v 0) 0 T :=
    (show ContDiffOn ℝ 1 (fun _ : ℝ => v 0) (uIcc 0 T) from contDiffOn_const).absolutelyContinuousOnInterval
  apply (hc₀.add (hint.absolutelyContinuousOnInterval_intervalIntegral left_mem_uIcc)).congr
  rw [uIcc_of_le hT.le]
  exact heq.symm

end IGBlueprint.Lib.N4_1

#print axioms IGBlueprint.Lib.N4_1.close_signed_primitive
