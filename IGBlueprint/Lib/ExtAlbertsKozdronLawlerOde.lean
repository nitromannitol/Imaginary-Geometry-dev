import Mathlib.Analysis.ODE.PicardLindelof
import Mathlib.Analysis.ODE.ExistUnique
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Global solutions of `X = x + w + ∫ b(X)` in a Banach space

For a bounded Lipschitz drift `b : E → E` and a continuous path `w : ℝ → E` the equation has a
solution on `[0, ∞)`. This is the vector version of `IGBlueprint.Lib.GapPath.pathSol`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology
open scoped NNReal

namespace IGBlueprint.Lib.ExtAlbertsKozdronLawler

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
variable {b : E → E} {w : ℝ → E}

omit [NormedSpace ℝ E] [CompleteSpace E] in
theorem lip_shift {K : ℝ≥0} (hb : LipschitzWith K b) (a : E) : LipschitzWith K (fun v => b (v + a)) :=
  LipschitzWith.of_dist_le_mul fun v u => by
    have := hb.dist_le_mul (v + a) (u + a)
    rwa [dist_add_right] at this

theorem exists_unc {K : ℝ≥0} (hb : LipschitzWith K b) {M : ℝ} (hM : ∀ y, ‖b y‖ ≤ M)
    (hw : Continuous w) {T : ℝ} (hT : 0 ≤ T) (x : E) :
    ∃ v : ℝ → E, v 0 = x ∧
      ∀ t ∈ Icc (0 : ℝ) T, HasDerivWithinAt v (b (v t + w t)) (Icc 0 T) t := by
  have hM0 : 0 ≤ M := (norm_nonneg _).trans (hM 0)
  have h0mem : (0 : ℝ) ∈ Icc (0 : ℝ) T := ⟨le_refl 0, hT⟩
  set t0 : Icc (0 : ℝ) T := ⟨0, h0mem⟩ with ht0_def
  have ht0_coe : (t0 : ℝ) = 0 := rfl
  have hf : IsPicardLindelof (fun t v => b (v + w t)) t0 x
      (Real.toNNReal (M * T)) 0 (Real.toNNReal M) K := by
    refine ⟨fun t _ => (lip_shift hb _).lipschitzOnWith, fun v _ => ?_, ?_, ?_⟩
    · exact (hb.continuous.comp (continuous_const.add hw)).continuousOn
    · intro t _ v _
      rw [Real.coe_toNNReal _ hM0]
      exact hM _
    · simp only [ht0_coe, sub_zero, NNReal.coe_zero, max_eq_left hT,
        Real.coe_toNNReal _ hM0, Real.coe_toNNReal _ (mul_nonneg hM0 hT), le_refl]
  have hx : x ∈ Metric.closedBall x ((0 : ℝ≥0) : ℝ) := Metric.mem_closedBall_self (le_refl _)
  obtain ⟨α, hα⟩ := ODE.FunSpace.exists_isFixedPt_next hf hx
  refine ⟨α.compProj, ?_, ?_⟩
  · show α.compProj (t0 : ℝ) = x
    rw [ODE.FunSpace.compProj_val, ← hα, ODE.FunSpace.next_apply₀]
  · intro t ht
    apply (ODE.hasDerivWithinAt_picard_Icc t0.2 hf.continuousOn_uncurry
      α.continuous_compProj.continuousOn (fun _ ht' ↦ α.compProj_mem_closedBall hf.mul_max_le)
      x ht).congr_of_mem _ ht
    intro t' ht'
    nth_rw 1 [← hα]
    rw [ODE.FunSpace.compProj_of_mem ht', ODE.FunSpace.next_apply]

omit [CompleteSpace E] in
theorem deriv_Ici {f : ℝ → E} {f' : E} {a c t : ℝ}
    (h : HasDerivWithinAt f f' (Icc a c) t) (ht : t ∈ Ico a c) :
    HasDerivWithinAt f f' (Ici t) t :=
  h.mono_of_mem_nhdsWithin (mem_of_superset (Icc_mem_nhdsGE ht.2) (Icc_subset_Icc_left ht.1))

/-- **Global solution**, with its derivative form on every `[0, T]` and its integral form. -/
theorem exists_pathSol {K : ℝ≥0} (hb : LipschitzWith K b) {M : ℝ} (hM : ∀ y, ‖b y‖ ≤ M)
    (hw : Continuous w) (x : E) :
    ∃ X : ℝ → E, ContinuousOn X (Ici 0) ∧
      ∀ t : ℝ, 0 ≤ t → X t = x + (∫ s in (0 : ℝ)..t, b (X s)) + w t := by
  choose v hv0 hv using fun n : ℕ => exists_unc hb hM hw (Nat.cast_nonneg (α := ℝ) n) x
  have huniq : ∀ n m : ℕ, n ≤ m → EqOn (v n) (v m) (Icc (0 : ℝ) n) := by
    intro n m hnm
    have hsub : Icc (0 : ℝ) n ⊆ Icc 0 (m : ℝ) := Icc_subset_Icc_right (by exact_mod_cast hnm)
    exact ODE_solution_unique (v := fun s v => b (v + w s)) (fun s => lip_shift hb _)
      (fun s hs => (hv n s hs).continuousWithinAt)
      (fun s hs => deriv_Ici (hv n s (Ico_subset_Icc_self hs)) hs)
      (fun s hs => (hv m s (hsub hs)).continuousWithinAt.mono hsub)
      (fun s hs => deriv_Ici ((hv m s (hsub (Ico_subset_Icc_self hs))).mono hsub) hs)
      (by rw [hv0, hv0])
  set V : ℝ → E := fun t => v ⌈t⌉₊ t with hV
  have hVn : ∀ n : ℕ, EqOn V (v n) (Icc (0 : ℝ) n) := fun n t ht =>
    huniq _ _ (Nat.ceil_le.2 ht.2) ⟨ht.1, Nat.le_ceil t⟩
  have hVd : ∀ n : ℕ, ∀ t ∈ Icc (0 : ℝ) n, HasDerivWithinAt V (b (V t + w t)) (Icc 0 (n : ℝ)) t := by
    intro n t ht
    rw [hVn n ht]
    exact (hv n t ht).congr_of_mem (hVn n) ht
  have hVc : ContinuousOn V (Ici 0) := by
    intro t ht
    obtain ⟨n, hn⟩ := exists_nat_gt t
    refine ((hVd n t ⟨ht, hn.le⟩).continuousWithinAt).mono_of_mem_nhdsWithin ?_
    rw [← Ici_inter_Iic]
    exact inter_mem_nhdsWithin _ (Iic_mem_nhds hn)
  have hXc : ContinuousOn (fun t => V t + w t) (Ici 0) := hVc.add hw.continuousOn
  refine ⟨fun t => V t + w t, hXc, fun t ht => ?_⟩
  obtain ⟨n, hn⟩ := exists_nat_ge t
  have hsub : Icc (0 : ℝ) t ⊆ Icc 0 (n : ℝ) := Icc_subset_Icc_right hn
  have key := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le ht
    (hVc.mono Icc_subset_Ici_self)
    (fun s hs => ((hVd n s (hsub (Ioo_subset_Icc_self hs))).hasDerivAt
      (Icc_mem_nhds hs.1 (hs.2.trans_le hn))))
    (ContinuousOn.intervalIntegrable (by
      rw [uIcc_of_le ht]
      exact hb.continuous.comp_continuousOn (hXc.mono Icc_subset_Ici_self)))
  have h0 : V 0 = x := by
    rw [hVn 0 ⟨le_rfl, by simp⟩, hv0]
  rw [h0] at key
  simp only
  rw [key]
  abel

end IGBlueprint.Lib.ExtAlbertsKozdronLawler
