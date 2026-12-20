import Mathlib.Analysis.ODE.PicardLindelof
import InteractingSLE.Stochastic.Bessel.Regularized

set_option autoImplicit false
noncomputable section
open Set Filter Topology MeasureTheory
open scoped NNReal

namespace IGBlueprint.Lib.N3_2

section Lipschitz
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

/-- Global finite-time existence of the shifted ordinary equation for a
bounded Lipschitz vector drift and an arbitrary continuous noise path. -/
theorem exists_vector_lipUnc_sol {f : E→E} {K : ℝ≥0} {M : ℝ} {w : ℝ→E}
    (hf : LipschitzWith K f) (hM : ∀ y,‖f y‖≤M) (hw : Continuous w)
    {T : ℝ} (hT : 0≤T) (x : E) : ∃ v : ℝ→E,v 0=x ∧
      ∀ t∈Icc (0:ℝ) T,HasDerivWithinAt v (f (v t+w t)) (Icc 0 T) t := by
  have hM0 : 0≤M := (norm_nonneg _).trans (hM 0)
  let t0 : Icc (0:ℝ) T := ⟨0,le_rfl,hT⟩
  have hPL : IsPicardLindelof (fun t v=>f (v+w t)) t0 x
      (Real.toNNReal (M*T)) 0 (Real.toNNReal M) K := by
    refine ⟨fun t _=>?_,fun v _=>?_,?_,?_⟩
    · apply LipschitzWith.lipschitzOnWith
      apply LipschitzWith.of_dist_le_mul
      intro a b
      simpa only [dist_add_right] using hf.dist_le_mul (a+w t) (b+w t)
    · exact (hf.continuous.comp (continuous_const.add hw)).continuousOn
    · intro t _ v _
      rw [Real.coe_toNNReal _ hM0]
      exact hM _
    · simp [t0,hT,Real.coe_toNNReal _ hM0,Real.coe_toNNReal _ (mul_nonneg hM0 hT)]
  have hx : x∈Metric.closedBall x ((0:ℝ≥0):ℝ) := Metric.mem_closedBall_self le_rfl
  obtain ⟨α,hα⟩ := ODE.FunSpace.exists_isFixedPt_next hPL hx
  refine ⟨α.compProj,?_,?_⟩
  · change α.compProj (t0:ℝ)=x
    rw [ODE.FunSpace.compProj_val,←hα,ODE.FunSpace.next_apply₀]
  · intro t ht
    apply (ODE.hasDerivWithinAt_picard_Icc t0.2 hPL.continuousOn_uncurry α.continuous_compProj.continuousOn
      (fun _ ht' => α.compProj_mem_closedBall hPL.mul_max_le) x ht).congr_of_mem _ ht
    intro t' ht'
    nth_rw 1 [←hα]
    rw [ODE.FunSpace.compProj_of_mem ht',ODE.FunSpace.next_apply]

/-- The shifted vector solution is unique on every finite interval. -/
theorem vector_lipUnc_unique {f : E→E} {K : ℝ≥0} {w v u : ℝ→E} {T : ℝ}
    (hf : LipschitzWith K f) (hv0 : v 0=u 0)
    (hv : ∀ t∈Icc (0:ℝ) T,HasDerivWithinAt v (f (v t+w t)) (Icc 0 T) t)
    (hu : ∀ t∈Icc (0:ℝ) T,HasDerivWithinAt u (f (u t+w t)) (Icc 0 T) t) : EqOn v u (Icc 0 T) := by
  apply ODE_solution_unique (v:=fun s v=>f (v+w s))
    (fun s=>LipschitzWith.of_dist_le_mul fun a b=>by simpa only [dist_add_right] using hf.dist_le_mul (a+w s) (b+w s))
  · exact fun t ht=>(hv t ht).continuousWithinAt
  · exact fun t ht=>(hv t (Ico_subset_Icc_self ht)).mono_of_mem_nhdsWithin (mem_of_superset (Icc_mem_nhdsGE ht.2) (Icc_subset_Icc_left ht.1))
  · exact fun t ht=>(hu t ht).continuousWithinAt
  · exact fun t ht=>(hu t (Ico_subset_Icc_self ht)).mono_of_mem_nhdsWithin (mem_of_superset (Icc_mem_nhdsGE ht.2) (Icc_subset_Icc_left ht.1))
  · exact hv0

/-- Finite-time integral equation for the vector solution. -/
theorem exists_vector_lipSol {f : E→E} {K : ℝ≥0} {M : ℝ} {w : ℝ→E}
    (hf : LipschitzWith K f) (hM : ∀ y,‖f y‖≤M) (hw : Continuous w)
    {T : ℝ} (hT : 0≤T) (x : E) : ∃ X : ℝ→E,ContinuousOn X (Icc 0 T) ∧
      ∀ t∈Icc (0:ℝ) T,X t=x+w t+∫ s in (0:ℝ)..t,f (X s) := by
  obtain ⟨v,hv0,hv⟩ := exists_vector_lipUnc_sol hf hM hw hT x
  let X := fun t=>v t+w t
  have hvc : ContinuousOn v (Icc 0 T) := fun t ht=>(hv t ht).continuousWithinAt
  have hXc : ContinuousOn X (Icc 0 T) := hvc.add hw.continuousOn
  refine ⟨X,hXc,fun t ht=>?_⟩
  have hderiv : ∀ s∈Ioo (0:ℝ) t,HasDerivAt v (f (X s)) s := fun s hs=>
    (hv s ⟨hs.1.le,hs.2.le.trans ht.2⟩).hasDerivAt (Icc_mem_nhds hs.1 (hs.2.trans_le ht.2))
  have hint : IntervalIntegrable (fun s=>f (X s)) volume 0 t := by
    apply ContinuousOn.intervalIntegrable
    rw [uIcc_of_le ht.1]
    exact hf.continuous.comp_continuousOn (hXc.mono (Icc_subset_Icc_right ht.2))
  have he := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le ht.1 (hvc.mono (Icc_subset_Icc_right ht.2)) hderiv hint
  rw [hv0] at he
  rw [he]
  change v t+w t=x+w t+(v t-x)
  abel

end Lipschitz
end IGBlueprint.Lib.N3_2
