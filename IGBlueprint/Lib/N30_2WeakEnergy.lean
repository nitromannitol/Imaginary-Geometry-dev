import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Analysis.Normed.Module.WeakDual

/-! A bounded sequence in a separable complete Hilbert space has a
weakly convergent subsequence, and continuous linear maps recognize
its weak limit whenever their images converge strongly. -/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric
open scoped RealInnerProductSpace

namespace IGBlueprint.Lib.N30_2WeakEnergy

variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F]

/-- Sequential Banach--Alaoglu transported through the Hilbert Riesz
isometry gives a genuine weak energy limit. -/
theorem exists_weak_subseq [TopologicalSpace.SeparableSpace E] (u : ℕ → E)
    {C : ℝ} (hC : ∀ n, ‖u n‖ ≤ C) :
    ∃ w : E, ∃ k : ℕ → ℕ, StrictMono k ∧ ∀ v : E,
      Tendsto (fun n => ⟪u (k n),v⟫) atTop (𝓝 ⟪w,v⟫) := by
  let f (n : ℕ) := StrongDual.toWeakDual (InnerProductSpace.toDual ℝ E (u n))
  have hf (n : ℕ) : f n ∈ WeakDual.toStrongDual ⁻¹' closedBall (0 : StrongDual ℝ E) C := by
    change dist (WeakDual.toStrongDual (f n)) 0 ≤ C
    rw [dist_zero_right]
    rw [show WeakDual.toStrongDual (f n) = InnerProductSpace.toDual ℝ E (u n) from StrongDual.toStrongDual_toWeakDual _, (InnerProductSpace.toDual ℝ E).norm_map]
    exact hC n
  obtain ⟨g,_,k,hk,hlim⟩ := (WeakDual.isSeqCompact_closedBall ℝ E (0 : StrongDual ℝ E) C) hf
  let w := (InnerProductSpace.toDual ℝ E).symm (WeakDual.toStrongDual g)
  refine ⟨w,k,hk,fun v => ?_⟩
  have h := (WeakDual.eval_continuous v).continuousAt.tendsto.comp hlim
  change Tendsto (fun n => (f (k n)) v) atTop (𝓝 (g v)) at h
  rw [show g v = ⟪w,v⟫ from (InnerProductSpace.toDual_symm_apply (𝕜 := ℝ) (E := E)).symm] at h
  change Tendsto (fun n => (InnerProductSpace.toDual ℝ E (u (k n))) v) atTop (𝓝 ⟪w,v⟫) at h
  simpa only [InnerProductSpace.toDual_apply_apply] using h

/-- The strong limit of the images under a continuous linear map is
its value on the weak limit. -/
theorem map_weak_eq_of_strong {u : ℕ → E} {w : E} {y : F} (A : E →L[ℝ] F)
    (hw : ∀ v : E, Tendsto (fun n => ⟪u n,v⟫) atTop (𝓝 ⟪w,v⟫))
    (hy : Tendsto (fun n => A (u n)) atTop (𝓝 y)) : A w = y := by
  apply ext_inner_right ℝ
  intro v
  have h1 := hw (A.adjoint v)
  simp only [ContinuousLinearMap.adjoint_inner_right] at h1
  have hc : Continuous (fun x : F => ⟪x,v⟫) := continuous_id.inner continuous_const
  have h2 := hc.continuousAt.tendsto.comp hy
  exact tendsto_nhds_unique h1 h2

end IGBlueprint.Lib.N30_2WeakEnergy
