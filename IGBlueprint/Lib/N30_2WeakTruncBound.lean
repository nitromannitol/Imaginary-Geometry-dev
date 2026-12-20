import IGBlueprint.Lib.N30_2WeakEnergy

/-! The smooth truncation energy inequality persists at a bounded
weak limit when the original approximants converge strongly. -/

set_option autoImplicit false
noncomputable section

open Set Filter Topology
open scoped RealInnerProductSpace

namespace IGBlueprint.Lib.N30_2WeakTruncBound

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Strong convergence in one argument and bounded weak convergence
in the other preserve the energy pairing. -/
theorem tendsto_pairing_of_strong_weak {x u : ℕ → E} {v w : E} {C : ℝ}
    (hx : Tendsto x atTop (𝓝 v)) (hu : ∀ n, ‖u n‖ ≤ C)
    (hw : ∀ q : E, Tendsto (fun n => ⟪u n,q⟫) atTop (𝓝 ⟪w,q⟫)) :
    Tendsto (fun n => ⟪x n,u n⟫) atTop (𝓝 ⟪v,w⟫) := by
  have hnorm : Tendsto (fun n => ‖x n-v‖*C) atTop (𝓝 0) := by
    simpa using ((hx.sub (tendsto_const_nhds : Tendsto (fun _ : ℕ => v) atTop (𝓝 v))).norm.mul_const C)
  have hzero : Tendsto (fun n => ⟪x n-v,u n⟫) atTop (𝓝 0) := by
    apply tendsto_iff_dist_tendsto_zero.2
    simp only [dist_zero_right,Real.norm_eq_abs]
    exact squeeze_zero (fun _ => abs_nonneg _) (fun n => (abs_real_inner_le_norm _ _).trans
      (mul_le_mul_of_nonneg_left (hu n) (norm_nonneg _))) hnorm
  have hweak : Tendsto (fun n => ⟪v,u n⟫) atTop (𝓝 ⟪v,w⟫) := by
    simpa only [real_inner_comm v] using hw v
  have hsum := hzero.add hweak
  simpa only [inner_sub_left,sub_add_cancel,zero_add] using hsum

/-- The monotone scalar truncation's energy bound passes to the weak
limit by a Hilbert norm-square inequality. -/
theorem norm_weak_sq_le_pair {x u : ℕ → E} {v w : E} {C : ℝ}
    (hx : Tendsto x atTop (𝓝 v)) (hu : ∀ n, ‖u n‖ ≤ C)
    (hw : ∀ q : E, Tendsto (fun n => ⟪u n,q⟫) atTop (𝓝 ⟪w,q⟫))
    (hb : ∀ n, ‖u n‖^2 ≤ ⟪x n,u n⟫) : ‖w‖^2 ≤ ⟪v,w⟫ := by
  have h1 : Tendsto (fun n => 2*⟪u n,w⟫-‖w‖^2) atTop (𝓝 (‖w‖^2)) := by
    have := ((hw w).const_mul 2).sub_const (‖w‖^2)
    rw [real_inner_self_eq_norm_sq] at this
    convert this using 1 <;> ring
  have h2 := tendsto_pairing_of_strong_weak hx hu hw
  apply le_of_tendsto_of_tendsto' h1 h2
  intro n
  have hz := norm_sub_sq_real (u n) w
  nlinarith [hb n,sq_nonneg ‖u n-w‖]

/-- Continuous linear images preserve weak convergence of Hilbert
vectors, through the adjoint. -/
theorem weak_map_tendsto [CompleteSpace E] {F : Type*} [NormedAddCommGroup F]
    [InnerProductSpace ℝ F] [CompleteSpace F] {u : ℕ → E} {w : E} (A : E →L[ℝ] F)
    (hw : ∀ q : E, Tendsto (fun n => ⟪u n,q⟫) atTop (𝓝 ⟪w,q⟫)) (q : F) :
    Tendsto (fun n => ⟪A (u n),q⟫) atTop (𝓝 ⟪A w,q⟫) := by
  simpa only [ContinuousLinearMap.adjoint_inner_right] using hw (A.adjoint q)

end IGBlueprint.Lib.N30_2WeakTruncBound
