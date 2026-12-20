import IGBlueprint.Lib.N21_3VarFix
import IGBlueprint.Lib.N21_3Coef
import IGBlueprint.Lib.N4_5U
import IGBlueprint.Lib.KoebeAreaBound

set_option autoImplicit false
noncomputable section
open Set Filter Topology Metric
open scoped Real NNReal ENNReal
namespace IGBlueprint.Lib.N21_2
open IGBlueprint IGBlueprint.Lib N21_3

/-- The exterior chart in the reciprocal variable, divided by its
capacity factor. It is normalized at zero. -/
def earlyScale (e : PlaneRay) (s : ℝ) (u : ℂ) : ℂ :=
  (Real.exp (-s):ℂ)*cInv e s u

theorem earlyScale_normalized {e : PlaneRay} (he : e.generated) (s : ℝ) :
    let R := Real.exp (-s)/8
    DifferentiableOn ℂ (earlyScale e s) (ball 0 R) ∧
      InjOn (earlyScale e s) (ball 0 R) ∧ earlyScale e s 0=0 ∧
      deriv (earlyScale e s) 0=1 := by
  intro R
  have hf := ((he s).2.2.2 s le_rfl).2.1.1
  have hR : 0<R := by dsimp [R];positivity
  have hsub : ball (0:ℂ) R⊆recipChart (e.inv s) '' ball 0 1 :=
    ball_subset_closedBall.trans (closedBall_subset_recipImage hf (KoebeAreaBound.generated_exterior_estimates he s).1
      (by dsimp [R];linarith [Real.exp_pos (-s)]))
  have hF := isConformalBijection_cInv hf
  have hd := hF.1.mono hsub
  refine ⟨hd.const_mul _,?_,?_,?_⟩
  · intro x hx y hy hxy
    exact hF.2.injOn (hsub hx) (hsub hy) (mul_left_cancel₀ (Complex.ofReal_ne_zero.2 (Real.exp_pos _).ne') hxy)
  · simp [earlyScale,cInv_zero hf]
  · have hd0 := hd.differentiableAt (ball_mem_nhds 0 hR)
    rw [show deriv (earlyScale e s) 0=(Real.exp (-s):ℂ)*deriv (cInv e s) 0 from (hd0.hasDerivAt.const_mul _).deriv,
      deriv_cInv_zero hf]
    rw [← Complex.ofReal_mul,← Real.exp_add,neg_add_cancel,Real.exp_zero,Complex.ofReal_one]

theorem earlyScale_deriv_bound {e : PlaneRay} (he : e.generated) (s : ℝ)
    {u : ℂ} (hu : ‖u‖≤Real.exp (-s)/16) :
    ‖deriv (earlyScale e s) u-1‖≤8*N4_5U.kC*Real.exp s*‖u‖ := by
  obtain ⟨hd,hi,hzero,hder⟩ := earlyScale_normalized he s
  have hb := N4_5U.norm_deriv_sub_le hd hi (show ‖u‖≤(Real.exp (-s)/8)/2 by linarith) (by positivity)
  rw [hder,norm_one] at hb
  have heq : N4_5U.kC*1/(Real.exp (-s)/8)=8*N4_5U.kC*Real.exp s := by
    rw [Real.exp_neg]
    field_simp [Real.exp_ne_zero]
  rwa [heq] at hb

theorem earlyScale_value_bound {e : PlaneRay} (he : e.generated) (s : ℝ)
    {u : ℂ} (hu : ‖u‖≤Real.exp (-s)/16) :
    ‖earlyScale e s u-u‖≤8*N4_5U.kC*Real.exp s*‖u‖^2 := by
  obtain ⟨hd,hi,hzero,hder⟩ := earlyScale_normalized he s
  have hb := N4_5U.norm_sub_linear_le hd hi (show ‖u‖≤(Real.exp (-s)/8)/2 by linarith) (by positivity)
  rw [hzero,hder,sub_zero,one_mul,norm_one] at hb
  have heq : N4_5U.kC*1/(Real.exp (-s)/8)=8*N4_5U.kC*Real.exp s := by
    rw [Real.exp_neg]
    field_simp [Real.exp_ne_zero]
  rwa [heq] at hb

/-- The estimate for differences retains the diagonal cancellation. -/
theorem earlyScale_difference_bound {e : PlaneRay} (he : e.generated) (s : ℝ)
    {u v : ℂ} {M : ℝ} (hu : ‖u‖≤M) (hv : ‖v‖≤M) (hM : M≤Real.exp (-s)/16) :
    ‖earlyScale e s u-earlyScale e s v-(u-v)‖≤8*N4_5U.kC*Real.exp s*M*‖u-v‖ := by
  obtain ⟨hd,hi,hzero,hder⟩ := earlyScale_normalized he s
  let f (z : ℂ) := earlyScale e s z-z
  have hs : closedBall (0:ℂ) M⊆ball 0 (Real.exp (-s)/8) :=
    closedBall_subset_ball (by linarith [Real.exp_pos (-s)])
  have hdiff (z : ℂ) (hz : z∈closedBall (0:ℂ) M) :
      HasDerivAt f (deriv (earlyScale e s) z-1) z :=
    ((hd.differentiableAt (isOpen_ball.mem_nhds (hs hz))).hasDerivAt).sub (hasDerivAt_id z)
  have hn (z : ℂ) (hz : z∈closedBall (0:ℂ) M) :
      ‖deriv f z‖≤8*N4_5U.kC*Real.exp s*M := by
    rw [(hdiff z hz).deriv]
    exact (earlyScale_deriv_bound he s ((mem_closedBall_zero_iff.1 hz).trans hM)).trans
      (mul_le_mul_of_nonneg_left (mem_closedBall_zero_iff.1 hz) (by have := N4_5U.kC_pos;positivity))
  have h := (convex_closedBall (0:ℂ) M).norm_image_sub_le_of_norm_deriv_le
    (f:=f) (fun z hz=>(hdiff z hz).differentiableAt) hn
    (mem_closedBall_zero_iff.2 hv) (mem_closedBall_zero_iff.2 hu)
  have heq : f u-f v=earlyScale e s u-earlyScale e s v-(u-v) := by dsimp [f];ring
  rw [← heq]
  exact h

end IGBlueprint.Lib.N21_2
