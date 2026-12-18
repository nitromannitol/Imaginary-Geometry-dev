import IGBlueprint.Lib.N30_1DiskEmbedding

/-! The precise closed-ball version of the ambient embedding
extension, for local conformal normalizations away from poles. -/

set_option autoImplicit false
noncomputable section

open Set Topology Metric

namespace IGBlueprint.Lib.N30_1AffineDiskEmbedding

/-- An affine chart maps the unit disk onto a prescribed open ball. -/
theorem exists_affine_ball_homeomorph (p : ℂ) {r : ℝ} (hr : 0 < r) :
    ∃ E : ℂ ≃ₜ ℂ, E '' ball 0 1 = ball p r ∧ E '' closedBall 0 1 = closedBall p r := by
  let E := (Homeomorph.mulLeft₀ (r : ℂ) (Complex.ofReal_ne_zero.2 hr.ne')).trans
    (IsometryEquiv.addRight p).toHomeomorph
  have hE (z : ℂ) : E z = (r : ℂ)*z+p := rfl
  have hBall : E '' ball 0 1 = ball p r := by
    ext y
    constructor
    · rintro ⟨z,hz,rfl⟩
      rw [mem_ball,dist_eq_norm,hE,add_sub_cancel_right,norm_mul,Complex.norm_real,
        Real.norm_of_nonneg hr.le]
      exact (mul_lt_mul_of_pos_left (mem_ball_zero_iff.1 hz) hr).trans_eq (mul_one _)
    · intro hy
      refine ⟨(y-p)/(r : ℂ),?_ ,?_⟩
      · rw [mem_ball_zero_iff,norm_div,Complex.norm_real,Real.norm_of_nonneg hr.le,div_lt_one hr]
        exact (dist_eq_norm y p) ▸ mem_ball.1 hy
      · rw [hE,mul_div_cancel₀ _ (Complex.ofReal_ne_zero.2 hr.ne'),sub_add_cancel]
  refine ⟨E,hBall,?_⟩
  rw [← closure_ball (0 : ℂ) one_ne_zero,E.image_closure,hBall,closure_ball p hr.ne']

/-- Extend an actual embedding on a closed ball to an ambient plane
homeomorphism, assuming its open ball image is open. -/
theorem exists_homeo_extending_ball {v : ℂ → ℂ} {p : ℂ} {r : ℝ} (hr : 0 < r)
    (hc : ContinuousOn v (closedBall p r)) (hi : InjOn v (closedBall p r))
    (ho : IsOpen (v '' ball p r)) :
    ∃ W : ℂ ≃ₜ ℂ, EqOn W v (closedBall p r) := by
  obtain ⟨E,hEb,hEc⟩ := exists_affine_ball_homeomorph p hr
  have hEm : MapsTo E (closedBall 0 1) (closedBall p r) := fun z hz => hEc ▸ mem_image_of_mem E hz
  obtain ⟨G,hG⟩ := N30_1DiskEmbedding.exists_homeo_extending_disk (hc.comp E.continuous.continuousOn hEm)
    (hi.comp E.injective.injOn hEm) (by
      change IsOpen ((fun x => v (E x)) '' ball (0 : ℂ) 1)
      rw [← image_image v E (ball 0 1),hEb]
      exact ho)
  refine ⟨E.symm.trans G,fun z hz => ?_⟩
  obtain ⟨q,hq,rfl⟩ := hEc.symm ▸ hz
  change G (E.symm (E q)) = v (E q)
  rw [E.symm_apply_apply]
  exact hG hq

end IGBlueprint.Lib.N30_1AffineDiskEmbedding
